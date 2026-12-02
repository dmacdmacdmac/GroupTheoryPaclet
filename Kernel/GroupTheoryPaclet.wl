(* ::Package:: *)

(* ::Section:: *)
(*Begin Package*)


BeginPackage["DanielMcDonald`GroupTheoryPaclet`"];

CharacteristicSubgroupQ::usage = "CharacteristicSubgroupQ[\!\(\*SubscriptBox[\(g\), \(1\)]\),\!\(\*SubscriptBox[\(g\), \(2\)]\)] tests if group \!\(\*SubscriptBox[\(g\), \(2\)]\) is a characteristic subgroup of group \!\(\*SubscriptBox[\(g\), \(1\)]\).";
CommutatorSubgroup::usage = "CommutatorSubgroup[g] finds the commutator subgroup of the group g.";
DerivedSeries::usage = "DerivedSeries[g] finds the derived series of the group g."
DerivedSubgroup::usage = "DerivedSubgroup[g,n] finds the nth derived subgroup of the group g.";
FindGroupIsomorphism::usage = "FindGroupIsomorphism[\!\(\*SubscriptBox[\(g\), \(1\)]\),\!\(\*SubscriptBox[\(g\), \(2\)]\)] finds an isomorphism between groups \!\(\*SubscriptBox[\(g\), \(1\)]\) and \!\(\*SubscriptBox[\(g\), \(2\)]\).
FindGroupIsomorphism[\!\(\*SubscriptBox[\(g\), \(1\)]\),\!\(\*SubscriptBox[\(g\), \(2\)]\),n] finds up to n isomorphisms between groups \!\(\*SubscriptBox[\(g\), \(1\)]\) and \!\(\*SubscriptBox[\(g\), \(2\)]\).
FindGroupIsomorphism[\!\(\*SubscriptBox[\(g\), \(1\)]\),\!\(\*SubscriptBox[\(g\), \(2\)]\),n,form] finds up to n isomorphisms expressed with the Head form between groups \!\(\*SubscriptBox[\(g\), \(1\)]\) and \!\(\*SubscriptBox[\(g\), \(2\)]\).";
GroupAutomorphismGroup::usage = "GroupAutomorphismGroup[g] finds the automorphism group of the group g.";
GroupCenter::usage = "GroupCenter[g] finds the center of the group g.";
GroupConjugacyClasses::usage = "GroupConjugacyClasses[g] finds the list of conjugacy classes of the group g.";
GroupDirectProduct::usage = "GroupDirectProduct[\!\(\*SubscriptBox[\(g\), \(1\)]\),\!\(\*SubscriptBox[\(g\), \(2\)]\),...] finds the direct product of groups \!\(\*SubscriptBox[\(g\), \(1\)]\),\!\(\*SubscriptBox[\(g\), \(2\)]\),...";
GroupMinimalGeneratingSet::usage = "GroupMinimalGeneratingSet[g] finds a minimal generating set for the group g.";
GroupQ::usage = "GroupQ[g] tests if g is a group.";
InnerAutomorphismGroup::usage = "InnerAutomorphismGroup[g] finds the inner automorphism group of the group g.";
IsomorphicGroupsQ::usage = "IsomorphicGroupsQ[\!\(\*SubscriptBox[\(g\), \(1\)]\),\!\(\*SubscriptBox[\(g\), \(2\)]\)] tests if groups \!\(\*SubscriptBox[\(g\), \(1\)]\) and \!\(\*SubscriptBox[\(g\), \(2\)]\) are isomorphic.";
NormalSubgroupQ::usage = "NormalSubgroupQ[\!\(\*SubscriptBox[\(g\), \(1\)]\),\!\(\*SubscriptBox[\(g\), \(2\)]\)] tests if group \!\(\*SubscriptBox[\(g\), \(2\)]\) is a normal subgroup of group \!\(\*SubscriptBox[\(g\), \(1\)]\).";
OuterAutomorphismGroup::usage = "OuterAutomorphismGroup[g] finds the outer automorphism group of the group g.";
PerfectGroupQ::usage = "PerfectGroupQ[g] tests if group g is perfect.";
QuotientGroup::usage = "QuotientGroup[\!\(\*SubscriptBox[\(g\), \(1\)]\),\!\(\*SubscriptBox[\(g\), \(2\)]\)] finds the quotient group \!\(\*SubscriptBox[\(g\), \(1\)]\)/\!\(\*SubscriptBox[\(g\), \(2\)]\) of a group \!\(\*SubscriptBox[\(g\), \(1\)]\) and its normal subgroup \!\(\*SubscriptBox[\(g\), \(2\)]\).";

Begin["`Private`"];


(* ::Section:: *)
(*Main Code*)


GroupQ[PermutationGroup[perms : {Cycles[{{___Integer}...}]...}]] := AllTrue[Flatten[perms[[All, 1]]], NonNegative]

GroupQ[(SymmetricGroup | AlternatingGroup | CyclicGroup | DihedralGroup)[n_Integer]] := NonNegative[n]

GroupQ[AbelianGroup[degrees:{___Integer}]] := AllTrue[degrees, NonNegative]

GroupQ[Alternatives[
	MathieuGroupM11, MathieuGroupM12, MathieuGroupM22, MathieuGroupM23, MathieuGroupM24, ConwayGroupCo1, ConwayGroupCo2, ConwayGroupCo3,
	HigmanSimsGroupHS, JankoGroupJ1, JankoGroupJ2, JankoGroupJ3, JankoGroupJ4, McLaughlinGroupMcL, SuzukiGroupSuz, FischerGroupFi22, FischerGroupFi23, 
	FischerGroupFi24Prime, HeldGroupHe, HaradaNortonGroupHN, ThompsonGroupTh, BabyMonsterGroupB, MonsterGroupM, RudvalisGroupRu, ONanGroupON, LyonsGroupLy, TitsGroupT
][]] := True

GroupQ[_] := False


(*following algorithm of Udomworarat and Suksumran, 2021*)
GroupMinimalGeneratingSet[(group_)?GroupQ] :=
	Module[{groupElements, groupGenerators, inv, els, edgeLists},
		groupElements = GroupElements @ group;
		groupGenerators = GroupGenerators @ group;
		inv = InversePermutation[First @ groupGenerators];
		{els, edgeLists} = NestWhile[
			Apply @ Function[{set, edgeLists},
				With[{b = SelectFirst[groupGenerators, \[Not]MemberQ[First @ ConnectedComponents[Graph[groupElements, Join @@ edgeLists], {First @ groupGenerators}], #]&]},
				{c = PermutationProduct[inv, b]},
					{
						Append[set, c],
						Append[edgeLists, # \[UndirectedEdge] PermutationProduct[#, c]& /@ groupElements]
					}
				]
			],
			{
				{First @ groupGenerators},
				{# \[UndirectedEdge] PermutationProduct[#, First @ groupGenerators]& /@ groupElements}
			},
			\[Not]ConnectedGraphQ[Graph[groupElements, Join @@ #[[2]]]]&
		];
		els = els[[Fold[
			Function[{indices, i},
				If[ConnectedGraphQ[Graph[groupElements, Join @@ edgeLists[[Complement[indices, {i}]]]]],
					Complement[indices, {i}],
					indices
				]
			],
			Range[Length @ els],
			Reverse @ Range[Length @ els-1]
		]]];
		els
	]


(*
cip[gmt_, order_] := CycleIndexPolynomial[PermutationGroup[PermutationCycles /@ gmt], Array["x", order]]

findSmallerGenSet[order_][{genSet_, len_}] :=
	FirstCase[
		Subsets[genSet, {Max[len - 1, 0]}],
		(subset_)?(Function[subset, GroupOrder[PermutationGroup[subset]] == order]) :> {subset, Max[len - 1, 0]},
		{genSet, len}
	]

findMinGenSet[group_, order_] := 
	Module[{groupGens},
		groupGens = GroupGenerators[group];
		groupGens = Take[groupGens,
			SelectFirst[Range[Length @ groupGens], GroupOrder[PermutationGroup[Take[groupGens, #]]] == order&]
		];
		First[FixedPoint[findSmallerGenSet[order], {groupGens, Length[groupGens]}]]
	]
*)

findGeneratorAssociations[order_, gmt_, minGenSet_, ccs1_, ccs2_] :=
	Module[{partition, potentialGeneratorImages, inverses, generatorIndices},
		partition = GroupBy[Range[order], Function[el, PermutationOrder[gmt[[el]]]]];
		potentialGeneratorImages = Tuples[MapThread[Function[{gen, class},
			Select[partition[PermutationOrder[gen]], (Length @ class == Length @ ccs2[#])&]
		], {minGenSet, ccs1}]];
		potentialGeneratorImages = Select[potentialGeneratorImages, Function[image,
			NoneTrue[Subsets[Range[Length @ image], {2}],
				Or[Equal @@ image[[#]], SameQ @@ ccs1[[#]] \[And] UnsameQ @@ (ccs2 /@ image[[#]]), UnsameQ @@ ccs1[[#]] \[And] SameQ @@ (ccs2 /@ image[[#]])]&
			]
		]];
		(*inverses = Last /@ Position[gmt, 1];
		generatorIndices = Range[Length[minGenSet]];
		Table[
			Join[AssociationMap[Function[ind, images[[ind]]], generatorIndices], AssociationMap[Function[ind, inverses[[images[[-ind]]]]], -generatorIndices]],
			{images, potentialGeneratorImages}
		]*)
		Table[
			AssociationMap[Function[ind, images[[ind]]], Range[Length[minGenSet]]],
			{images, potentialGeneratorImages}
		]
	]
(*
finishHomomorphism[generatorImages_, gmt_, words_] :=
	Table[
		Switch[Length @ elementWord,
			0, 1,
			1, generatorImages @@ elementWord,
			_, Fold[Function[{leftEl, rightEl}, gmt[[leftEl,rightEl]]], generatorImages /@ elementWord]
		],
		{elementWord, words}
	]
*)
finishHomomorphism[generatorImages_, gmt_, words_] :=
	Function[elementWord,
		Piecewise[
			{
				{1, Length[elementWord] == 0},
				{generatorImages @@ elementWord, Length[elementWord] == 1}
			},
			Fold[Function[{leftEl, rightEl}, gmt[[leftEl,rightEl]]], generatorImages /@ elementWord]
		]
	] /@ words

findIsomorphisms[order_, gmt_, minGenSet_, ccs1_, ccs2_, els_, max_] :=
	Module[{generatorAssociations, wordAssociation, words, homomorphisms},
		generatorAssociations = findGeneratorAssociations[order, gmt, minGenSet, ccs1, ccs2];
		wordAssociation = FixedPoint[
			Function[wordAssoc,
				Join[
					wordAssoc,
					Association @@ Cases[{PermutationProduct[#1, #2], Join[wordAssoc[#1], wordAssoc[#2]]}& @@@ Tuples[{Keys[wordAssoc], minGenSet}],
						{perm : Except[Alternatives @@ Keys[wordAssoc]], word_} :> (perm -> word)]
					]
			],
			Join[<|Cycles[{}] -> {}|>, AssociationThread[minGenSet -> List /@ Range[Length[minGenSet]]]]
		]; (*simplified version of Dimino's algorithm*)
		(*words = Function[el, GroupElementToWord[PermutationGroup[minGenSet], el]] /@ els;*)
		words = wordAssociation /@ els;
		homomorphisms = Reap[Select[
			Range[Length[generatorAssociations]],
			Function[ind, DuplicateFreeQ[Sow[finishHomomorphism[generatorAssociations[[ind]], gmt, words]]]],
			max
		]];
		Sort[Flatten[Last[homomorphisms], 1][[First[homomorphisms]]]]
	]
(*An isomorphism between two groups is a bijective homomorphism.*)
FindGroupIsomorphism[
	(group1_)?GroupQ,
	(group2_)?GroupQ,
	Optional[max_ /; MatchQ[max, _Integer?NonNegative | Infinity | All | None], 1],
	Optional[form_ /; MatchQ[form, List | Cycles | Association], List]
] :=
	Module[{order, minGenSet1, minGenSet2, newGroup1, newGroup2, gmt2, els1, els2, ccs1, ccs2, isomorphisms, perm1, perm2},
		If[MatchQ[max, 0 | None], Return[{}]];
		order = GroupOrder[group1];
		If[order != GroupOrder[group2], Return[{}]];
		(*
		{gmt1, gmt2} = GroupMultiplicationTable /@ {group1, group2};
		If[cip[gmt1, order] =!= cip[gmt2, order], Return[{}]];
		{ccs1, ccs2} = Sort /@ Map[Sort] /@ GroupConjugacyClasses /@ {group1, group2};
		If[Length /@ ccs1 =!= Length /@ ccs2, Return[{}]];
		minGenSet = findMinGenSet[group1, order];
		{els1, els2} = GroupElements /@ {group1, group2};
		ccs1 = (Function[gen, SelectFirst[ccs1, MemberQ[gen]]] /@ minGenSet) /. Thread[els1 -> Range[order]];
		ccs2 = Join @@ Function[class, ReleaseHold /@ AssociationThread[class -> HoldForm[class]]] /@ (ccs2 /. Thread[els2 -> Range[order]]);
		isomorphisms = findIsomorphisms[order, gmt2, minGenSet, ccs1, ccs2, els1, max /. All -> Infinity];
		Switch[form, Association, Function[iso, AssociationThread[els1 -> els2[[iso]]]] /@ isomorphisms, Cycles, PermutationCycles /@ isomorphisms, _, isomorphisms]
		*)

		{minGenSet1, minGenSet2} = GroupMinimalGeneratingSet /@ {group1, group2};
		{newGroup1, newGroup2} = PermutationGroup /@ {minGenSet1, minGenSet2};
		{ccs1, ccs2} = Sort /@ Map[Sort] /@ GroupConjugacyClasses /@ {newGroup1, newGroup2};
		If[Length /@ ccs1 =!= Length /@ ccs2, Return[{}]];
		gmt2 = GroupMultiplicationTable @ newGroup2;
		{els1, els2} = GroupElements /@ {newGroup1, newGroup2};
		ccs1 = (Function[gen, SelectFirst[ccs1, MemberQ[gen]]] /@ minGenSet1) /. Thread[els1 -> Range[order]];
		ccs2 = Join @@ Function[class, ReleaseHold /@ AssociationThread[class -> HoldForm[class]]] /@ (ccs2 /. Thread[els2 -> Range[order]]);
		isomorphisms = findIsomorphisms[order, gmt2, minGenSet1, ccs1, ccs2, els1, max /. All -> Infinity];
		perm1 = FindPermutation[GroupElements[group1], els1];
		perm2 = FindPermutation[els2, GroupElements[group2]];
		isomorphisms = Permute[Range @ order, PermutationProduct[perm1, FindPermutation[Range @ order, #], perm2]]& /@ isomorphisms;
		Switch[form, Association, Function[iso, AssociationThread[els1 -> els2[[iso]]]] /@ isomorphisms, Cycles, PermutationCycles /@ isomorphisms, _, isomorphisms]
	]


(*Test if two groups are isomorphic by seeing if there is at least one isomorphism between them.*)
IsomorphicGroupsQ[(group1_)?GroupQ, (group2_)?GroupQ] := Length[FindGroupIsomorphism[group1, group2, 1]] == 1


(*Compute the automorphism group Aut(G) of a group G by finding all isomorphisms from that group to itself.*)
GroupAutomorphismGroup[(group_)?GroupQ] := PermutationGroup[PermutationCycles /@ FindGroupIsomorphism[group, group, All]]


(*
If G is a group and g\[Element]G, then the mapping h->g^-1h g is an automorphism of G.
Such an automorphism is called an inner automorphism.
The set of all inner automorphisms of G endowed with the composition operation forms the inner automorphism group Inn(G) of G.
*)
InnerAutomorphismGroup[(group_)?GroupQ] :=
	Module[{gmt, inverses},
		gmt = GroupMultiplicationTable[group];
		inverses = Position[gmt, 1][[All, -1]];
		PermutationGroup[PermutationCycles /@ DeleteDuplicates[Table[gmt[[#, inverses[[conjugator]]]]& /@ gmt[[conjugator]], {conjugator, GroupOrder[group]}]]]
	]


(*A characteristic subgroup is mapped to itself by every automorphism of the parent group.*)
CharacteristicSubgroupQ[(group1_)?GroupQ, (group2_)?GroupQ] :=
	With[{elements1 = GroupElements[group1], elements2 = GroupElements[group2]},
		SubsetQ[elements1, elements2] \[And] Length[elements2] == Length[Intersection @@ Through[FindGroupIsomorphism[group1, group1, All, Association][elements2]]]
	]


(*N is a normal subgroup of G if N is invariant under conjugation by members of G.*)
NormalSubgroupQ[(group1_)?GroupQ, (group2_)?GroupQ] :=
	With[{elements1 = GroupElements[group1], elements2 = GroupElements[group2]},
		SubsetQ[elements1, elements2] \[And] SubsetQ[elements2, (#[[1]] \[PermutationProduct] #[[2]] \[PermutationProduct] InversePermutation[#[[1]]]&) /@ Tuples[{Complement[elements1, elements2], elements2}]]
	]


(*The quotient group G/N of a group G and its normal subgroup N has as elements the cosets gN, with (aN)(bN)=(ab)N.*)
QuotientGroup[(group_)?GroupQ, (normalSubgroup_)?GroupQ] /; NormalSubgroupQ[group, normalSubgroup] :=
	Module[{cosetAssociation, cosetReps, cosetRepPosition, qOrder, qgmt},
		cosetAssociation = AssociationMap[RightCosetRepresentative[normalSubgroup, #]&, GroupElements[group]];
		cosetReps = Union[Values[cosetAssociation]];
		cosetRepPosition = PositionIndex[cosetReps];
		qOrder = Length[cosetReps];
		qgmt = Table[First @ cosetRepPosition @ cosetAssociation @ (cosetReps[[i]] \[PermutationProduct] cosetReps[[j]]), {i, qOrder}, {j, qOrder}];
		PermutationGroup[PermutationCycles /@ qgmt]
	]


(*The outer automorphism group Out(G) is the quotient group Aut(G)/Inn(G).*)
OuterAutomorphismGroup[(group_)?GroupQ] := QuotientGroup[GroupAutomorphismGroup[group], InnerAutomorphismGroup[group]]


(*The commutator subgroup [G,G] is generated by all the commutators [g,h] in the group G.*)
CommutatorSubgroup[(group_)?GroupQ] :=
	PermutationGroup[DeleteDuplicates[PermutationProduct[InversePermutation[#1], InversePermutation[#2], #1, #2]& @@@ Subsets[GroupElements[group], {2}]]]
(*A group is perfect if it equals its commutator subgroup.*)
PerfectGroupQ[(group_)?GroupQ] := (GroupOrder[group] == GroupOrder[CommutatorSubgroup[group]])
(*The nth derived subgroup of a group is constructed by iterating the commutator subgroup operation n times.*)
DerivedSubgroup[(group_)?GroupQ, n_Integer?NonNegative] := Nest[CommutatorSubgroup, group, n]
(*The derived series of a group is the reverse of the list created by iterating the commutator subgroup operation n times, where the nth derived subgroup is perfect.*)
DerivedSeries[(group_)?GroupQ] := Reverse @ Most @ FixedPointList[CommutatorSubgroup, group]


(*The center of a group G is its subgroup Z(G) consisting of its elements that commute with all of its other elements.*)
GroupCenter[(group_)?GroupQ] := PermutationGroup[Join @@ Cases[GroupConjugacyClasses[group], {_}]]


groupMultiplicationTableToPermutationGroup[mat_] := PermutationGroup[FindPermutation[First @ mat, #]& /@ mat]
(*The direct product of two groups G1 and G2 is the group whose elements are the Cartesian product of G1 and G2, with the operation defined component-wise.*)
GroupDirectProduct[groups : ___?GroupQ] :=
	With[{els = Tuples[GroupElements /@ {groups}]},
		groupMultiplicationTableToPermutationGroup[Function[perms, Thread[perms \[PermutationProduct] #]& /@ els] /@ els]
	]


(*The conjugacy classes of a group G are its sets of elements that are closed under conjugation by each element g in G.*)
GroupConjugacyClasses[(group_)?GroupQ] := GroupOrbits[group, GroupElements[group]]


(* ::Section:: *)
(*End Package*)


End[]; (* End `Private` *)

EndPackage[];
