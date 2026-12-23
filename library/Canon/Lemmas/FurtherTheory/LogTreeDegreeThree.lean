import Canon.Jacobi.Symmetrization
import Canon.Jacobi.TreeMap
import Canon.Kontsevich.IntegralTreePart
import Canon.Kontsevich.StringLink
import Canon.Lemmas.Kontsevich.TwoHelixExp
import Canon.Lemmas.Jacobi.Forest.Components
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.SymmetrizationAll
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.Jacobi.TreeValues

/-!
# Three parallel chords between two strands, modulo the diagrams with a cycle

Modulo the diagrams with a cycle, the diagram of three parallel chords between two strands is the
symmetrization of three struts plus one half of the tree with four legs, two at each colour.  So
the inverse of the symmetrization map carries the cube of the chord for stacking to an element
whose part on connected trees does not vanish, while the cube of the strut for disjoint union has
no connected part: the logarithms for the two products differ from the degree `3` on.

## Main results

* `FurtherTheory.of_sub_of_permLegs_swap_mem_cyclePart`: legs of one component that follow each
  other on a strand change places modulo cycles.
* `FurtherTheory.of_mem_cyclePart_of_pair_adjacent`: a diagram in which two legs from one vertex
  follow each other on a strand vanishes modulo cycles.
* `FurtherTheory.ThreeChords.of_parallelDiagram_sub_symmetrization_mem_cyclePart`: the
  congruence for three parallel chords.
* `FurtherTheory.ThreeChords.treeMap_of_symmetrization_eq_chord_pow_three`: the tree tensor of
  what the symmetrization carries to the cube of the chord.
* `FurtherTheory.treeMap_component_log`: the logarithm for disjoint union keeps the connected
  part of every term.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheory

open Jacobi Jacobi.TangleDiagram Jacobi.SmallDiagram

section General

variable {S : Type}

/-- Legs of one component that follow each other on a strand change places modulo the diagrams
with a cycle. -/
theorem of_sub_of_permLegs_swap_mem_cyclePart {k : Type*} [CommRing k] {κ : S → SiteKind}
    (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval) (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (h : D.graph.Linked (Sum.inr p) (Sum.inr q)) :
    TangleSpace.of k κ D - TangleSpace.of k κ (D.permLegs (Equiv.swap p q)) ∈
      TangleSpace.cyclePart k κ := by
  rw [← TangleSpace.of_stu D hpq (Or.inl hs) hl]
  exact Submodule.subset_span ⟨_, hasCycle_fuse_of_linked D hpq h, rfl⟩

/-- A diagram in which two legs from one vertex follow each other on a strand vanishes modulo the
diagrams with a cycle: the exchange of the legs changes its sign. -/
theorem of_mem_cyclePart_of_pair_adjacent {k : Type*} [Field k] [CharZero k] {κ : S → SiteKind}
    (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L} {v : D.V} {i j : Fin 3}
    (hij : i ≠ j) (hs : κ s = SiteKind.interval) (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (hi : D.graph.pair (Sum.inl (v, i)) = Sum.inr p)
    (hj : D.graph.pair (Sum.inl (v, j)) = Sum.inr q) :
    TangleSpace.of k κ D ∈ TangleSpace.cyclePart k κ := by
  have hpi : D.graph.pair (Sum.inr p) = Sum.inl (v, i) := by rw [← hi, D.graph.pair_pair]
  have hqj : D.graph.pair (Sum.inr q) = Sum.inl (v, j) := by rw [← hj, D.graph.pair_pair]
  have hpq : p ≠ q := by
    rintro rfl
    exact hij (congrArg Prod.snd (Sum.inl.inj (hpi.symm.trans hqj)))
  have hlink : D.graph.Linked (Sum.inr p) (Sum.inr q) := by
    refine Diagram.Linked.trans (b := Sum.inl v) ?_ ?_
    · exact Relation.ReflTransGen.single ⟨Sum.inr p, rfl, by rw [hpi]; rfl⟩
    · exact Relation.ReflTransGen.single ⟨Sum.inl (v, j), rfl, by rw [hj]; rfl⟩
  have hiso : Iso κ (D.swapSlots v i j) (D.permLegs (Equiv.swap p q)) := by
    refine Iso.of_pair (D := D.swapSlots v i j) (E := D.permLegs (Equiv.swap p q))
      (Equiv.refl D.V) (Equiv.swap p q) (fun x => ?_) (fun t => SiteKind.SameLegs.of_eq _ rfl)
    change D.graph.pair (halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap p q) x) =
      halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap p q)
        ((D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).pair x)
    have key : ∀ y, D.graph.pair ((halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap p q)) y) =
        halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap p q)
          (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
            (D.graph.pair (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) y))) := by
      intro y
      have hh : ∀ z, (halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap p q)) z =
          Equiv.swap (Sum.inr p : HalfEdge D.V D.L) (Sum.inr q) z := by
        rintro (⟨w, n⟩ | l)
        · rw [Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
          rfl
        · exact Function.Injective.map_swap
            (f := (Sum.inr : D.L → HalfEdge D.V D.L)) Sum.inr_injective p q l
      rw [hh, hh]
      have hne : ∀ z, D.graph.pair z = Sum.inr p → z = Sum.inl (v, i) := fun z hz => by
        rw [← D.graph.pair_pair z, hz, hpi]
      have hne' : ∀ z, D.graph.pair z = Sum.inr q → z = Sum.inl (v, j) := fun z hz => by
        rw [← D.graph.pair_pair z, hz, hqj]
      have hne'' : ∀ z, D.graph.pair z = Sum.inl (v, i) → z = Sum.inr p := fun z hz => by
        rw [← D.graph.pair_pair z, hz, hi]
      have hne''' : ∀ z, D.graph.pair z = Sum.inl (v, j) → z = Sum.inr q := fun z hz => by
        rw [← D.graph.pair_pair z, hz, hj]
      simp only [Equiv.swap_apply_def]
      grind
    exact key x
  have h1 := of_sub_of_permLegs_swap_mem_cyclePart (k := k) (κ := κ) D hpq hs hl hlink
  rw [TangleSpace.of_iso hiso, TangleSpace.of_swapSlots D v hij, sub_neg_eq_add] at h1
  have h2 := Submodule.smul_mem (TangleSpace.cyclePart k κ) (2 : k)⁻¹ h1
  rwa [← two_smul k, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h2

end General

namespace ThreeChords

/-- The feet of three chords: on the strand `0` in the order of the chords, on the strand `1` in
the order `a b c`. -/
abbrev feetTable (a b c : Fin 3) : Fin 2 → List (Fin 3 × Bool) :=
  ![[(0, false), (1, false), (2, false)], [(a, true), (b, true), (c, true)]]

/-- Three chords between two strands with their feet in the order of `feetTable a b c`. -/
def orderedChords (a b c : Fin 3)
    (h : Kontsevich.stringLinkIntegral.IsFeetCode (feetTable a b c)) : TangleDiagram (Fin 2) :=
  Kontsevich.stringLinkIntegral.feetDiagram _ h

/-- The orders of three distinct chords list every foot once. -/
theorem isFeetCode_orderedChords (a b c : Fin 3) (h : [a, b, c].Nodup) :
    Kontsevich.stringLinkIntegral.IsFeetCode (feetTable a b c) := by
  have h1 : ∀ a b c : Fin 3, [a, b, c].Nodup → ∀ i, (feetTable a b c i).Nodup := by
    decide
  have h2 : ∀ a b c : Fin 3, [a, b, c].Nodup → ∀ i j, i ≠ j → ∀ x,
      x ∈ feetTable a b c i → x ∉ feetTable a b c j := by
    decide
  have h3 : ∀ a b c : Fin 3, [a, b, c].Nodup → ∀ f, ∃ i, f ∈ feetTable a b c i := by
    decide
  exact ⟨h1 a b c h, fun i i' hi x hx hx' => h2 a b c h i i' hi x hx hx', h3 a b c h⟩

/-- The diagram of three chords with the feet on the strand `1` in the order `a b c`. -/
abbrev chordsInOrder (a b c : Fin 3) (h : [a, b, c].Nodup := by decide) : TangleDiagram (Fin 2) :=
  orderedChords a b c (isFeetCode_orderedChords a b c h)

/-- The diagram of three parallel chords between two colours or strands. -/
abbrev parallelDiagram : TangleDiagram (Fin 2) :=
  chordsInOrder 0 1 2

/-- The tree with four legs, two at each of two colours, no two legs of one colour at one
vertex. -/
abbrev mixedHTree : TangleDiagram (Fin 2) :=
  strandHTree 1 0 0 1

/-- The exchange of the two legs of the tree at the site `0`. -/
abbrev legSwapZero : Equiv.Perm mixedHTree.L :=
  (Equiv.swap (1 : Fin 4) 2 :)

/-- The exchange of the two legs of the tree at the site `1`. -/
abbrev legSwapOne : Equiv.Perm mixedHTree.L :=
  (Equiv.swap (0 : Fin 4) 3 :)

/-- The class of a diagram on two strands. -/
abbrev onStrands (D : TangleDiagram (Fin 2)) :
    TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval) :=
  TangleSpace.of ℂ _ D

/-- Congruence modulo the diagrams with a cycle, on two strands. -/
abbrev CycleEq (x y : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval)) : Prop :=
  x - y ∈ TangleSpace.cyclePart ℂ (fun _ : Fin 2 => SiteKind.interval)

/-- Congruence modulo cycles is transitive. -/
theorem CycleEq.trans {x y z : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval)}
    (h : CycleEq x y) (h' : CycleEq y z) : CycleEq x z := by
  have := Submodule.add_mem _ h h'
  rwa [sub_add_sub_cancel] at this

/-- Congruence modulo cycles is symmetric. -/
theorem CycleEq.symm {x y : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.interval)}
    (h : CycleEq x y) : CycleEq y x := by
  simpa [CycleEq] using Submodule.neg_mem _ h

/-- The two legs of a tree at one strand change places modulo cycles. -/
theorem cycleEq_permLegs_mixedHTree :
    CycleEq (onStrands mixedHTree) (onStrands (mixedHTree.permLegs legSwapZero)) ∧
    CycleEq (onStrands (mixedHTree.permLegs legSwapZero))
      (onStrands ((mixedHTree.permLegs legSwapZero).permLegs legSwapOne)) ∧
    CycleEq (onStrands mixedHTree) (onStrands (mixedHTree.permLegs legSwapOne)) := by
  refine ⟨of_sub_of_permLegs_swap_mem_cyclePart mixedHTree (s := 0) (l₁ := []) (l₂ := [])
      (p := (1 : Fin 4)) (q := (2 : Fin 4)) (show (1 : Fin 4) ≠ 2 by decide) rfl rfl
      (hTreeGraph_connected_and_not_hasCycle.1.2 _ _), ?_, ?_⟩
  · exact of_sub_of_permLegs_swap_mem_cyclePart (mixedHTree.permLegs legSwapZero) (s := 1)
      (l₁ := []) (l₂ := []) (p := (0 : Fin 4)) (q := (3 : Fin 4))
      (show (0 : Fin 4) ≠ 3 by decide) rfl (by decide)
      (hTreeGraph_connected_and_not_hasCycle.1.2 _ _)
  · exact of_sub_of_permLegs_swap_mem_cyclePart mixedHTree (s := 1)
      (l₁ := []) (l₂ := []) (p := (0 : Fin 4)) (q := (3 : Fin 4))
      (show (0 : Fin 4) ≠ 3 by decide) rfl rfl
      (hTreeGraph_connected_and_not_hasCycle.1.2 _ _)

/-- Both slots of the tree turned cyclically, so that the inner edge joins the slots `2`. -/
abbrev turnTree (D : TangleDiagram (Fin 2)) (v w : D.V) : TangleDiagram (Fin 2) :=
  ((((D.swapSlots v 0 1).swapSlots v 1 2).swapSlots w 0 1).swapSlots w 1 2)

/-- Four exchanges of slots keep the class. -/
theorem onStrands_turnTree (D : TangleDiagram (Fin 2)) (v w : D.V) :
    onStrands (turnTree D v w) = onStrands D := by
  refine (TangleSpace.of_swapSlots _ _ (by decide : (1 : Fin 3) ≠ 2)).trans
    (neg_eq_iff_eq_neg.2 ?_)
  refine (TangleSpace.of_swapSlots _ _ (by decide : (0 : Fin 3) ≠ 1)).trans (congrArg Neg.neg ?_)
  refine (TangleSpace.of_swapSlots _ _ (by decide : (1 : Fin 3) ≠ 2)).trans
    (neg_eq_iff_eq_neg.2 ?_)
  exact TangleSpace.of_swapSlots _ _ (by decide : (0 : Fin 3) ≠ 1)

/-- A foot on the strand `0` is none on the strand `1`. -/
theorem foot_ne (i j : Fin 3) : (i, false) ≠ (j, true) := fun h =>
  Bool.noConfusion (congrArg Prod.snd h)

/-- The STU relation at two feet on the strand `1` that follow each other. -/
theorem onStrands_fuse_chordsInOrder {a b c a' b' c' : Fin 3} {h : [a, b, c].Nodup}
    {h' : [a', b', c'].Nodup} {i j : Fin 3} (hij : (i, true) ≠ (j, true))
    {l₁ l₂ : List (Fin 3 × Bool)}
    (hl : feetTable a b c 1 = l₁ ++ (i, true) :: (j, true) :: l₂)
    (hl' : ∀ t, feetTable a' b' c' t = (feetTable a b c t).map (Equiv.swap (i, true) (j, true))) :
    onStrands ((chordsInOrder a b c h).fuse (i, true) (j, true) hij) =
      onStrands (chordsInOrder a b c h) - onStrands (chordsInOrder a' b' c' h') := by
  refine (TangleSpace.of_stu (chordsInOrder a b c h) (s := 1) (p := (i, true)) (q := (j, true))
    hij (Or.inl rfl) hl).trans (congrArg _ (TangleSpace.of_iso (Iso.of_pair
      (D := chordsInOrder a' b' c' h')
      (E := (chordsInOrder a b c h).permLegs (Equiv.swap (i, true) (j, true)))
      (Equiv.refl _) (Equiv.refl _) (fun x => ?_)
      (fun t => SiteKind.SameLegs.of_eq _ (((hl' t).symm.trans (List.map_id _).symm))))))
  rcases x with ⟨v, _⟩ | l
  · exact v.elim0
  · rfl

/-- The orders `1 0 2` of three chords with the feet `0` and `2` on the strand `1` merged. -/
abbrev oneMerged : TangleDiagram (Fin 2) :=
  (chordsInOrder 1 0 2).fuse ((0 : Fin 3), true) ((2 : Fin 3), true)
    (show ((0 : Fin 3), true) ≠ ((2 : Fin 3), true) by decide)

/-- The orders `0 2 1` with the feet `0` and `2` on the strand `1` merged. -/
abbrev otherMerged : TangleDiagram (Fin 2) :=
  (chordsInOrder 0 2 1).fuse ((0 : Fin 3), true) ((2 : Fin 3), true)
    (show ((0 : Fin 3), true) ≠ ((2 : Fin 3), true) by decide)

/-- The foot `i` on the strand `0` of the diagrams `oneMerged` and `otherMerged`. -/
abbrev mergedFoot (i : Fin 3) : {l : Fin 3 × Bool // l ≠ ((2 : Fin 3), true)} :=
  ⟨(i, false), foot_ne i 2⟩

/-- The first two of these feet are distinct. -/
theorem mergedFoot_ne : mergedFoot 0 ≠ mergedFoot 1 := fun h =>
  (by decide : ((0 : Fin 3), false) ≠ ((1 : Fin 3), false)) (congrArg Subtype.val h)

/-- The vertices of the diagram with two merges, as those of the tree. -/
def twiceMergedVertex : Option (Option (Fin 0)) ≃ Fin 2 where
  toFun o := if o = none then 1 else 0
  invFun i := if i = 1 then none else some none
  left_inv := by decide
  right_inv := by decide

/-- The legs of the diagram with two merges, as those of the tree. -/
def twiceMergedLeg : {l : {l : Fin 3 × Bool // l ≠ (2, true)} // l ≠ mergedFoot 1} ≃ Fin 4 where
  toFun l := if l.1.1 = (0, true) then 0 else if l.1.1 = (2, false) then 1
    else if l.1.1 = (0, false) then 2 else 3
  invFun := ![⟨⟨(0, true), by decide⟩, by decide⟩, ⟨mergedFoot 2, by decide⟩,
    ⟨mergedFoot 0, by decide⟩, ⟨⟨(1, true), by decide⟩, by decide⟩]
  left_inv := by decide
  right_inv := by decide

/-- Two merges in the three chords of the orders `1 0 2` give the tree. -/
theorem iso_twiceMerged :
    Iso (fun _ : Fin 2 => SiteKind.interval)
      (oneMerged.fuse (mergedFoot 0) (mergedFoot 1) mergedFoot_ne)
      (turnTree ((mixedHTree.permLegs legSwapZero).permLegs legSwapOne)
        (0 : Fin 2) (1 : Fin 2)) := by
  refine Iso.of_pair
    (D := oneMerged.fuse (mergedFoot 0) (mergedFoot 1) mergedFoot_ne)
    (E := turnTree ((mixedHTree.permLegs legSwapZero).permLegs legSwapOne)
      (0 : Fin 2) (1 : Fin 2)) twiceMergedVertex twiceMergedLeg ?_
    (fun t => SiteKind.SameLegs.of_eq _ ?_)
  · decide +kernel
  · fin_cases t <;> rfl

/-- Two merges in the three chords of the orders `0 2 1` give the tree. -/
theorem iso_otherMerged :
    Iso (fun _ : Fin 2 => SiteKind.interval)
      (otherMerged.fuse (mergedFoot 0) (mergedFoot 1) mergedFoot_ne)
      (turnTree (mixedHTree.permLegs legSwapZero) (0 : Fin 2) (1 : Fin 2)) := by
  refine Iso.of_pair
    (D := otherMerged.fuse (mergedFoot 0) (mergedFoot 1) mergedFoot_ne)
    (E := turnTree (mixedHTree.permLegs legSwapZero) (0 : Fin 2) (1 : Fin 2))
    twiceMergedVertex twiceMergedLeg ?_ (fun t => SiteKind.SameLegs.of_eq _ ?_)
  · decide +kernel
  · fin_cases t <;> rfl

/-- In three chords with the middle one merged between the outer ones, the tree appears: the
difference of the orders `1 0 2` and `1 2 0`. -/
theorem cycleEq_chords_102_120 :
    CycleEq (onStrands (chordsInOrder 1 0 2) - onStrands (chordsInOrder 1 2 0))
      (onStrands mixedHTree) := by
  rw [← onStrands_fuse_chordsInOrder (h := by decide) (h' := by decide) (i := 0) (j := 2)
    (by decide) (l₁ := [((1 : Fin 3), true)]) (l₂ := []) rfl (by decide)]
  have h1 : CycleEq (onStrands oneMerged)
      (onStrands (oneMerged.fuse (mergedFoot 0) (mergedFoot 1) mergedFoot_ne)) := by
    rw [CycleEq, onStrands, onStrands, TangleSpace.of_stu oneMerged (s := 0)
      (l₁ := []) (l₂ := [mergedFoot 2]) (p := mergedFoot 0) (q := mergedFoot 1)
      mergedFoot_ne (Or.inl rfl) rfl, sub_sub_cancel]
    exact of_mem_cyclePart_of_pair_adjacent _ (s := 0) (l₁ := [mergedFoot 1]) (l₂ := [])
      (p := mergedFoot 0) (q := mergedFoot 2) (v := none) (i := 2) (j := 1) (by decide) rfl
      (by decide) (by decide) (by decide)
  refine h1.trans ?_
  exact Eq.mpr (congrArg (fun z => CycleEq z (onStrands mixedHTree))
    ((TangleSpace.of_iso iso_twiceMerged).symm.trans (onStrands_turnTree _ _ _)))
    (cycleEq_permLegs_mixedHTree.1.trans cycleEq_permLegs_mixedHTree.2.1).symm

/-- The tree appears in the difference of the orders `0 2 1` and `2 0 1`. -/
theorem cycleEq_chords_021_201 :
    CycleEq (onStrands (chordsInOrder 0 2 1) - onStrands (chordsInOrder 2 0 1))
      (onStrands mixedHTree) := by
  rw [← onStrands_fuse_chordsInOrder (h := by decide) (h' := by decide) (i := 0) (j := 2)
    (by decide) (l₁ := []) (l₂ := [((1 : Fin 3), true)]) rfl (by decide)]
  have h1 : CycleEq (onStrands otherMerged)
      (onStrands (otherMerged.fuse (mergedFoot 0) (mergedFoot 1) mergedFoot_ne)) := by
    rw [CycleEq, onStrands, onStrands, TangleSpace.of_stu otherMerged (s := 0)
      (l₁ := []) (l₂ := [mergedFoot 2]) (p := mergedFoot 0) (q := mergedFoot 1)
      mergedFoot_ne (Or.inl rfl) rfl, sub_sub_cancel]
    exact of_mem_cyclePart_of_pair_adjacent _ (s := 0) (l₁ := [mergedFoot 1]) (l₂ := [])
      (p := mergedFoot 0) (q := mergedFoot 2) (v := none) (i := 2) (j := 1) (by decide) rfl
      (by decide) (by decide) (by decide)
  refine h1.trans ?_
  exact Eq.mpr (congrArg (fun z => CycleEq z (onStrands mixedHTree))
    ((TangleSpace.of_iso iso_otherMerged).symm.trans (onStrands_turnTree _ _ _)))
    cycleEq_permLegs_mixedHTree.1.symm

/-- Two orders that differ at two feet whose chords end in adjacent feet on the strand `0` agree
modulo cycles: the orders `0 1 2` and `1 0 2`. -/
theorem cycleEq_chords_012_102 :
    CycleEq (onStrands (chordsInOrder 0 1 2)) (onStrands (chordsInOrder 1 0 2)) := by
  rw [CycleEq, ← onStrands_fuse_chordsInOrder (h := by decide) (h' := by decide) (i := 0) (j := 1)
    (by decide) (l₁ := []) (l₂ := [((2 : Fin 3), true)]) rfl (by decide)]
  exact of_mem_cyclePart_of_pair_adjacent _ (s := 0) (l₁ := []) (l₂ := [⟨_, foot_ne 2 1⟩])
    (p := ⟨_, foot_ne 0 1⟩) (q := ⟨_, foot_ne 1 1⟩)
    (v := none) (i := 2) (j := 1) (by decide) rfl rfl rfl rfl

/-- The orders `0 1 2` and `0 2 1` agree modulo cycles. -/
theorem cycleEq_chords_012_021 :
    CycleEq (onStrands (chordsInOrder 0 1 2)) (onStrands (chordsInOrder 0 2 1)) := by
  rw [CycleEq, ← onStrands_fuse_chordsInOrder (h := by decide) (h' := by decide) (i := 1) (j := 2)
    (by decide) (l₁ := [((0 : Fin 3), true)]) (l₂ := []) rfl (by decide)]
  exact of_mem_cyclePart_of_pair_adjacent _ (s := 0) (l₁ := [⟨_, foot_ne 0 2⟩]) (l₂ := [])
    (p := ⟨_, foot_ne 1 2⟩) (q := ⟨_, foot_ne 2 2⟩)
    (v := none) (i := 2) (j := 1) (by decide) rfl rfl rfl rfl

/-- The orders `1 2 0` and `2 1 0` agree modulo cycles. -/
theorem cycleEq_chords_120_210 :
    CycleEq (onStrands (chordsInOrder 1 2 0)) (onStrands (chordsInOrder 2 1 0)) := by
  rw [CycleEq, ← onStrands_fuse_chordsInOrder (h := by decide) (h' := by decide) (i := 1) (j := 2)
    (by decide) (l₁ := []) (l₂ := [((0 : Fin 3), true)]) rfl (by decide)]
  exact of_mem_cyclePart_of_pair_adjacent _ (s := 0) (l₁ := [⟨_, foot_ne 0 2⟩]) (l₂ := [])
    (p := ⟨_, foot_ne 1 2⟩) (q := ⟨_, foot_ne 2 2⟩)
    (v := none) (i := 2) (j := 1) (by decide) rfl rfl rfl rfl

/-- How many times the tree occurs in the difference between the parallel chords and the chords
in the order `a b c`: once for the orders `1 2 0`, `2 0 1`, `2 1 0`, not for the others. -/
def treeCount (a b c : Fin 3) : ℕ :=
  if [a, b, c] = [1, 2, 0] ∨ [a, b, c] = [2, 0, 1] ∨ [a, b, c] = [2, 1, 0] then 1 else 0

/-- Every order of the feet is the parallel one less the tree as often as `treeCount` says,
modulo cycles. -/
theorem cycleEq_chordsInOrder (a b c : Fin 3) (h : [a, b, c].Nodup) :
    CycleEq (onStrands (chordsInOrder a b c h))
      (onStrands parallelDiagram - treeCount a b c • onStrands mixedHTree) := by
  have h120 : CycleEq (onStrands (chordsInOrder 1 2 0))
      (onStrands parallelDiagram - onStrands mixedHTree) := by
    have h1 := Submodule.neg_mem _ (Submodule.add_mem _ cycleEq_chords_102_120
      cycleEq_chords_012_102)
    rw [CycleEq]
    convert h1 using 1
    abel
  have h201 : CycleEq (onStrands (chordsInOrder 2 0 1))
      (onStrands parallelDiagram - onStrands mixedHTree) := by
    have h1 := Submodule.neg_mem _ (Submodule.add_mem _ cycleEq_chords_021_201
      cycleEq_chords_012_021)
    rw [CycleEq]
    convert h1 using 1
    abel
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
      | exact absurd h (by decide)
      | (rw [show treeCount _ _ _ = 1 by decide, one_smul]
         first
           | exact h120
           | exact h201
           | exact cycleEq_chords_120_210.symm.trans h120)
      | (rw [show treeCount _ _ _ = 0 by decide, zero_smul, sub_zero]
         first
           | exact cycleEq_chords_012_102.symm
           | exact cycleEq_chords_012_021.symm
           | exact (show CycleEq (onStrands parallelDiagram) (onStrands parallelDiagram) by
              simp [CycleEq]))

/-- The six orders of three chords. -/
def sixOrders : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 1 2]

/-- The feet `false` (on the strand `0`) or `true` (on the strand `1`) of the chords in the order
`σ`. -/
def feetList (b : Bool) (σ : Equiv.Perm (Fin 3)) : List (Fin 3 × Bool) :=
  [(σ 0, b), (σ 1, b), (σ 2, b)]

/-- The parallel chords with the feet on the two strands reordered. -/
abbrev reordered (σ τ : Equiv.Perm (Fin 3)) : TangleDiagram (Fin 2) :=
  (parallelDiagram.setLegs 1 (feetList true τ)).setLegs 0 (feetList false σ)

/-- The feet on each strand in any order are a reordering of the feet in the first order. -/
theorem feetList_perm : ∀ (b : Bool) (σ : Equiv.Perm (Fin 3)),
    (feetList b σ).Perm (feetList b 1) := by
  decide +kernel

/-- Renumbering the chords brings reordered parallel chords to an order of the feet on the
strand `1` alone. -/
theorem cycleEq_reordered (σ τ : Equiv.Perm (Fin 3)) :
    CycleEq (onStrands (reordered σ τ)) (onStrands parallelDiagram -
      treeCount (σ.symm (τ 0)) (σ.symm (τ 1)) (σ.symm (τ 2)) • onStrands mixedHTree) := by
  have hn : [σ.symm (τ 0), σ.symm (τ 1), σ.symm (τ 2)].Nodup :=
    List.Nodup.map (f := fun i => σ.symm (τ i)) (σ.symm.injective.comp τ.injective)
      (by decide : ([0, 1, 2] : List (Fin 3)).Nodup)
  refine CycleEq.trans ?_ (cycleEq_chordsInOrder _ _ _ hn)
  rw [CycleEq, show onStrands (reordered σ τ) = onStrands (chordsInOrder _ _ _ hn) from ?_,
    sub_self]
  · exact Submodule.zero_mem _
  refine TangleSpace.of_iso (Iso.of_pair (D := chordsInOrder _ _ _ hn) (E := reordered σ τ)
    (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl Bool)) (fun x => ?_)
    (fun t => SiteKind.SameLegs.of_eq _ ?_))
  · rcases x with ⟨v, _⟩ | ⟨j, b⟩
    · exact v.elim0
    · cases b <;> rfl
  · have h1 : (parallelDiagram.setLegs 1 (feetList true τ)).legs 0 = feetList false 1 :=
      (setLegs_legs_of_ne parallelDiagram _ (by decide)).trans rfl
    have h2 : (reordered σ τ).legs 0 = feetList false σ :=
      setLegs_legs_self _ (h1 ▸ feetList_perm false σ)
    have h3 : (reordered σ τ).legs 1 = feetList true τ :=
      (setLegs_legs_of_ne _ _ (by decide)).trans
        (setLegs_legs_self _ (feetList_perm true τ))
    fin_cases t
    · exact h2
    · refine h3.trans ?_
      change _ = [(σ (σ.symm (τ 0)), true), (σ (σ.symm (τ 1)), true), (σ (σ.symm (τ 2)), true)]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl

/-- The permutations of a list of three entries. -/
theorem permutations_triple {α : Type*} (a b c : α) :
    [a, b, c].permutations =
      [[a, b, c], [b, a, c], [c, b, a], [b, c, a], [c, a, b], [a, c, b]] := by
  simp [List.permutations, List.permutationsAux_cons, List.permutationsAux_nil,
    List.permutationsAux2]

/-- The reorderings of three parallel chords at both colours are the thirty-six pairs of orders
of their feet. -/
theorem reorderings_parallelDiagram :
    parallelDiagram.reorderings [0, 1] =
      sixOrders.flatMap fun τ => sixOrders.map fun σ => reordered σ τ := by
  have hperm : ∀ b : Bool, (feetList b 1).permutations = sixOrders.map (feetList b) := by
    intro b
    rw [feetList, permutations_triple]
    cases b <;> decide +kernel
  have h1 : ∀ q, (parallelDiagram.setLegs 1 q).legs 0 = feetList false 1 := fun q =>
    (setLegs_legs_of_ne parallelDiagram q (by decide)).trans rfl
  rw [reorderings_cons, reorderings_cons, reorderings_nil, List.flatMap_singleton]
  have h0 : ((parallelDiagram.legs 1).permutations : List (List (Fin 3 × Bool))) =
      sixOrders.map (feetList true) := hperm true
  erw [h0]
  erw [List.map_map, List.flatMap_map]
  refine List.flatMap_congr fun τ _ => ?_
  change ((parallelDiagram.setLegs 1 (feetList true τ)).legs 0).permutations.map _ = _
  erw [h1, hperm, List.map_map]

/-- A sum of terms each congruent to `P - n • H`. -/
theorem sum_sub_mem_of_forall {M ι : Type*} [AddCommGroup M] [Module ℂ M] (N : Submodule ℂ M)
    (P H : M) (f : ι → M) (n : ι → ℕ) : ∀ l : List ι,
    (∀ i ∈ l, f i - (P - n i • H) ∈ N) →
      (l.map f).sum - ((l.length : ℂ) • P - ((l.map n).sum : ℂ) • H) ∈ N := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons i l ih =>
    intro h
    have h1 := Submodule.add_mem N (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
    convert h1 using 1
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul, Nat.cast_smul_eq_nsmul]
    abel

/-- Modulo cycles the symmetrization of three parallel struts is the diagram of three parallel
chords less one half of the tree. -/
theorem symmetrization_parallelDiagram_sub_mem_cyclePart
    (hl : (List.finRange 2).Nodup)
    (h : ∀ s ∈ List.finRange 2, (fun _ : Fin 2 => SiteKind.asterisk) s = SiteKind.asterisk ∧
      (fun _ : Fin 2 => SiteKind.interval) s = SiteKind.interval)
    (hκ : ∀ t, t ∉ List.finRange 2 →
      (fun _ : Fin 2 => SiteKind.interval) t = (fun _ : Fin 2 => SiteKind.asterisk) t) :
    symmetrization ℂ (List.finRange 2) (fun _ : Fin 2 => SiteKind.asterisk)
        (fun _ : Fin 2 => SiteKind.interval) hl h hκ
        (TangleSpace.of ℂ _ parallelDiagram) -
      (onStrands parallelDiagram - (2 : ℂ)⁻¹ • onStrands mixedHTree) ∈
        TangleSpace.cyclePart ℂ (fun _ : Fin 2 => SiteKind.interval) := by
  rw [symmetrization_of, show List.finRange 2 = [0, 1] from rfl, reorderings_parallelDiagram]
  have hlist : (List.flatMap (fun τ => sixOrders.map fun σ => reordered σ τ) sixOrders) =
      (sixOrders ×ˢ sixOrders).map fun x => reordered x.2 x.1 := by
    simp [SProd.sprod, List.product, List.map_flatMap, Function.comp_def]
  rw [hlist, List.map_map]
  have h1 := sum_sub_mem_of_forall (TangleSpace.cyclePart ℂ (fun _ : Fin 2 => SiteKind.interval))
    (onStrands parallelDiagram) (onStrands mixedHTree)
    (fun x : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) => onStrands (reordered x.2 x.1))
    (fun x => treeCount (x.2.symm (x.1 0)) (x.2.symm (x.1 1)) (x.2.symm (x.1 2)))
    (sixOrders ×ˢ sixOrders) fun x _ => cycleEq_reordered x.2 x.1
  have hlen : (sixOrders ×ˢ sixOrders).length = 36 := by decide +kernel
  have hcount : ((sixOrders ×ˢ sixOrders).map fun x =>
      treeCount (x.2.symm (x.1 0)) (x.2.symm (x.1 1)) (x.2.symm (x.1 2))).sum = 18 := by
    decide +kernel
  rw [hlen, hcount] at h1
  have h2 := Submodule.smul_mem _ ((36 : ℂ)⁻¹) h1
  convert h2 using 1
  have hn : ∀ s : Fin 2, parallelDiagram.numLegs s = 3 := by decide
  simp only [List.map_cons, List.map_nil, hn, Function.comp_def, List.prod_cons, List.prod_nil,
    mul_one, smul_sub, smul_smul]
  norm_num [Nat.factorial]

/-- The free tree with two legs of each colour symmetrizes, modulo cycles, to the tree on the
strands. -/
theorem symmetrization_mixedHTree_sub_mem_cyclePart
    (hl : (List.finRange 2).Nodup)
    (h : ∀ s ∈ List.finRange 2, (fun _ : Fin 2 => SiteKind.asterisk) s = SiteKind.asterisk ∧
      (fun _ : Fin 2 => SiteKind.interval) s = SiteKind.interval)
    (hκ : ∀ t, t ∉ List.finRange 2 →
      (fun _ : Fin 2 => SiteKind.interval) t = (fun _ : Fin 2 => SiteKind.asterisk) t) :
    symmetrization ℂ (List.finRange 2) (fun _ : Fin 2 => SiteKind.asterisk)
        (fun _ : Fin 2 => SiteKind.interval) hl h hκ (TangleSpace.of ℂ _ mixedHTree) -
      onStrands mixedHTree ∈ TangleSpace.cyclePart ℂ (fun _ : Fin 2 => SiteKind.interval) := by
  rw [symmetrization_of,
    reorderings_two mixedHTree (x := (1 : Fin 4)) (y := (2 : Fin 4)) (z := (0 : Fin 4))
      (w := (3 : Fin 4)) rfl rfl]
  obtain ⟨h1, h12, h2⟩ := cycleEq_permLegs_mixedHTree
  have e1 : CycleEq (onStrands (mixedHTree.setLegs 0 [(2 : Fin 4), (1 : Fin 4)]))
      (onStrands mixedHTree) :=
    (show onStrands (mixedHTree.setLegs 0 [(2 : Fin 4), (1 : Fin 4)]) =
        onStrands (mixedHTree.permLegs legSwapZero) from TangleSpace.of_iso (Iso.of_pair
      (D := mixedHTree.permLegs legSwapZero)
      (E := mixedHTree.setLegs 0 [(2 : Fin 4), (1 : Fin 4)]) (Equiv.refl _) (Equiv.refl _)
      (by decide +kernel)
      (fun t => SiteKind.SameLegs.of_eq _ (by fin_cases t <;> decide +kernel)))) ▸ h1.symm
  have e2 : CycleEq (onStrands (mixedHTree.setLegs 1 [(3 : Fin 4), (0 : Fin 4)]))
      (onStrands mixedHTree) :=
    (show onStrands (mixedHTree.setLegs 1 [(3 : Fin 4), (0 : Fin 4)]) =
        onStrands (mixedHTree.permLegs legSwapOne) from TangleSpace.of_iso (Iso.of_pair
      (D := mixedHTree.permLegs legSwapOne)
      (E := mixedHTree.setLegs 1 [(3 : Fin 4), (0 : Fin 4)]) (Equiv.refl _) (Equiv.refl _)
      (by decide +kernel)
      (fun t => SiteKind.SameLegs.of_eq _ (by fin_cases t <;> decide +kernel)))) ▸ h2.symm
  have e3 : CycleEq (onStrands ((mixedHTree.setLegs 1 [(3 : Fin 4), (0 : Fin 4)]).setLegs 0
      [(2 : Fin 4), (1 : Fin 4)])) (onStrands mixedHTree) :=
    (show onStrands ((mixedHTree.setLegs 1 [(3 : Fin 4), (0 : Fin 4)]).setLegs 0
        [(2 : Fin 4), (1 : Fin 4)]) =
        onStrands ((mixedHTree.permLegs legSwapZero).permLegs legSwapOne) from
      TangleSpace.of_iso (Iso.of_pair
      (D := (mixedHTree.permLegs legSwapZero).permLegs legSwapOne)
      (E := (mixedHTree.setLegs 1 [(3 : Fin 4), (0 : Fin 4)]).setLegs 0
        [(2 : Fin 4), (1 : Fin 4)]) (Equiv.refl _) (Equiv.refl _)
      (by decide +kernel)
      (fun t => SiteKind.SameLegs.of_eq _ (by fin_cases t <;> decide +kernel)))) ▸
      (h1.trans h12).symm
  have hs := Submodule.smul_mem _ (4 : ℂ)⁻¹ (Submodule.add_mem _ (Submodule.add_mem _ e1 e2) e3)
  convert hs using 1
  have hn : ∀ s : Fin 2, mixedHTree.numLegs s = 2 := by decide
  rw [show List.finRange 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, hn, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero]
  norm_num [Nat.factorial]
  module

/-- Modulo cycles three parallel chords on the strands are the symmetrization of three struts
plus one half of the tree. -/
theorem of_parallelDiagram_sub_symmetrization_mem_cyclePart
    (hl : (List.finRange 2).Nodup)
    (h : ∀ s ∈ List.finRange 2, (fun _ : Fin 2 => SiteKind.asterisk) s = SiteKind.asterisk ∧
      (fun _ : Fin 2 => SiteKind.interval) s = SiteKind.interval)
    (hκ : ∀ t, t ∉ List.finRange 2 →
      (fun _ : Fin 2 => SiteKind.interval) t = (fun _ : Fin 2 => SiteKind.asterisk) t) :
    onStrands parallelDiagram -
      symmetrization ℂ (List.finRange 2) (fun _ : Fin 2 => SiteKind.asterisk)
        (fun _ : Fin 2 => SiteKind.interval) hl h hκ
        (TangleSpace.of ℂ _ parallelDiagram + (2 : ℂ)⁻¹ • TangleSpace.of ℂ _ mixedHTree) ∈
      TangleSpace.cyclePart ℂ (fun _ : Fin 2 => SiteKind.interval) := by
  have h1 := symmetrization_parallelDiagram_sub_mem_cyclePart hl h hκ
  have h2 := Submodule.smul_mem _ (2 : ℂ)⁻¹ (symmetrization_mixedHTree_sub_mem_cyclePart hl h hκ)
  have h3 := Submodule.neg_mem _ (Submodule.add_mem _ h1 h2)
  convert h3 using 1
  rw [map_add, map_smul, smul_sub]
  abel

/-- Three struts are no tree. -/
theorem treeMap_parallelDiagram :
    treeMap ℂ 2 (TangleSpace.of ℂ _ parallelDiagram) = 0 := by
  refine treeMap_of_not_isTree ℂ 2 fun h => ?_
  have h01 := Diagram.Linked.apply_eq (D := parallelDiagram.graph)
    (Sum.elim (fun v : Fin 0 => v.elim0) fun l : Fin 3 × Bool => l.1)
    (by
      rintro (⟨v, _⟩ | ⟨j, b⟩)
      · exact v.elim0
      · cases b <;> rfl)
    (h.1.2 (Sum.inr ((0 : Fin 3), false)) (Sum.inr ((1 : Fin 3), false)))
  exact absurd h01 (by decide)

section

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The tree with two legs of each colour has a non-zero tensor in `H ⊗ L(H)`: the map of the
free Lie algebra to the matrices of size `2` that sends the two colours to the elementary
nilpotent matrices does not kill its component at the colour `0`. -/
theorem treeMap_mixedHTree_ne_zero :
    treeMap ℂ 2 (TangleSpace.of ℂ _ mixedHTree) ≠ 0 := by
  intro h0
  rw [treeMap_of_isTree ℂ 2 (strandHTree_isTree 1 0 0 1), strandHTree_treeTensor] at h0
  let g : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 0, 0], !![0, 0; 1, 0]]
  let ψ : FreeLieAlgebra ℂ (Fin 2) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    (FreeLieAlgebra.lift ℂ g).toLinearMap
  have hψ : ∀ x, ψ x = FreeLieAlgebra.lift ℂ g x := fun _ => rfl
  let φ : (Fin 2 →₀ ℂ) ⊗[ℂ] FreeLieAlgebra ℂ (Fin 2) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    TensorProduct.lift (((LinearMap.lsmul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).comp
      (Finsupp.lapply (0 : Fin 2))).compl₂ ψ)
  have hφ := congrArg φ h0
  simp only [φ, map_add, map_zero, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.comp_apply, LinearMap.lsmul_apply, Finsupp.lapply_apply, hψ, LieHom.map_lie,
    FreeLieAlgebra.lift_of_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), one_smul] at hφ
  have h10 := congrFun (congrFun hφ 1) 0
  norm_num [g, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] at h10

end

/-- The cube of the chord between two strands, for stacking, is the diagram of three parallel
chords. -/
theorem ofFeet_chord_pow_three :
    Kontsevich.stringLinkIntegral.ofFeet (![[(0, false)], [(0, true)]] :
        Fin 2 → List (Fin 1 × Bool)) ^ 3 = onStrands parallelDiagram := by
  have h01 : ((0 : Fin 2), (1 : Fin 2)).1 ≠ ((0 : Fin 2), (1 : Fin 2)).2 := by decide
  have h1 : (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) =
      Kontsevich.stringLinkIntegral.chordsWord ![((0 : Fin 2), (1 : Fin 2))] := by decide
  have h3 : Kontsevich.stringLinkIntegral.chordsWord (fun _ : Fin 3 => ((0 : Fin 2), (1 : Fin 2))) =
      ![[(0, false), (1, false), (2, false)], [(0, true), (1, true), (2, true)]] := by
    decide
  rw [h1, ← Kontsevich.stringLinkIntegral.ofFeet_chordsWord_const h01, h3,
    Kontsevich.stringLinkIntegral.ofFeet, dif_pos (isFeetCode_orderedChords 0 1 2 (by decide))]
  rfl

/-- The chord between two strands. -/
theorem of_strandChord_eq_ofFeet :
    TangleSpace.of ℂ (fun _ : Fin 2 => SiteKind.interval) (strandChord 0 1) =
      Kontsevich.stringLinkIntegral.ofFeet
        (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) := by
  have hd : ∀ i j, i ≠ j → ∀ x, x ∈ (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) i →
      x ∉ (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) j := by decide
  have hW : Kontsevich.stringLinkIntegral.IsFeetCode
      (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) :=
    ⟨by decide, fun i j h x hx hy => hd i j h x hx hy, by decide⟩
  rw [Kontsevich.stringLinkIntegral.ofFeet, dif_pos hW]
  refine (TangleSpace.of_iso (Iso.of_pair (D := strandChord 0 1)
    (E := Kontsevich.stringLinkIntegral.feetDiagram _ hW) (Equiv.equivOfIsEmpty Empty (Fin 0))
    (⟨![(0, false), (0, true)], fun x => if x.2 then 1 else 0, by decide, by decide⟩ :
      Fin 2 ≃ Fin 1 × Bool) ?_ fun s => ?_)).symm
  · rintro (⟨v, -⟩ | l)
    · exact v.elim
    · fin_cases l <;> rfl
  · fin_cases s <;> exact SiteKind.SameLegs.of_eq _ rfl

/-- If the symmetrization of an element of the diagrams with legs of two colours is `c` times the
cube of the chord, its tree tensor is that of the tree with two legs of each colour, times
`c / 2`. -/
theorem treeMap_of_symmetrization_eq_chord_pow_three {c : ℂ}
    {x : TangleSpace ℂ (fun _ : Fin 2 => SiteKind.asterisk)}
    (hx : symmetrization ℂ (List.finRange 2) (fun _ : Fin 2 => SiteKind.asterisk)
        (fun _ : Fin 2 => SiteKind.interval) (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) x =
      c • TangleSpace.of ℂ _ (strandChord 0 1) ^ 3) :
    treeMap ℂ 2 x = (c / 2) • treeMap ℂ 2 (TangleSpace.of ℂ _ mixedHTree) := by
  have h := Submodule.smul_mem _ c (of_parallelDiagram_sub_symmetrization_mem_cyclePart
    (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht))
  rw [smul_sub, ← ofFeet_chord_pow_three, ← of_strandChord_eq_ofFeet, ← hx, ← map_smul, ← map_sub,
    symmetrization_mem_cyclePart_iff _ _ _ (fun _ e => by cases e)] at h
  rw [treeMap_eq_of_sub_mem_cyclePart ℂ 2 h, map_smul, map_add, map_smul,
    treeMap_parallelDiagram, zero_add, smul_smul, div_eq_mul_inv]

end ThreeChords

/-- The product for disjoint union of two elements of positive degree has no connected part. -/
theorem treeMap_mul_eq_zero {k : Type*} [CommRing k] {m i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {x y : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ TangleSpace.degreePart k (fun _ : Fin m => SiteKind.asterisk) i)
    (hy : y ∈ TangleSpace.degreePart k (fun _ : Fin m => SiteKind.asterisk) j) :
    treeMap k m (x * y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, rfl, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨E, rfl, rfl⟩ := hb
      change treeMap k m (TangleSpace.stack k _ (forall_asterisk_free m) _ _) = 0
      rw [TangleSpace.stack_of_of]
      refine treeMap_of_not_isTree k m fun hT => ?_
      have hne : ∀ F : TangleDiagram (Fin m), 0 < F.degree → Nonempty F.L := fun F hF => by
        by_contra hL
        have hV : IsEmpty F.V := ⟨fun v => hL ⟨(F.linked_leg v).choose⟩⟩
        have hL' : IsEmpty F.L := not_nonempty_iff.mp hL
        have h0 : F.degree = 0 := by simp [TangleDiagram.degree]
        omega
      obtain ⟨a⟩ := hne D hi
      obtain ⟨b⟩ := hne E hj
      have key := Diagram.Linked.apply_eq (D := (D.stack E).graph)
        (Sum.elim (Sum.elim (fun _ : D.V => true) fun _ : E.V => false)
          (Sum.elim (fun _ : D.L => true) fun _ : E.L => false))
        (by
          intro x
          obtain ⟨x | x, rfl⟩ := (Diagram.sumEquiv D.V E.V D.L E.L).surjective x
          · rw [stack_pair_inl]
            rcases D.graph.pair x with ⟨v, n⟩ | l <;> rcases x with ⟨w, o⟩ | l' <;> rfl
          · rw [stack_pair_inr]
            rcases E.graph.pair x with ⟨v, n⟩ | l <;> rcases x with ⟨w, o⟩ | l' <;> rfl)
        (hT.1.2 (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr b)))
      exact Bool.noConfusion key
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]

/-- The logarithm for disjoint union keeps the connected part of every term: the powers of
`g - 1` above the first are sums of products. -/
theorem treeMap_component_log {m : ℕ}
    {g : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hg : GradedCompletion.component _ 0 g = 1) {d : ℕ} (hd : 0 < d) :
    treeMap ℂ m (GradedCompletion.component _ d (GradedCompletion.log g)) =
      treeMap ℂ m (GradedCompletion.component _ d g) := by
  have h0 : GradedCompletion.component _ 0 (g - 1) = 0 := by
    rw [map_sub, hg, GradedCompletion.component_one, if_pos rfl, sub_self]
  have hpow : ∀ n : ℕ, GradedCompletion.component _ 0 ((g - 1) ^ (n + 1)) = 0 := fun n => by
    rw [pow_succ, GradedCompletion.component_zero_mul, h0, mul_zero]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [GradedCompletion.component_log, map_sum, Finset.sum_range_succ', Finset.sum_eq_zero,
    zero_add]
  · rw [zero_add, pow_one, map_sub, GradedCompletion.component_one, if_neg (Nat.succ_ne_zero e),
      sub_zero]
    simp
  · intro n _
    rw [map_smul, pow_succ (g - 1), GradedCompletion.component_mul, map_sum,
      Finset.sum_eq_zero, smul_zero]
    rintro ⟨i, j⟩ _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hpow, zero_mul, map_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h0, mul_zero, map_zero]
    exact treeMap_mul_eq_zero hi hj (GradedCompletion.component_mem _ _)
      (GradedCompletion.component_mem _ _)

end FurtherTheory

end
