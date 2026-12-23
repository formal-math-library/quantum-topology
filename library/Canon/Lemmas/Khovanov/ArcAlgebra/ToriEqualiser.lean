/-
The cohomology of the union of Khovanov's tori is the equaliser.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.DiagonalForest
import Canon.Lemmas.Khovanov.ArcAlgebra.MatchingHeight
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

/-!
# The cohomology of a union of tori of matchings

For a non-crossing perfect matching `g` the torus `S_g` is the set of configurations that are
constant on the arcs of `g`.  The tori are added in the order of the total height: the new torus
meets the earlier ones in the forest of diagonals of its directly nested pairs of arcs.  So the
cohomology of the union injects into the product of the cohomology of the tori, with image the
families that agree on all pairwise intersections.

## Main definitions

* `DiagonalCollapse.torus X g`: the torus of a matching.
* `DiagonalCollapse.toriUnion X s`: the union of the tori of a set of matchings.

## Main results

* `DiagonalCollapse.eq_zero_of_restrict_torus`: injectivity.
* `DiagonalCollapse.exists_restrict_torus_eq`: compatible families extend.
-/

universe w

open AlgebraicTopology NoncrossingMatching

noncomputable section

namespace DiagonalCollapse

variable {α K : Type} [LinearOrder α] [Fintype α] [Fintype K] {X : Set (α × K → ℝ)} {R : Type w}
  [CommRing R]

/-- The configurations constant on the arcs of a matching. -/
def torus (X : Set (α × K → ℝ)) (g : α → α) : Set (α × K → ℝ) :=
  constantOn X (circleSetoid g g)

/-- The union of the tori of a set of matchings. -/
def toriUnion (X : Set (α × K → ℝ)) (s : Set (α → α)) : Set (α × K → ℝ) :=
  {x | ∃ g ∈ s, x ∈ torus X g}

omit [LinearOrder α] [Fintype α] [Fintype K] in
/-- Membership of a torus. -/
theorem mem_torus {g : α → α} {x : α × K → ℝ} :
    x ∈ torus X g ↔ x ∈ X ∧ ∀ i k, x (g i, k) = x (i, k) := by
  refine and_congr_right fun _ =>
    ⟨fun h i k => (h i (g i) (circleSetoid_left g g i) k).symm, fun h p q hpq k => ?_⟩
  exact apply_eq_of_circleSetoid (f := fun i => x (i, k)) (fun i => h i k) (fun i => h i k) hpq

omit [LinearOrder α] [Fintype α] [Fintype K] in
/-- A torus lies in a union containing it. -/
theorem torus_subset_toriUnion {g : α → α} {s : Set (α → α)} (h : g ∈ s) :
    torus X g ⊆ toriUnion X s :=
  fun _ hx => ⟨g, h, hx⟩

/-- The directly nested pairs of arcs, inner left ends in decreasing order. -/
def parentEdges (g : α → α) : List (α × α) :=
  open scoped Classical in
  ((Finset.univ : Finset α).sort (· ≤ ·)).reverse.filterMap fun u =>
    if h : ∃ x, IsParentArc g x u then some (h.choose, u) else none

omit [Fintype K] in
/-- The entries of the list of directly nested pairs. -/
theorem mem_parentEdges {g : α → α} (hg : IsNoncrossing g) {e : α × α} :
    e ∈ parentEdges g ↔ IsParentArc g e.1 e.2 := by
  classical
  simp only [parentEdges, List.mem_filterMap, List.mem_reverse, Finset.mem_sort, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨u, hu⟩
    by_cases h : ∃ x, IsParentArc g x u
    · rw [dif_pos h, Option.some.injEq] at hu
      exact hu ▸ h.choose_spec
    · simp [dif_neg h] at hu
  · intro h
    exact ⟨e.2, by
      rw [dif_pos ⟨e.1, h⟩]
      exact congrArg some (Prod.ext
        ((Exists.choose_spec (p := fun x => IsParentArc g x e.2) ⟨e.1, h⟩).eq hg h) rfl)⟩

omit [Fintype K] in
/-- The list of directly nested pairs is leafy. -/
theorem isLeafy_parentEdges (g : α → α) (hg : IsNoncrossing g) :
    IsLeafy (circleSetoid g g) (parentEdges g) := by
  classical
  refine List.pairwise_filterMap.2 ?_
  refine (List.pairwise_reverse.2 ((Finset.univ : Finset α).sortedLT_sort.pairwise)).imp ?_
  intro v w hwv e he f hf
  by_cases hv : ∃ x, IsParentArc g x v
  swap
  · simp [dif_neg hv] at he
  by_cases hw : ∃ x, IsParentArc g x w
  swap
  · simp [dif_neg hw] at hf
  simp only [dif_pos hv, Option.some.injEq] at he
  simp only [dif_pos hw, Option.some.injEq] at hf
  subst he hf
  have hlt : ∀ z, z < v → ¬circleSetoid g g v z := by
    intro z hz h
    have h' : min v (g v) = min z (g z) :=
      apply_eq_of_circleSetoid (f := fun i => min i (g i)) (fun i => by rw [hg.1, min_comm])
        (fun i => by rw [hg.1, min_comm]) h
    rw [min_eq_left hv.choose_spec.inner_lt.le] at h'
    exact absurd (h'.trans_le (min_le_left z (g z))) (not_le.2 hz)
  exact ⟨hlt _ (hw.choose_spec.left_lt.trans hwv), hlt _ hwv⟩

omit [Fintype K] in
/-- The new torus meets the lower ones in the forest of diagonals of its nested pairs. -/
theorem torus_inter_toriUnion {g : α → α} {s : Set (α → α)} (hg : IsNoncrossing g)
    (hs : ∀ b ∈ s, IsNoncrossing b) (hgs : g ∉ s)
    (hle : ∀ b ∈ s, totalHeight b ≤ totalHeight g)
    (hclosed : ∀ x u, IsParentArc g x u → unnest g x u ∈ s) :
    torus X g ∩ toriUnion X s = pairUnion X (circleSetoid g g) (parentEdges g) := by
  ext x
  constructor
  · rintro ⟨hx, b, hb, hxb⟩
    obtain ⟨p, u, hpu, he⟩ := exists_isParentArc_of_totalHeight_le (f := fun i k => x (i, k)) hg
      (hs b hb) (fun h => hgs (h ▸ hb)) (hle b hb)
      (fun i => funext fun k => (mem_torus.1 hx).2 i k)
      (fun i => funext fun k => (mem_torus.1 hxb).2 i k)
    exact ⟨hx, (p, u), (mem_parentEdges hg).2 hpu, fun k => congrFun he k⟩
  · rintro ⟨hx, e, he, hxe⟩
    have hp := (mem_parentEdges hg).1 he
    refine ⟨hx, _, hclosed _ _ hp, mem_torus.2 ⟨hx.1, fun i k => ?_⟩⟩
    exact (hp.constant_unnest_iff (f := fun i => x (i, k)) fun i => (mem_torus.1 hx).2 i k).2
      (hxe k) i

/-- The restriction of a class to a smaller set. -/
abbrev restrictClass {U V : Set (α × K → ℝ)} (h : U ⊆ V) {k : ℕ}
    (γ : singularCohomologyB R V R k) : singularCohomologyB R U R k :=
  singularCohomologyB.map R R k (inclusionMap h) γ

omit [LinearOrder α] [Fintype α] [Fintype K] in
/-- A union over a set with one more matching. -/
theorem toriUnion_insert (g : α → α) (s : Set (α → α)) :
    toriUnion X (insert g s) = torus X g ∪ toriUnion X s := by
  ext x
  simp [toriUnion]

omit [Fintype K] in
/-- A union of tori is a union of diagonals. -/
theorem isDiagonalUnion_toriUnion (s : Finset (α → α)) : IsDiagonalUnion X (toriUnion X ↑s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : toriUnion X ↑(∅ : Finset (α → α)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun x hx => hx.elim fun g hg => by simp at hg
    rw [this]
    exact IsDiagonalUnion.empty
  | insert g s _ ih =>
    rw [Finset.coe_insert, toriUnion_insert]
    exact (isDiagonalUnion_constantOn X _).union ih

/-- A finite set of matchings closed under unnesting of directly nested arcs. -/
def IsUnnestClosed (s : Finset (α → α)) : Prop :=
  ∀ g ∈ s, IsNoncrossing g ∧ ∀ x u, IsParentArc g x u → unnest g x u ∈ s

/-- A class of a closed union of tori is determined by its restrictions, and compatible families
extend. -/
theorem restrict_toriUnion (hX : Invariant X)
    (hre : ∀ x ∈ X, ∀ φ : α → α, (fun p => x (φ p.1, p.2)) ∈ X) (k : ℕ) (s : Finset (α → α))
    (hs : IsUnnestClosed s) :
    (∀ γ : singularCohomologyB R (toriUnion X ↑s) R k,
        (∀ (g : α → α) (hg : g ∈ (↑s : Set (α → α))),
          restrictClass (torus_subset_toriUnion hg) γ = 0) → γ = 0) ∧
      ∀ u : (g : α → α) → singularCohomologyB R (torus X g) R k,
        (∀ g ∈ s, ∀ b ∈ s, restrictClass (Set.inter_subset_left : torus X g ∩ torus X b ⊆ _) (u g) =
          restrictClass Set.inter_subset_right (u b)) →
        ∃ γ : singularCohomologyB R (toriUnion X ↑s) R k,
          ∀ (g : α → α) (hg : g ∈ (↑s : Set (α → α))),
            restrictClass (torus_subset_toriUnion hg) γ = u g := by
  classical
  induction s using Finset.induction_on_max_value (totalHeight : (α → α) → ℕ) with
  | empty =>
    refine ⟨fun γ _ => eq_zero_of_eq_empty ?_ γ, fun u _ => ⟨0, fun g hg => by simp at hg⟩⟩
    exact Set.eq_empty_iff_forall_notMem.2 fun x hx => hx.elim fun g hg => by simp at hg
  | insert g s hgs hle ih =>
    have hg := hs g (Finset.mem_insert_self g s)
    have hlow : ∀ x u, IsParentArc g x u → unnest g x u ∈ s := fun x u h =>
      (Finset.mem_insert.1 (hg.2 x u h)).resolve_left fun e =>
        (h.totalHeight_unnest_lt hg.1).ne (by rw [e])
    have hs' : IsUnnestClosed s := fun b hb => by
      obtain ⟨hb₁, hb₂⟩ := hs b (Finset.mem_insert_of_mem hb)
      refine ⟨hb₁, fun x u h => (Finset.mem_insert.1 (hb₂ x u h)).resolve_left fun e => ?_⟩
      have h₁ := h.totalHeight_unnest_lt hb₁
      rw [e] at h₁
      exact absurd (hle b hb) (not_le.2 h₁)
    obtain ⟨ihdet, ihext⟩ := ih hs'
    have hinter := torus_inter_toriUnion (X := X) hg.1
      (fun b hb => (hs' b hb).1) (s := ↑s) (by simpa using hgs) hle hlow
    obtain ⟨hsurj, hdet⟩ := restrict_pairUnion (R := R) hX hre (parentEdges g) (circleSetoid g g)
      (isLeafy_parentEdges g hg.1)
    have hsurj' : ∀ j, Function.Surjective (singularCohomologyB.map R R j
        (inclusionMap (Set.inter_subset_left : torus X g ∩ toriUnion X ↑s ⊆ torus X g))) := by
      intro j
      have h : ∀ (W : Set (α × K → ℝ)), W = pairUnion X (circleSetoid g g) (parentEdges g) →
          ∀ h : W ⊆ torus X g,
            Function.Surjective (singularCohomologyB.map R R j (inclusionMap h)) := by
        rintro W rfl h
        exact hsurj j
      exact h _ hinter _
    have hinsert : toriUnion X ↑(insert g s) = torus X g ∪ toriUnion X ↑s := by
      rw [Finset.coe_insert, toriUnion_insert]
    constructor
    · intro γ hγ
      have key : ∀ (W : Set (α × K → ℝ)), W = torus X g ∪ toriUnion X ↑s →
          ∀ (h₁ : torus X g ⊆ W) (h₂ : toriUnion X ↑s ⊆ W) (δ : singularCohomologyB R W R k),
            restrictClass h₁ δ = 0 → restrictClass h₂ δ = 0 → δ = 0 := by
        rintro W rfl h₁ h₂ δ e₁ e₂
        exact (isDiagonalUnion_constantOn X _).eq_zero_of_restrict (isDiagonalUnion_toriUnion s)
          hX hsurj' δ e₁ e₂
      have hsub : toriUnion X ↑s ⊆ toriUnion X ↑(insert g s) :=
        hinsert ▸ Set.subset_union_right
      refine key _ hinsert (torus_subset_toriUnion (Finset.mem_coe.2 (Finset.mem_insert_self g s)))
        hsub γ (hγ g (Finset.mem_coe.2 (Finset.mem_insert_self g s))) (ihdet _ fun b hb => ?_)
      exact (map_inclusionMap_map _ _ _ _).trans (hγ b (Finset.mem_coe.2 (Finset.mem_insert_of_mem hb)))
    · intro u hu
      obtain ⟨γ', hγ'⟩ := ihext u fun a ha b hb =>
        hu a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      have hagree : restrictClass (Set.inter_subset_left : torus X g ∩ toriUnion X ↑s ⊆ _) (u g) =
          restrictClass Set.inter_subset_right γ' := by
        have h : ∀ (W : Set (α × K → ℝ)), W = pairUnion X (circleSetoid g g) (parentEdges g) →
            ∀ (h₁ : W ⊆ torus X g) (h₂ : W ⊆ toriUnion X ↑s),
              restrictClass h₁ (u g) = restrictClass h₂ γ' := by
          rintro W rfl h₁ h₂
          refine sub_eq_zero.1 (hdet k _ fun e he hsub => ?_)
          have hp := (mem_parentEdges hg.1).1 he
          have hb := hlow _ _ hp
          have hin : constantOn X (identify (circleSetoid g g) e) ⊆
              torus X g ∩ torus X (unnest g e.1 e.2) := fun x hx => by
            obtain ⟨hx₁, hx₂⟩ := mem_constantOn_identify.1 hx
            exact ⟨hx₁, mem_torus.2 ⟨hx₁.1, fun i l => (hp.constant_unnest_iff
              (f := fun i => x (i, l)) fun i => (mem_torus.1 hx₁).2 i l).2 (hx₂ l) i⟩⟩
          have e₁ := congrArg (restrictClass hin)
            (hu g (Finset.mem_insert_self g s) _ (Finset.mem_insert_of_mem hb))
          rw [← hγ' _ (Finset.mem_coe.2 hb)] at e₁
          simp only [restrictClass, map_inclusionMap_map] at e₁ ⊢
          rw [map_sub, map_inclusionMap_map, map_inclusionMap_map, sub_eq_zero]
          exact e₁
        exact h _ hinter _ _
      obtain ⟨γ, hγ₁, hγ₂⟩ := (isDiagonalUnion_constantOn X _).exists_glue
        (isDiagonalUnion_toriUnion s) hX (u g) γ' hagree
      refine ⟨restrictClass hinsert.subset γ, fun b hb => ?_⟩
      refine (map_inclusionMap_map _ _ _ _).trans ?_
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hb'
      · exact hγ₁
      · exact ((map_inclusionMap_map (torus_subset_toriUnion (Finset.mem_coe.2 hb'))
          Set.subset_union_right k γ).symm.trans (congrArg (restrictClass _) hγ₂)).trans
          (hγ' b (Finset.mem_coe.2 hb'))

/-- The set of all non-crossing perfect matchings is finite and closed under unnesting. -/
theorem exists_isUnnestClosed :
    ∃ s : Finset (α → α), IsUnnestClosed s ∧ ↑s = {g : α → α | IsNoncrossing g} := by
  classical
  refine ⟨Finset.univ.filter IsNoncrossing, fun g hg => ?_, by simp⟩
  have hg' := (Finset.mem_filter.1 hg).2
  exact ⟨hg', fun x u h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h.isNoncrossing_unnest hg'⟩⟩

/-- A class of the union of all tori that vanishes on every torus is zero. -/
theorem eq_zero_of_restrict_torus (hX : Invariant X)
    (hre : ∀ x ∈ X, ∀ φ : α → α, (fun p => x (φ p.1, p.2)) ∈ X) {k : ℕ}
    (γ : singularCohomologyB R (toriUnion X {g | IsNoncrossing g}) R k)
    (h : ∀ (g : α → α) (hg : g ∈ {g : α → α | IsNoncrossing g}),
      restrictClass (torus_subset_toriUnion hg) γ = 0) : γ = 0 := by
  obtain ⟨s, hs, he⟩ := exists_isUnnestClosed (α := α)
  revert γ
  rw [← he]
  exact (restrict_toriUnion hX hre k s hs).1

/-- A family of classes of the tori that agree on the pairwise intersections is the family of
restrictions of a class of the union. -/
theorem exists_restrict_torus_eq (hX : Invariant X)
    (hre : ∀ x ∈ X, ∀ φ : α → α, (fun p => x (φ p.1, p.2)) ∈ X) {k : ℕ}
    (u : (g : α → α) → singularCohomologyB R (torus X g) R k)
    (hu : ∀ g b, IsNoncrossing g → IsNoncrossing b →
      restrictClass (Set.inter_subset_left : torus X g ∩ torus X b ⊆ _) (u g) =
        restrictClass Set.inter_subset_right (u b)) :
    ∃ γ : singularCohomologyB R (toriUnion X {g | IsNoncrossing g}) R k,
      ∀ (g : α → α) (hg : g ∈ {g : α → α | IsNoncrossing g}),
        restrictClass (torus_subset_toriUnion hg) γ = u g := by
  obtain ⟨s, hs, he⟩ := exists_isUnnestClosed (α := α)
  rw [← he]
  exact (restrict_toriUnion hX hre k s hs).2 u fun g hg b hb => hu g b (hs g hg).1 (hs b hb).1

end DiagonalCollapse
