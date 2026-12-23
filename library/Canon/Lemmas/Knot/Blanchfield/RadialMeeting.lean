/-
Radial edges and triangles with vertices in general position meet transversally.
-/
import Canon.Geometry.Manifold.SmoothSingularChains
import Canon.Lemmas.Knot.Blanchfield.Straighten
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Radial simplices in general position

Finitely many points of a space of dimension at least four can be moved slightly so that none
lies in the span of three of the others and of finitely many fixed points.  A radial edge whose
ends are so placed meets a radial triangle at most once, inside both and transversally.

## Main results

* `RadialStraightening.exists_forall_notMem_span`: the small move.
* `RadialStraightening.eq_of_radial_eq`, `RadialStraightening.pos_of_radial_eq`,
  `RadialStraightening.linearIndependent_frame`: a meeting is unique, interior and transversal.
* `RadialStraightening.isSmoothOnSimplex_radial`: radial simplices are smooth.
-/

open Topology Set Submodule
open scoped Manifold ContDiff

noncomputable section

namespace RadialStraightening

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Finitely many closed subspaces other than the whole space leave points in every nonempty open
set. -/
theorem exists_mem_forall_notMem {ι : Type*} (s : Finset ι) (W : ι → Submodule ℝ V)
    (hW : ∀ i ∈ s, IsClosed (W i : Set V) ∧ W i ≠ ⊤) {U : Set V} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, ∀ i ∈ s, x ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
  | insert i s hi ih =>
    obtain ⟨hcl, htop⟩ := hW i (Finset.mem_insert_self i s)
    have hint : interior (W i : Set V) = ∅ := by
      by_contra h
      exact htop (Submodule.eq_top_of_nonempty_interior' _ (nonempty_iff_ne_empty.2 h))
    obtain ⟨x, hxU, hx⟩ := ih fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have hopen : IsOpen (U ∩ ⋂ j ∈ s, ((W j : Set V))ᶜ) :=
      hU.inter (isOpen_biInter_finset fun j hj =>
        (hW j (Finset.mem_insert_of_mem hj)).1.isOpen_compl)
    obtain ⟨y, ⟨hyU, hy⟩, hyi⟩ := not_subset.1 fun hsub =>
      Set.notMem_empty x (hint ▸ interior_maximal hsub hopen ⟨hxU, mem_iInter₂.2 hx⟩)
    refine ⟨y, hyU, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hyi
    · exact mem_iInter₂.1 hy j hj

/-- **A small move into general position.**  In dimension at least four finitely many points can
be moved within given neighbourhoods so that none lies in the span of three of the others and of
finitely many fixed points. -/
theorem exists_forall_notMem_span [FiniteDimensional ℝ V] (hV : 3 < Module.finrank ℝ V)
    (B : Finset V) (A : Finset V) (N : V → Set V) (hN : ∀ a ∈ A, IsOpen (N a) ∧ (N a).Nonempty) :
    ∃ g : V → V, ∀ a ∈ A, g a ∈ N a ∧ ∀ S : Finset V, S.card ≤ 3 →
      (S : Set V) ⊆ (B : Set V) ∪ g '' ((A : Set V) \ {a}) → g a ∉ span ℝ (S : Set V) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨id, by simp⟩
  | insert a A ha ih =>
    obtain ⟨g, hg⟩ := ih fun x hx => hN x (Finset.mem_insert_of_mem hx)
    obtain ⟨hNa, hNe⟩ := hN a (Finset.mem_insert_self a A)
    have hW : ∀ S ∈ (B ∪ A.image g).powerset.filter (·.card ≤ 3),
        IsClosed (span ℝ (S : Set V) : Set V) ∧ span ℝ (S : Set V) ≠ ⊤ := fun S hS =>
      ⟨Submodule.closed_of_finiteDimensional _, fun h => by
        have h1 := finrank_span_finset_le_card (R := ℝ) S
        rw [Set.finrank, h, finrank_top] at h1
        exact absurd (h1.trans (Finset.mem_filter.1 hS).2) (not_le.2 hV)⟩
    obtain ⟨v, hvN, hv⟩ := exists_mem_forall_notMem _ _ hW hNa hNe
    have hv' : ∀ S : Finset V, S.card ≤ 3 → (S : Set V) ⊆ (B : Set V) ∪ g '' (A : Set V) →
        v ∉ span ℝ (S : Set V) := fun S hS hsub =>
      hv S (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (by
        rw [← Finset.coe_subset, Finset.coe_union, Finset.coe_image]
        exact hsub), hS⟩)
    have hup : ∀ x ∈ A, Function.update g a v x = g x := fun x hx =>
      Function.update_of_ne (by rintro rfl; exact ha hx) _ _
    refine ⟨Function.update g a v, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Function.update_self]
      refine ⟨hvN, fun S hS hsub => hv' S hS (hsub.trans (union_subset_union_right _ ?_))⟩
      rintro _ ⟨y, ⟨hy, hya⟩, rfl⟩
      have hyA : y ∈ A := (Finset.mem_insert.1 hy).resolve_left hya
      exact ⟨y, hyA, (hup y hyA).symm⟩
    · rw [hup x hx]
      refine ⟨(hg x hx).1, fun S hS hsub hmem => ?_⟩
      have hS' : ((S.erase v : Finset V) : Set V) ⊆ (B : Set V) ∪ g '' ((A : Set V) \ {x}) := by
        intro z hz
        obtain ⟨hzv, hzS⟩ := Finset.mem_erase.1 hz
        rcases hsub hzS with hz' | ⟨y, ⟨hy, hyx⟩, rfl⟩
        · exact Or.inl hz'
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact absurd (Function.update_self _ _ _) hzv
        · exact Or.inr ⟨y, ⟨hy, hyx⟩, (hup y hy).symm⟩
      by_cases hvS : v ∈ S
      · have hcard := Finset.card_erase_add_one hvS
        have hx' := (hg x hx).2 _ (by omega) hS'
        rw [← Finset.insert_erase hvS, Finset.coe_insert] at hmem
        have hv'' := mem_span_insert_exchange hmem hx'
        rw [← Finset.coe_insert] at hv''
        refine hv' _ ((Finset.card_insert_le _ _).trans (by omega)) ?_ hv''
        rw [Finset.coe_insert]
        exact insert_subset (Or.inr ⟨x, hx, rfl⟩)
          (hS'.trans (union_subset_union_right _ (image_mono sdiff_subset)))
      · exact (hg x hx).2 S hS (by rwa [Finset.erase_eq_of_notMem hvS] at hS') hmem

/-- The ends of an edge in general position with respect to a triangle: outside its span, and
one of them outside the span of the other and two vertices, unless they are equal. -/
structure IsGeneric (v : Fin 2 → V) (w : Fin 3 → V) : Prop where
  /-- Neither end is in the span of the triangle. -/
  notMem : ∀ i, v i ∉ span ℝ (range w)
  /-- Two different ends and two vertices are independent at the second end. -/
  notMem_pair : v 0 = v 1 ∨ ∀ a c, v 1 ∉ span ℝ {v 0, w a, w c}

variable {v : Fin 2 → V} {w : Fin 3 → V}

/-- A nonzero common vector has no vanishing coefficient. -/
theorem IsGeneric.coeff_ne_zero (h : IsGeneric v w) {c : Fin 2 → ℝ} {d : Fin 3 → ℝ}
    (hcd : ∑ i, c i • v i = ∑ a, d a • w a) (hne : ∑ i, c i • v i ≠ 0) :
    (∀ i, c i ≠ 0) ∧ ∀ a, d a ≠ 0 := by
  have hW : ∑ a, d a • w a ∈ span ℝ (range w) :=
    sum_mem fun a _ => smul_mem _ _ (subset_span (mem_range_self a))
  rw [← hcd, Fin.sum_univ_two] at hW
  have hc : ∀ i, c i ≠ 0 := by
    intro i hi
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi, zero_smul, zero_add] at hW
      by_cases h1 : c 1 = 0
      · exact hne (by rw [Fin.sum_univ_two, hi, h1]; simp)
      · exact h.notMem 1 ((smul_mem_iff _ h1).1 hW)
    · simp only [Fin.mk_one] at hi
      rw [hi, zero_smul, add_zero] at hW
      by_cases h0 : c 0 = 0
      · exact hne (by rw [Fin.sum_univ_two, hi, h0]; simp)
      · exact h.notMem 0 ((smul_mem_iff _ h0).1 hW)
  refine ⟨hc, fun a ha => ?_⟩
  rcases h.notMem_pair with heq | hpair
  · rw [← heq, ← add_smul] at hW
    by_cases h01 : c 0 + c 1 = 0
    · exact hne (by rw [Fin.sum_univ_two, ← heq, ← add_smul, h01, zero_smul])
    · exact h.notMem 0 ((smul_mem_iff _ h01).1 hW)
  obtain ⟨a', a'', hspan⟩ : ∃ a' a'', ∀ k, k ≠ a → k = a' ∨ k = a'' :=
    ⟨a + 1, a + 2, fun k hk => by fin_cases a <;> fin_cases k <;> simp_all⟩
  refine hpair a' a'' ((smul_mem_iff _ (hc 1)).1 ?_)
  have h1 : c 1 • v 1 = (∑ k, d k • w k) - c 0 • v 0 := by
    rw [← hcd, Fin.sum_univ_two, add_sub_cancel_left]
  rw [h1]
  refine sub_mem (sum_mem fun k _ => ?_) (smul_mem _ _ (subset_span (by simp)))
  rcases eq_or_ne k a with rfl | hk
  · rw [ha, zero_smul]
    exact zero_mem _
  · rcases hspan k hk with rfl | rfl <;> exact smul_mem _ _ (subset_span (by simp))

/-- With a nonzero common vector every relation is a multiple of it. -/
theorem IsGeneric.proportional (h : IsGeneric v w) {c c' : Fin 2 → ℝ} {d d' : Fin 3 → ℝ}
    (hcd : ∑ i, c i • v i = ∑ a, d a • w a) (hne : ∑ i, c i • v i ≠ 0)
    (hcd' : ∑ i, c' i • v i = ∑ a, d' a • w a) :
    (∀ i, c 1 * c' i = c' 1 * c i) ∧ ∀ a, c 1 * d' a = c' 1 * d a := by
  obtain ⟨hc, hd⟩ := h.coeff_ne_zero hcd hne
  have he : ∑ i, (c 1 * c' i - c' 1 * c i) • v i = ∑ a, (c 1 * d' a - c' 1 * d a) • w a := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hcd, hcd']
  have h0 : ∑ i, (c 1 * c' i - c' 1 * c i) • v i = 0 := by
    by_contra h0
    exact (h.coeff_ne_zero he h0).1 1 (by ring)
  have hc' : c 1 * c' 0 - c' 1 * c 0 = 0 := by
    by_contra h00
    rw [Fin.sum_univ_two, show c 1 * c' 1 - c' 1 * c 1 = 0 by ring, zero_smul, add_zero] at h0
    exact h.notMem 0 ((smul_eq_zero.1 h0).resolve_left h00 ▸ zero_mem _)
  refine ⟨Fin.forall_fin_two.2 ⟨sub_eq_zero.1 hc', by ring⟩, fun a => sub_eq_zero.1 ?_⟩
  by_contra ha
  set e := fun k => c 1 * d' k - c' 1 * d k with he'
  have hz : ∑ k, e k • w k = 0 := he.symm.trans h0
  refine (h.coeff_ne_zero (d := fun k => d k - d a / e a * e k) ?_ hne).2 a
    (show d a - d a / e a * e a = 0 by rw [div_mul_cancel₀ _ ha, sub_self])
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hz, smul_zero,
    sub_zero, hcd]

/-- Meeting points downstairs have a common vector, up to a positive factor. -/
theorem exists_pos_smul_eq {u u' : V} (hu : u ≠ 0) (h : radial u = radial u') :
    ∃ κ : ℝ, 0 < κ ∧ u = κ • u' := by
  have hu' : u' ≠ 0 := by
    rintro rfl
    simp [radial, hu] at h
  refine ⟨‖u‖ / ‖u'‖, div_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hu'), ?_⟩
  rw [div_eq_mul_inv, mul_smul]
  change u = ‖u‖ • radial u'
  rw [← h, radial, smul_inv_smul₀ (norm_ne_zero_iff.2 hu)]

/-- A meeting is interior to both simplices. -/
theorem IsGeneric.pos_of_radial_eq (h : IsGeneric v w) {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ a, 0 ≤ y a) (hne : ∑ i, x i • v i ≠ 0)
    (hxy : radial (∑ i, x i • v i) = radial (∑ a, y a • w a)) :
    (∀ i, 0 < x i) ∧ ∀ a, 0 < y a := by
  obtain ⟨κ, hκ, he⟩ := exists_pos_smul_eq hne hxy
  rw [Finset.smul_sum] at he
  simp only [← mul_smul] at he
  obtain ⟨h1, h2⟩ := h.coeff_ne_zero he hne
  exact ⟨fun i => lt_of_le_of_ne (hx i) (h1 i).symm,
    fun a => lt_of_le_of_ne (hy a) (right_ne_zero_of_mul (h2 a)).symm⟩

/-- There is at most one meeting. -/
theorem IsGeneric.eq_of_radial_eq (h : IsGeneric v w) {x x' : Fin 2 → ℝ} {y y' : Fin 3 → ℝ}
    (hx : ∑ i, x i = 1) (hy : ∑ a, y a = 1) (hx' : ∑ i, x' i = 1) (hy' : ∑ a, y' a = 1)
    (hne : ∑ i, x i • v i ≠ 0) (hne' : ∑ i, x' i • v i ≠ 0)
    (hxy : radial (∑ i, x i • v i) = radial (∑ a, y a • w a))
    (hxy' : radial (∑ i, x' i • v i) = radial (∑ a, y' a • w a)) : x = x' ∧ y = y' := by
  obtain ⟨κ, hκ, he⟩ := exists_pos_smul_eq hne hxy
  obtain ⟨κ', hκ', he'⟩ := exists_pos_smul_eq hne' hxy'
  rw [Finset.smul_sum] at he he'
  simp only [← mul_smul] at he he'
  obtain ⟨h1, h2⟩ := h.proportional he hne he'
  have hx1 : x 1 = x' 1 := by
    have hs : x 1 * ∑ i, x' i = x' 1 * ∑ i, x i := by
      simp only [Finset.mul_sum, h1]
    rwa [hx, hx', mul_one, mul_one] at hs
  have hne1 := (h.coeff_ne_zero he hne).1 1
  have hxx : x = x' := funext fun i => (mul_left_cancel₀ hne1 (by rw [h1 i, hx1])).symm
  refine ⟨hxx, funext fun a => ?_⟩
  have h2' : ∀ a, κ' * y' a = κ * y a := fun a => mul_left_cancel₀ hne1 (by rw [h2 a, hx1])
  have hκκ : κ' = κ := by
    have hs : κ' * ∑ a, y' a = κ * ∑ a, y a := by simp only [Finset.mul_sum, h2']
    rwa [hy, hy', mul_one, mul_one] at hs
  exact (mul_left_cancel₀ hκ.ne' (hκκ ▸ h2' a)).symm

/-- The position and the three velocities at a meeting are independent. -/
theorem IsGeneric.linearIndependent_frame (h : IsGeneric v w) {x : Fin 2 → ℝ} {y : Fin 3 → ℝ}
    (hy : ∑ a, y a = 1) (hne : ∑ i, x i • v i ≠ 0)
    (hxy : radial (∑ i, x i • v i) = radial (∑ a, y a • w a)) {r : Fin 4 → ℝ}
    (hr : r 0 • ∑ i, x i • v i + r 1 • (v 1 - v 0) + r 2 • (w 1 - w 0) + r 3 • (w 2 - w 0) = 0)
    (hx : ∑ i, x i = 1) : r = 0 := by
  obtain ⟨κ, hκ, he⟩ := exists_pos_smul_eq hne hxy
  rw [Finset.smul_sum] at he
  simp only [← mul_smul] at he
  have he' : ∑ i, ![r 0 * x 0 - r 1, r 0 * x 1 + r 1] i • v i =
      ∑ a, ![r 2 + r 3, -r 2, -r 3] a • w a := by
    rw [← sub_eq_zero, ← hr]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    module
  obtain ⟨h1, h2⟩ := h.proportional he hne he'
  have hne1 := (h.coeff_ne_zero he hne).1 1
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rw [Fin.sum_univ_two] at hx
  rw [Fin.sum_univ_three] at hy
  obtain ⟨ha, hb, hc⟩ := h2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hb hc
  change x 1 * -r 2 = _ at hb
  change x 1 * -r 3 = _ at hc
  have hsum : (r 0 * x 1 + r 1) * κ = 0 := by
    linear_combination -(r 0 * x 1 + r 1) * κ * hy - ha - hb - hc
  have hz : r 0 * x 1 + r 1 = 0 := (mul_eq_zero.1 hsum).resolve_right hκ.ne'
  rw [hz] at hb hc h1
  have hr2 : r 2 = 0 := by simpa [hne1] using hb
  have hr3 : r 3 = 0 := by simpa [hne1] using hc
  have hz0 : r 0 * x 0 - r 1 = 0 := by simpa [hne1] using h1.1
  have hr0 : r 0 = 0 := by linear_combination hz + hz0 - r 0 * hx
  have hr1 : r 1 = 0 := by simpa [hr0] using hz
  funext i
  fin_cases i <;> simp [hr0, hr1, hr2, hr3]

/-- The radial projection is smooth away from the origin. -/
theorem contDiffAt_radial {u : V} (hu : u ≠ 0) : ContDiffAt ℝ ∞ radial u :=
  ((contDiffAt_norm ℝ hu).inv (norm_ne_zero_iff.2 hu)).smul contDiffAt_id

/-- The derivative of the radial projection: scaling, and a multiple of the point. -/
theorem exists_hasFDerivAt_radial {u : V} (hu : u ≠ 0) :
    ∃ L : V →L[ℝ] ℝ, HasFDerivAt radial
      (‖u‖⁻¹ • ContinuousLinearMap.id ℝ V + L.smulRight u) u :=
  ⟨_, (((contDiffAt_norm ℝ hu).inv (norm_ne_zero_iff.2 hu)).differentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).hasFDerivAt.smul (hasFDerivAt_id u)⟩

/-- A radial simplex missing the origin is smooth. -/
theorem isSmoothOnSimplex_radial {n : ℕ} (u : Fin (n + 1) → V)
    (σ : stdSimplex ℝ (Fin (n + 1)) → V) (hne : ∀ x : stdSimplex ℝ (Fin (n + 1)),
      ∑ i, x i • u i ≠ 0) (hσ : ∀ x, σ x = radial (∑ i, x i • u i)) :
    Manifold.IsSmoothOnSimplex 𝓘(ℝ, V) V n σ := by
  let l : (Fin (n + 1) → ℝ) →L[ℝ] V := ∑ i, (ContinuousLinearMap.proj i).smulRight (u i)
  have hl : ∀ x, l x = ∑ i, x i • u i := fun x => by simp [l]
  refine ⟨{x | l x ≠ 0}, fun x => radial (l x), isOpen_ne.preimage l.continuous, fun x hx => ?_,
    ?_, fun x => by simp only [hσ, hl]⟩
  · rw [mem_ofPred_eq, hl]
    exact hne ⟨x, hx⟩
  · rw [contMDiffOn_iff_contDiffOn]
    exact fun x hx => ((contDiffAt_radial hx).comp x l.contDiff.contDiffAt).contDiffWithinAt

end RadialStraightening
