/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SlabBand
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.TopManifold.MonotoneSublevel
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# Regions to which 2-handles are attached

The complement of an embedded open disc in a surface, times the unit interval, and the slab of `ℝ³`
with a solid cylinder removed are closed regions of three-manifolds and topological manifolds of
dimension three.

## Main results

* `FurtherTheory.TwoHandle.isTopologicalManifold_compl_disc`: a manifold with an embedded open ball
  removed is a manifold.
* `FurtherTheory.TwoHandle.isTopologicalManifold_compl_disc_prod`: the region `(F \ disc) × [0, 1]`.
* `FurtherTheory.TwoHandle.isTopologicalManifold_pierced`: the pierced slab.
-/

open Set Topology
open scoped Manifold

namespace FurtherTheory.TwoHandle

open TopManifold

variable {n : ℕ} [NeZero n]

/-- The complement of the open unit ball in `ℝⁿ` is a manifold of dimension `n`. -/
theorem isTopologicalManifold_compl_ball :
    IsTopologicalManifold n ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ : Set _) := by
  refine isTopologicalManifold_iff.2 ⟨inferInstance, inferInstance, fun p => ?_⟩
  have hp : 1 ≤ ‖(p : EuclideanSpace ℝ (Fin n))‖ := by
    have h := p.2
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at h
    exact h
  rcases hp.eq_or_lt with h1 | h1
  · have hp0 : (p : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h => by
      rw [h, norm_zero] at h1
      exact one_ne_zero h1
    refine Or.inr (exists_halfSpaceChart_of_increasing (by simp) hp0
      (h := fun q => ‖q‖ ^ 2 - 1) (by fun_prop)
      (U := {q | 0 < inner ℝ q (p : EuclideanSpace ℝ (Fin n))})
      (isOpen_lt continuous_const (by fun_prop)) ?_ ?_ ?_ ?_)
    · exact real_inner_self_pos.2 hp0
    · intro q hq t ht _
      have h2 : 0 < ‖(p : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by positivity
      have h3 : 0 < inner ℝ q (p : EuclideanSpace ℝ (Fin n)) := hq
      have h4 : ‖q + t • (p : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          ‖q‖ ^ 2 + 2 * (t * inner ℝ q (p : EuclideanSpace ℝ (Fin n))) +
            t ^ 2 * ‖(p : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [h4]
      have h5 := mul_pos ht h3
      have h6 : 0 < t ^ 2 * ‖(p : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by positivity
      linarith
    · intro q _
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt, sub_nonneg, one_le_sq_iff₀ (norm_nonneg q)]
    · rw [← h1]
      norm_num
  · refine Or.inl (exists_chart_of_mem_nhds (by simp) ?_)
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with q hq
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact le_of_lt hq

variable {X : Type*} [TopologicalSpace X] {D : EuclideanSpace ℝ (Fin n) → X}

omit [NeZero n] in
/-- An embedded open ball is open. -/
theorem isOpen_image_ball (hX : IsTopologicalManifold n X) (hD : Continuous D)
    (hi : Function.Injective D) (r : ℝ) : IsOpen (D '' Metric.ball 0 r) :=
  (isOpen_image_and_exists_chart_of_injOn hX Metric.isOpen_ball hD.continuousOn hi.injOn).1

/-- **Removing an open ball.**  A manifold with the image of the open unit ball under an embedding
of `ℝⁿ` removed is a manifold of the same dimension. -/
theorem isTopologicalManifold_compl_disc (hX : IsTopologicalManifold n X) (hD : Continuous D)
    (hi : Function.Injective D) :
    IsTopologicalManifold n ((D '' Metric.ball 0 1)ᶜ : Set X) := by
  have := hX.secondCountableTopology
  have := hX.t2Space
  have hDo : IsOpenEmbedding D := .of_continuous_injective_isOpenMap hD hi fun U hU =>
    (isOpen_image_and_exists_chart_of_injOn hX hU hD.continuousOn hi.injOn).1
  refine isTopologicalManifold_of_forall_exists_chart fun x => ?_
  by_cases hx : (x : X) ∈ range D
  · -- near the disc the complement is that of the open ball in `ℝⁿ`
    let f : ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ : Set _) →
        ((D '' Metric.ball 0 1)ᶜ : Set X) := fun v => ⟨D v, fun ⟨u, hu, huv⟩ => v.2 (hi huv ▸ hu)⟩
    have hf : IsOpenEmbedding f := by
      refine ⟨(hDo.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict ((D '' Metric.ball 0 1)ᶜ)
        fun v => (f v).2, ?_⟩
      have h1 : range f = Subtype.val ⁻¹' range D := by
        ext y
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨v, rfl⟩
        · rintro ⟨v, hv⟩
          exact ⟨⟨v, fun hv' => y.2 ⟨v, hv', hv⟩⟩, Subtype.ext hv⟩
      rw [h1]
      exact hDo.isOpen_range.preimage continuous_subtype_val
    obtain ⟨v, hv⟩ := hx
    have h2 : f ⟨v, fun hv' => x.2 ⟨v, hv', hv⟩⟩ = x := Subtype.ext hv
    exact h2 ▸ isTopologicalManifold_compl_ball.exists_halfSpace_chart_apply hf _
  · -- away from the disc the complement is open
    have hU : IsOpen ((D '' Metric.closedBall 0 1)ᶜ : Set X) :=
      ((isCompact_closedBall _ _).image hD).isClosed.isOpen_compl
    have hsub : ((D '' Metric.closedBall 0 1)ᶜ : Set X) ⊆ (D '' Metric.ball 0 1)ᶜ :=
      compl_subset_compl.2 (image_mono Metric.ball_subset_closedBall)
    have hf : IsOpenEmbedding (inclusion hsub) := ⟨IsEmbedding.inclusion hsub, by
      rw [range_inclusion]
      exact hU.preimage continuous_subtype_val⟩
    have h2 : inclusion hsub ⟨x, fun ⟨v, _, hv⟩ => hx ⟨v, hv⟩⟩ = x := rfl
    exact h2 ▸ (hX.of_isOpen hU).exists_halfSpace_chart_apply hf _

/-- **The thickened surface with a hole.**  Let `F` be a surface and `D` an embedding of the plane
in `F`.  The complement of the open disc times the unit interval is a manifold of dimension
three. -/
theorem isTopologicalManifold_compl_disc_prod {F : Type*} [TopologicalSpace F]
    (hF : IsTopologicalManifold 2 F) {D : EuclideanSpace ℝ (Fin 2) → F} (hD : Continuous D)
    (hi : Function.Injective D) :
    IsTopologicalManifold 3 ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) : Set _) :=
  ((isTopologicalManifold_compl_disc hF hD hi).prod_one
    isTopologicalManifold_unitInterval).of_homeomorph
      (((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ unitInterval).symm).trans
        (Homeomorph.Set.prod _ _).symm)

/-- The complement of the open disc times the unit interval is a closed region. -/
theorem isClosed_compl_disc_prod {F : Type*} [TopologicalSpace F]
    (hF : IsTopologicalManifold 2 F) {D : EuclideanSpace ℝ (Fin 2) → F} (hD : Continuous D)
    (hi : Function.Injective D) :
    IsClosed ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval)) :=
  (isOpen_image_ball hF hD hi 1).isClosed_compl.prod isClosed_univ

/-- The pierced slab is closed. -/
theorem isClosed_pierced : IsClosed Skein.SlabBand.pierced :=
  (isClosed_le (Skein.SlabBand.continuous_apply 0).abs continuous_const).inter
    (isClosed_le continuous_const (((Skein.SlabBand.continuous_apply 0).mul
      (Skein.SlabBand.continuous_apply 0)).add ((Skein.SlabBand.continuous_apply 1).mul
        (Skein.SlabBand.continuous_apply 1))))

/-- **The pierced slab** is a manifold of dimension three: the walls of the slab and the wall of the
hole are disjoint surfaces. -/
theorem isTopologicalManifold_pierced : IsTopologicalManifold 3 Skein.SlabBand.pierced := by
  have hc : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    Skein.SlabBand.continuous_apply
  refine isTopologicalManifold_iff.2 ⟨inferInstance, inferInstance, ?_⟩
  rintro ⟨p, hp0, hp1⟩
  rcases hp0.lt_or_eq with h0 | h0
  · rcases hp1.lt_or_eq with h1 | h1
    · -- an inner point
      refine Or.inl (exists_chart_of_mem_nhds (by simp) ?_)
      filter_upwards [(isOpen_lt (hc 0).abs continuous_const).mem_nhds h0,
        (isOpen_lt continuous_const (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1)))).mem_nhds h1]
        with q hq hq'
      exact ⟨le_of_lt hq, le_of_lt hq'⟩
    · -- a point of the wall of the hole
      have hp0' : |p 0| < 4 := h0
      have hp1' : p 0 * p 0 + p 1 * p 1 = 1 / 4 := h1.symm
      refine Or.inr (exists_halfSpaceChart_of_increasing (by simp) (v := !₂[p 0, p 1, 0])
        (h := fun q => q 0 * q 0 + q 1 * q 1 - 1 / 4) ?_ (by fun_prop)
        (U := {q | 0 < q 0 * p 0 + q 1 * p 1 ∧ |q 0| < 4}) ?_ ?_ ?_ ?_ ?_)
      · intro hv
        have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hv
        have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hv
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at e0 e1
        rw [e0, e1] at hp1'
        norm_num at hp1'
      · exact (isOpen_lt continuous_const (((hc 0).mul continuous_const).add
          ((hc 1).mul continuous_const))).inter (isOpen_lt (hc 0).abs continuous_const)
      · exact ⟨by rw [hp1']; norm_num, hp0'⟩
      · rintro q ⟨hq, -⟩ t ht -
        have e0 : (q + t • !₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) 0 = q 0 + t * p 0 := by simp
        have e1 : (q + t • !₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 = q 1 + t * p 1 := by simp
        simp only [e0, e1]
        have h5 := mul_pos ht hq
        have h6 : 0 < t ^ 2 * (p 0 * p 0 + p 1 * p 1) := by
          rw [hp1']
          positivity
        nlinarith
      · rintro q ⟨-, hq⟩
        exact ⟨fun h => sub_nonneg.2 h.2, fun h => ⟨hq.le, sub_nonneg.1 h⟩⟩
      · exact sub_eq_zero.2 hp1'
  · -- a point of a wall of the slab
    have hp0' : p 0 * p 0 = 16 := by
      rw [← abs_mul_abs_self, h0]
      norm_num
    have hsq : ∀ x : ℝ, |x| ≤ 4 ↔ 0 ≤ 16 - x * x := fun x => by
      rw [abs_le]
      constructor
      · rintro ⟨h1, h2⟩
        nlinarith
      · intro h
        constructor <;> nlinarith
    refine Or.inr (exists_halfSpaceChart_of_increasing (by simp) (v := !₂[-p 0, 0, 0])
      (h := fun q => 16 - q 0 * q 0) ?_ (by fun_prop) (U := {q | 4 < q 0 * p 0}) ?_ ?_ ?_ ?_ ?_)
    · intro hv
      have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hv
      simp only [Matrix.cons_val_zero, PiLp.zero_apply, neg_eq_zero] at e0
      rw [e0] at hp0'
      norm_num at hp0'
    · exact isOpen_lt continuous_const ((hc 0).mul continuous_const)
    · show 4 < p 0 * p 0
      rw [hp0']
      norm_num
    · intro q hq t ht hq'
      have e0 : (q + t • !₂[-p 0, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 = q 0 - t * p 0 := by
        simp
        ring
      have h1 : 4 < q 0 * p 0 := hq
      have h2 : 4 < (q 0 - t * p 0) * p 0 := by
        rw [← e0]
        exact hq'
      simp only [e0]
      have h3 := mul_pos ht (add_pos (by linarith : 0 < q 0 * p 0)
        (by linarith : 0 < (q 0 - t * p 0) * p 0))
      nlinarith
    · intro q hq
      have h1 : 4 < q 0 * p 0 := hq
      have h2 : 1 / 4 ≤ q 0 * q 0 + q 1 * q 1 := by
        have h3 : 16 < (q 0 * p 0) ^ 2 := by nlinarith
        have h4 : (q 0 * p 0) ^ 2 = q 0 * q 0 * (p 0 * p 0) := by ring
        rw [h4, hp0'] at h3
        nlinarith [mul_self_nonneg (q 1)]
      exact ⟨fun h => (hsq _).1 h.1, fun h => ⟨(hsq _).2 h, h2⟩⟩
    · exact sub_eq_zero.2 hp0'.symm

end FurtherTheory.TwoHandle
