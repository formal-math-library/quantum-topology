/-
An odd function and an odd one-form over the quotient by an involution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.FixedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.OddFunction

/-!
# An odd unit pair

An involution of an oriented Riemannian three-manifold turns the manifold about lines of fixed
points, if it is not the identity near a point.  So there are a function and a one-form which change
their signs under the involution and do not vanish together.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_unit_pair`: a function without degenerate zeros and
  its gradient.
* `FurtherProofs.Orbifold.MetricFrame.exists_odd_pair`: the function and the one-form.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module
open FurtherProofs.InstantonKnot.MetricBundle (deriv_trivial isSmooth_gradient isSmooth_trivial
  trivial)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **A unit pair**: a function without degenerate zeros and its gradient, divided by their common
length.  The pair behaves under moves as the function does. -/
theorem MetricFrame.exists_unit_pair {n : ℕ} (T : MetricFrame I X n) {f : Cover I X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ y, f y = 0 → mfderiv I 𝓘(ℝ) f y ≠ 0) :
    ∃ (g : Cover I X → ℝ) (v : Cover I X → PiLp 2 fun _ : Fin n => ℝ), ContMDiff I 𝓘(ℝ) ∞ g ∧
      (trivial T.cover ℝ).forms.IsSmooth v ∧ (∀ y, g y ^ 2 + ‖v y‖ ^ 2 = 1) ∧
        ∀ (m : Move I X) (c : ℝ), (move m).source = univ → c ^ 2 = 1 →
          (∀ y, f (move m y) = c * f y) →
            ∀ y ∈ regular, g (move m y) = c * g y ∧ v (move m y) = c • v y := by
  set v := (trivial T.cover ℝ).gradient f
  have hvs : (trivial T.cover ℝ).forms.IsSmooth v := isSmooth_gradient (isSmooth_trivial.2 hf)
  set q : Cover I X → ℝ := fun y => f y ^ 2 + ‖v y‖ ^ 2 with hq
  have hqs : ContMDiff I 𝓘(ℝ) ∞ q := by
    have h := isSmooth_trivial.1
      ((trivial T.cover ℝ).forms.isParallelPairing_inner.isSmooth hvs hvs)
    simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h
    exact (hf.pow 2).add h
  have hvi (y) (i : Fin n) : v y i = mfderiv I 𝓘(ℝ) f y (T.cover.frame i y) :=
    deriv_trivial i f y
  have hq0 (y) : 0 < q y := by
    refine (add_nonneg (sq_nonneg (f y)) (sq_nonneg ‖v y‖)).lt_of_ne' fun h => ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    rw [sq_eq_zero_iff, norm_eq_zero] at h2
    refine hf0 y (pow_eq_zero_iff two_ne_zero |>.1 h1) (ContinuousLinearMap.coe_injective
      (((T.cover.isLocalFrameOn_gauge _).toBasisAt (T.cover.mem_source_index y)).ext fun i => ?_))
    rw [IsLocalFrameOn.toBasisAt_coe, InstantonKnot.MetricFrame.gauge, map_sum]
    refine Finset.sum_eq_zero fun j _ => (map_smul _ _ _).trans ?_
    exact (congrArg _ ((hvi y j).symm.trans (congrArg (fun a => a.ofLp j) h2))).trans (smul_zero _)
  have hrs : ContMDiff I 𝓘(ℝ) ∞ fun y => (√(q y))⁻¹ := fun y =>
    ((Real.contDiffAt_sqrt (hq0 y).ne').inv (Real.sqrt_pos.2 (hq0 y)).ne').contMDiffAt.comp y
      (hqs y)
  refine ⟨fun y => (√(q y))⁻¹ * f y, fun y => (√(q y))⁻¹ • v y, hrs.mul hf, hvs.smul hrs,
    fun y => ?_, fun m c hm hc hfc y hy => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_add, inv_pow,
      Real.sq_sqrt (hq0 y).le]
    exact inv_mul_cancel₀ (hq0 y).ne'
  · have hσ : ContMDiff I I ∞ (move m) := contMDiffOn_univ.1 (hm ▸ contMDiffOn_move m)
    have h1 : v (move m y) = c • v y := by
      ext i
      rw [hvi, PiLp.smul_apply, hvi, ← T.mfderiv_frame i ⟨hm ▸ mem_univ y, .inl hy⟩]
      have h := mfderiv_comp y ((hf (move m y)).mdifferentiableAt (by simp))
        ((hσ y).mdifferentiableAt (by simp))
      rw [show f ∘ move m = c • f from funext hfc, const_smul_mfderiv
        ((hf y).mdifferentiableAt (by simp))] at h
      exact (congrArg (fun L : E →L[ℝ] ℝ => L (T.cover.frame i y)) h).symm
    have h2 : q (move m y) = q y := by
      simp only [hq, hfc, h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc, one_mul]
    exact ⟨by simp only [h2, hfc, mul_left_comm], by simp only [h2, h1, smul_comm c]⟩

variable [I.Boundaryless]

/-- An involution which is not the identity near any point is a turn about a line at each fixed
point. -/
theorem MetricFrame.finrank_eqLocus_le (T : MetricFrame I X 3) {m : Move I X}
    (hm : (move m).source = univ) (hmm : ∀ y, move m (move m y) = y)
    (hr : ∀ y ∈ regular, move m y ≠ y) {y : Cover I X} (hy : move m y = y) :
    2 * finrank ℝ (LinearMap.eqLocus (mfderiv I I (move m) y : E →L[ℝ] E).toLinearMap
      LinearMap.id) < finrank ℝ E := by
  have hσ : ContMDiff I I ∞ (move m) := contMDiffOn_univ.1 (hm ▸ contMDiffOn_move m)
  obtain ⟨L, a, ha, hdet⟩ := T.exists_rotation (hm ▸ mem_univ y) hy
  set D : E →L[ℝ] E := mfderiv I I (move m) y
  have hD : D.toLinearMap.det = 1 := by
    rw [← hdet, ← LinearMap.det_conj D.toLinearMap L.toLinearEquiv]
    exact congrArg _ (LinearMap.ext fun v =>
      (ha (L.symm v)).symm.trans (congrArg a (L.apply_symm_apply v)))
  -- the derivative is not the identity
  have h1 : ∃ v, D v ≠ v := by
    by_contra! h
    obtain ⟨z, hz, hz'⟩ := dense_regular.inter_nhds_nonempty
      (eventually_eq_of_mfderiv_eq (hσ y) (.of_forall hmm) hy (ContinuousLinearMap.ext h))
    exact hr z hz hz'
  have h2 := finrank_eqLocus_add_two_le (a := D.toLinearMap)
    (mfderiv_mfderiv_of_involution (hσ y) (.of_forall hmm) hy) hD h1
  have h3 : finrank ℝ E = 3 := L.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  change 2 * finrank ℝ (LinearMap.eqLocus D.toLinearMap LinearMap.id) < finrank ℝ E
  omega

/-- **An odd unit pair**: over the quotient of a closed three-manifold by an involution there are a
function and a one-form on the manifold which change their signs under the involution and whose
squares add up to one. -/
theorem MetricFrame.exists_odd_pair [CompactSpace (Cover I X)] (T : MetricFrame I X 3)
    {m : Move I X} (hm : (move m).source = univ) (hmm : ∀ y, move m (move m y) = y)
    (hr : ∀ y ∈ regular, move m y ≠ y) :
    ∃ (f : Cover I X → ℝ) (v : Cover I X → PiLp 2 fun _ : Fin 3 => ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧
      (trivial T.cover ℝ).forms.IsSmooth v ∧ (∀ y, f y ^ 2 + ‖v y‖ ^ 2 = 1) ∧
        ∀ y ∈ regular, f (move m y) = -f y ∧ v (move m y) = -v y := by
  obtain ⟨f, hf, hfo, hf0⟩ := exists_odd_regular (contMDiffOn_univ.1 (hm ▸ contMDiffOn_move m)) hmm
    fun y => T.finrank_eqLocus_le hm hmm hr
  obtain ⟨g, v, hg, hv, hgv, h⟩ := T.exists_unit_pair hf hf0
  exact ⟨g, v, hg, hv, hgv, by simpa using h m (-1) hm (by norm_num) (by simpa using hfo)⟩

end FurtherProofs.Orbifold
