/-
Differences of solutions of a path of equations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SolutionSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Unique
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Differences of solutions

The difference of two solutions of a path of equations consists of the difference of the times and
a square integrable form.  To first order at a solution `z`, the pairing with a form in the slice
through `z` does not change along the orbits of the gauge group.

## Main definition

* `FurtherProofs.PropertyP.SolutionSpace.difference z y`: the difference `y - z`.

## Main result

* `FurtherProofs.PropertyP.SolutionSpace.eventually_abs_inner_difference_le`: the pairing.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {Λ : Type*} [NormedAddCommGroup Λ]
  {P : Λ → Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]}

namespace SolutionSpace

omit [NormedAddCommGroup Λ] in
theorem isNear_form (z y : SolutionSpace he P A₀) : IsNear e y.form z.form :=
  y.isNear.trans z.isNear.symm

/-- The difference of the solutions `y` and `z`. -/
def difference (z y : SolutionSpace he P A₀) : Λ × Lp FormSpace 2 (frameVolume e) :=
  (y.time - z.time, (z.isNear_form y).memLp_two.toLp)

omit [NormedAddCommGroup Λ] in
theorem toForm_form_sub_mem (z y : SolutionSpace he P A₀) (x : M) :
    toForm (y.form - z.form) x ∈ imaginaryForms := fun i => by
  rw [toForm_apply, Pi.sub_apply, Pi.sub_apply, Quaternion.re_sub,
    (y.isSolution.isConnection i).2.1 x, (z.isSolution.isConnection i).2.1 x, sub_zero]

theorem eLpNorm_form_sub_le_edist (z y : SolutionSpace he P A₀) :
    eLpNorm (toForm (y.form - z.form)) 2 (frameVolume e) ≤ edist y z := by
  rw [edist_def]
  exact (le_max_left _ _).trans (le_max_right _ _)

variable [BoundarylessManifold I M] [ht : Fact (IsTwist e q)]

/-- **To first order the pairing with a form in the slice does not change along orbits.** -/
theorem eventually_abs_inner_difference_le {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    (z : SolutionSpace he P A₀) {C : ℝ≥0} (hC : ∀ f, IsTwistedTest I q f →
      eLpNorm f 2 (frameVolume e) ≤ C * eLpNorm (covForm e z.form f) 2 (frameVolume e))
    {k : Lp FormSpace 2 (frameVolume e)} (hk : IsCoclosed e q z.form k) {c : ℝ≥0} (hc : 0 < c) :
    ∀ᶠ p in 𝓝 (z, z), (∃ g : nearGauge e q A₀, g • p.1 = p.2) →
      ENNReal.ofReal |⟪k, (difference z p.1).2 - (difference z p.2).2⟫| ≤
        c * (edist p.1 z + edist p.2 z) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_abs_integral_inner_sub_le he ht.out hχ
    (fun i => (z.isSolution.isConnection i).1.continuous) hC hk (Lp.memLp k) (c := c) hc
  have hball : {y : SolutionSpace he P A₀ | edist y z < δ} ∈ 𝓝 z :=
    Metric.eball_mem_nhds z (ENNReal.coe_pos.2 hδ)
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hball hball] with p ⟨h1, h2⟩ hg
  have hp : ∀ y : SolutionSpace he P A₀,
      (fun i x => z.form i x + toForm (y.form - z.form) x i) = y.form := fun y => by
    funext i x
    simp
  have h3 := hδ' (toForm (p.1.form - z.form)) (toForm (p.2.form - z.form))
    (z.toForm_form_sub_mem p.1) (z.toForm_form_sub_mem p.2) (z.isNear_form p.1).memLp_two
    (z.isNear_form p.2).memLp_two ((z.eLpNorm_form_sub_le_edist p.1).trans (le_of_lt h1))
    ((z.eLpNorm_form_sub_le_edist p.2).trans (le_of_lt h2)) (by
      rw [hp, hp]
      exact (exists_smul_eq_iff.1 hg).2)
  have h4 : ⟪k, (difference z p.1).2 - (difference z p.2).2⟫ =
      -∫ x, ⟪k x, toForm (p.2.form - z.form) x - toForm (p.1.form - z.form) x⟫ ∂frameVolume e := by
    rw [L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (difference z p.1).2 (difference z p.2).2,
      (z.isNear_form p.1).memLp_two.coeFn_toLp, (z.isNear_form p.2).memLp_two.coeFn_toLp]
      with x h5 h6 h7
    rw [h5, Pi.sub_apply, difference, difference, h6, h7, ← inner_neg_right, neg_sub]
  rw [h4, abs_neg]
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine mul_le_mul' le_rfl ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  refine add_le_add ?_ ?_
  · exact ENNReal.ofReal_toReal_le.trans (z.eLpNorm_form_sub_le_edist p.1)
  · exact ENNReal.ofReal_toReal_le.trans (z.eLpNorm_form_sub_le_edist p.2)

end SolutionSpace

end FurtherProofs.PropertyP
