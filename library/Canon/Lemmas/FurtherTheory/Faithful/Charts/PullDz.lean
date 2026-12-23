/-
The derivative of functions on the target of a map of the half-plane, read on the source.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Sobolev
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Stokes

/-!
# The derivative on the target of a map

For a map `w` of the half-plane and a function `x` on its target, the derivative `∂x` at `w z` times
the Jacobian of `w` is an expression in the derivatives of `x ∘ w`.  Over the quotient by a
cocompact group it is orthogonal to holomorphic forms.

## Main definitions

* `FurtherTheory.Faithful.dzPull`

## Main results

* `FurtherTheory.Faithful.dzPull_comp`: the value on `x ∘ w`.
* `FurtherTheory.Faithful.IsCutoff.integral_inner_dzPull`: orthogonality to holomorphic forms.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {V : Type*} [NormedAddCommGroup V]

section Normed

variable [NormedSpace ℂ V]

/-- The derivative `∂` on the target of `w`, times the Jacobian of `w`. -/
def dzPull (w : ℂ → ℂ) (f : ℂ → V) (z : ℂ) : V :=
  conj (dz w z) • dz f z - conj (dzbar w z) • dzbar f z

/-- The Jacobian of a map of the plane. -/
def planeJacobian (w : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖dz w z‖ ^ 2 - ‖dzbar w z‖ ^ 2

/-- The chain rule for `∂` and `∂̄`. -/
theorem dz_comp_map {x : ℂ → V} {w : ℂ → ℂ} {z : ℂ} (hx : DifferentiableAt ℝ x (w z))
    (hw : DifferentiableAt ℝ w z) :
    dz (fun y => x (w y)) z = dz w z • dz x (w z) + conj (dzbar w z) • dzbar x (w z) ∧
      dzbar (fun y => x (w y)) z = dzbar w z • dz x (w z) + conj (dz w z) • dzbar x (w z) := by
  refine dz_eq_of_hasFDerivAt (hx.hasFDerivAt.comp z hw.hasFDerivAt) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_apply_eq_dz, fderiv_apply_eq_dz]
  simp only [smul_eq_mul, map_add, map_mul, conj_conj]
  module

/-- The derivative on the target, for functions of the target. -/
theorem dzPull_comp {x : ℂ → V} {w : ℂ → ℂ} {z : ℂ} (hx : DifferentiableAt ℝ x (w z))
    (hw : DifferentiableAt ℝ w z) :
    dzPull w (fun y => x (w y)) z = (planeJacobian w z : ℂ) • dz x (w z) := by
  obtain ⟨h1, h2⟩ := dz_comp_map hx hw
  rw [dzPull, h1, h2, planeJacobian, ofReal_sub, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
  module

end Normed

variable [InnerProductSpace ℂ V] {Γ : Type*} [Group Γ] {ι ι' : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {R : Γ →* (V ≃ₗᵢ[ℂ] V)}

/-- The derivatives of an equivariant map of the half-plane. -/
theorem dz_mul_deriv_moebius {w : ℂ → ℂ} (hw : ContDiffOn ℝ 1 w upperHalfPlaneSet)
    (hm : MapsTo w upperHalfPlaneSet upperHalfPlaneSet)
    (hwγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, w (moebius (ι γ) z) = moebius (ι' γ) (w z)) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    dz w (moebius (ι γ) z) * deriv (moebius (ι γ)) z = deriv (moebius (ι' γ)) (w z) * dz w z ∧
      dzbar w (moebius (ι γ) z) * conj (deriv (moebius (ι γ)) z) =
        deriv (moebius (ι' γ)) (w z) * dzbar w z := by
  have hd : ∀ y ∈ upperHalfPlaneSet, DifferentiableAt ℝ w y := fun y hy =>
    (hw.differentiableOn one_ne_zero).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hy)
  have e := dz_congr (f := w ∘ moebius (ι γ)) (g := fun y => moebius (ι' γ) (w y)) (z := z)
    (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun y hy => hwγ γ y hy)
  have h1 := dz_comp (hd _ (moebius_mem _ hz)) (differentiableAt_moebius (ι γ) hz)
  have hh := differentiableAt_moebius (ι' γ) (hm hz)
  have h2 := dz_comp_map (hh.restrictScalars ℝ) (hd z hz)
  have h3 := wirtinger_of_differentiableAt hh
  rw [dz_eq_wirtinger (moebius (ι' γ)), dzbar_eq_wirtingerBar (moebius (ι' γ)), h3.1, h3.2,
    smul_zero, smul_zero, add_zero, add_zero] at h2
  constructor
  · rw [mul_comm, ← smul_eq_mul, ← h1.1, e.1, h2.1, smul_eq_mul, mul_comm]
  · rw [mul_comm, ← smul_eq_mul, ← h1.2, e.2, h2.2, smul_eq_mul, mul_comm]

/-- **Derivatives are orthogonal to holomorphic forms**, read on the source of an equivariant
map. -/
theorem IsCutoff.integral_inner_dzPull [CompleteSpace V] (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hm : MapsTo w upperHalfPlaneSet upperHalfPlaneSet)
    (hwγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, w (moebius (ι γ) z) = moebius (ι' γ) (w z))
    {y a : ℂ → V} (hy : ContDiffOn ℝ ∞ y upperHalfPlaneSet) (hyγ : IsAffineEquivariant ι R 0 y)
    (ha : DifferentiableOn ℂ a upperHalfPlaneSet) (haγ : IsEquivariantForm ι' R a) :
    ∫ z, χ z • inner ℂ (dzPull w y z) (a (w z)) = 0 := by
  have hU := isOpen_upperHalfPlaneSet
  have hdiff : ∀ {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f upperHalfPlaneSet →
      ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ f z := fun hf z hz =>
    (hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have has : ContDiffOn ℝ ∞ a upperHalfPlaneSet := (ha.contDiffOn hU).restrict_scalars ℝ
  have haw : ContDiffOn ℝ ∞ (fun z => a (w z)) upperHalfPlaneSet := has.comp hw hm
  have hdw := contDiffOn_dz hw
  set f : ℂ → ℂ := fun z => inner ℂ (y z) (a (w z)) with hf
  have hfs : ContDiffOn ℝ ∞ f upperHalfPlaneSet := hy.inner ℂ haw
  have hfγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      deriv (moebius (ι' γ)) (w z) * f (moebius (ι γ) z) = f z := fun γ z hz => by
    simp only [hf]
    rw [hwγ γ z hz, ← inner_smul_right, haγ γ _ (hm hz), hyγ γ z hz, Pi.zero_apply, zero_add,
      LinearIsometryEquiv.inner_map_map]
  have h1 : ∫ z, χ z • dzbar (fun z => dz w z * f z) z = 0 := by
    refine hχ.integral_dzbar_eq_zero h ((hdw.1.mul hfs).of_le (by norm_num)) fun γ z hz => ?_
    rw [mul_right_comm, (dz_mul_deriv_moebius (hw.of_le (by norm_num)) hm hwγ γ hz).1,
      mul_right_comm, hfγ γ z hz, mul_comm]
  have h2 : ∫ z, χ z • dzbar (fun z => conj (dzbar w z * f z)) z = 0 := by
    refine hχ.integral_dzbar_eq_zero h ((conjCLE.contDiff.comp_contDiffOn
      (hdw.2.mul hfs)).of_le (by norm_num)) fun γ z hz => ?_
    rw [← conj_conj (deriv (moebius (ι γ)) z), ← map_mul, mul_right_comm,
      (dz_mul_deriv_moebius (hw.of_le (by norm_num)) hm hwγ γ hz).2, mul_right_comm, hfγ γ z hz,
      mul_comm]
  have h3 : ∀ z, χ z • inner ℂ (dzPull w y z) (a (w z)) =
      χ z • dzbar (fun z => dz w z * f z) z -
        conj (χ z • dzbar (fun z => conj (dzbar w z * f z)) z) := fun z => by
    by_cases hz : z ∈ upperHalfPlaneSet
    · have hf' := wirtinger_inner ((hy.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds hz)) ((haw.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz))
      have ha' := dz_comp_map (((ha _ (hm hz)).differentiableAt
        (hU.mem_nhds (hm hz))).restrictScalars ℝ) (hdiff hw z hz)
      have ha0 : dzbar a (w z) = 0 := (dzbar_eq_zero_of_differentiableOn ha).2 _ (hm hz)
      have e1 := (wirtinger_mul (hdiff hdw.1 z hz) (hdiff hfs z hz)).2
      have e2 := (wirtinger_conj (f := fun z => dzbar w z * f z) ((hdiff hdw.2 z hz).mul
        (hdiff hfs z hz))).2
      rw [(wirtinger_mul (hdiff hdw.2 z hz) (hdiff hfs z hz)).1, hf'.1, ha'.1, ha0,
        ← dz_eq_wirtinger, dz_dzbar_comm ((hw.contDiffAt (hU.mem_nhds hz)).of_le
          ENat.LEInfty.out)] at e2
      rw [hf'.2, ha'.2, ha0] at e1
      simp only [← dzbar_eq_wirtingerBar] at e1 e2
      rw [e1, e2]
      simp only [dzPull, inner_sub_left, inner_smul_left, inner_smul_right, Complex.real_smul,
        map_mul, map_add, conj_conj, conj_ofReal, smul_zero, add_zero]
      ring
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  simp only [h3]
  have hint : ∀ {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f upperHalfPlaneSet →
      Integrable fun z => χ z • dzbar f z := fun hf =>
    Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.smul (continuousOn_dz hU (hf.of_le (by norm_num))).2) hU
      ((tsupport_smul_subset_left _ _).trans hχ.tsupport_subset)) hχ.hasCompactSupport.smul_right
  rw [integral_sub (hint (hdw.1.mul hfs)), h1, integral_conj, h2, map_zero, sub_zero]
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp
    (hint (conjCLE.contDiff.comp_contDiffOn (hdw.2.mul hfs)))

end FurtherTheory.Faithful
