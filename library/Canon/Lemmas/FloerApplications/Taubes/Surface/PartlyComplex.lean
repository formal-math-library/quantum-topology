/-
Potentials on a punctured surface on the way to their complex linear parts.
-/
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.Surface.Potentials

/-!
# Potentials on the way to their complex linear parts

The normal operator of a curve is deformed to its complex linear part by a function `b` on the
curve.  On functions its potential `T` becomes `(1 - b) T + b T'` for the complex linear part `T'`
of `T`.

## Main definition

* `FarFloer.Taubes.partlyComplex b L`: the map `L - (b / 2) (L + i L i)`.

## Main result

* `FarFloer.Taubes.IsSurfacePotential.partlyComplex`: the deformed potential.
-/

universe u

open Complex EmbeddedContact Filter Set
open EmbeddedContact.Ends (IsSymmetricLoop)
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

/-- The real linear map `L` without the multiple `b` of its antilinear part. -/
def partlyComplex (b : ℝ) (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  L - (b / 2) • (L + mulI.comp (L.comp mulI))

variable {b b' : ℝ} {L L' : ℂ →L[ℝ] ℂ}

theorem partlyComplex_eq (b : ℝ) (L : ℂ →L[ℝ] ℂ) :
    partlyComplex b L = (1 - b) • L + b • complexPart L := by
  rw [partlyComplex, complexPart]
  module

theorem partlyComplex_zero (L : ℂ →L[ℝ] ℂ) : partlyComplex 0 L = L := by
  rw [partlyComplex_eq, sub_zero, one_smul, zero_smul ℝ (complexPart L), add_zero]

theorem partlyComplex_one (L : ℂ →L[ℝ] ℂ) : partlyComplex 1 L = complexPart L := by
  rw [partlyComplex_eq, sub_self, zero_smul ℝ L, one_smul, zero_add]

/-- The switched potential of an end. -/
theorem switchedPotential_complexPart (S : ℝ → ℂ →L[ℝ] ℂ) (s t : ℝ) :
    switchedPotential S (fun t => complexPart (S t)) s t =
      partlyComplex (Real.smoothTransition (-s)) (S t) := (partlyComplex_eq _ _).symm

theorem smul_partlyComplex (c : ℂ) (b : ℝ) (L : ℂ →L[ℝ] ℂ) :
    c • partlyComplex b L = partlyComplex b (c • L) := by
  refine ContinuousLinearMap.ext fun z => ?_
  simp only [partlyComplex, mulI, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, real_smul, smul_eq_mul]
  ring

private theorem norm_add_mulI_comp_le (L : ℂ →L[ℝ] ℂ) :
    ‖L + mulI.comp (L.comp mulI)‖ ≤ 2 * ‖L‖ := by
  refine (norm_add_le _ _).trans ((add_le_add le_rfl ?_).trans_eq (two_mul _).symm)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun z => ?_
  have h (w : ℂ) : mulI w = I * w := rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h, h, norm_mul, norm_I,
    one_mul]
  exact (L.le_opNorm _).trans_eq (by rw [norm_mul, norm_I, one_mul])

theorem norm_partlyComplex_sub_le (b : ℝ) (L L' : ℂ →L[ℝ] ℂ) :
    ‖partlyComplex b L - partlyComplex b L'‖ ≤ (1 + |b|) * ‖L - L'‖ := by
  have h1 : partlyComplex b L - partlyComplex b L' =
      L - L' - (b / 2) • (L - L' + mulI.comp ((L - L').comp mulI)) := by
    simp only [partlyComplex, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    module
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two, add_mul, one_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (norm_add_mulI_comp_le _)
    (by positivity)).trans_eq (by ring))

theorem norm_partlyComplex_sub_le' (b b' : ℝ) (L : ℂ →L[ℝ] ℂ) :
    ‖partlyComplex b L - partlyComplex b' L‖ ≤ |b - b'| * ‖L‖ := by
  have h1 : partlyComplex b L - partlyComplex b' L =
      -(((b - b') / 2) • (L + mulI.comp (L.comp mulI))) := by
    simp only [partlyComplex]
    module
  rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_two]
  exact (mul_le_mul_of_nonneg_left (norm_add_mulI_comp_le _) (by positivity)).trans_eq (by ring)

theorem isSymmetricLoop_partlyComplex {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A) (b : ℝ) :
    IsSymmetricLoop fun t => partlyComplex b (A t) := by
  have h := isSymmetricLoop_complexPart hA
  simp only [partlyComplex_eq]
  refine ⟨(hA.contDiff.const_smul _).add (h.contDiff.const_smul _), fun t => ?_, fun t v w => ?_⟩
  · change (1 - b) • A (t + 1) + b • complexPart (A (t + 1)) = _
    rw [hA.periodic t]
  · simp only [add_apply, smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hA.inner_apply, h.inner_apply]

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **The deformed potential.** -/
theorem IsSurfacePotential.partlyComplex (hT : IsSurfacePotential v σ l T A) {b c : v.Domain → ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ b v.interior)
    (hc : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, b z = c p) :
    IsSurfacePotential v σ l (fun z => partlyComplex (b z) (T z))
      fun p t => partlyComplex (c p) (A p t) where
  contMDiffOn := hT.contMDiffOn.sub ((hb.div_const 2).smul (hT.contMDiffOn.add
    (contMDiffOn_const.clm_comp (hT.contMDiffOn.clm_comp contMDiffOn_const))))
  isSymmetricLoop p hp := isSymmetricLoop_partlyComplex (hT.isSymmetricLoop p hp) (c p)
  tendsto p hp := by
    refine squeeze_zero_norm' ?_ (by simpa using (hT.tendsto p hp).norm.const_mul (1 + |c p|))
    filter_upwards [hc p hp] with z hz
    rw [hz, smul_partlyComplex]
    exact norm_partlyComplex_sub_le _ _ _

end FarFloer.Taubes
