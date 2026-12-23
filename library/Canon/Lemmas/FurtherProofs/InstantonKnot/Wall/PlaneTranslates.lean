/-
The anti-self-dual connections near the wall as a bundle of spheres over a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFamily

/-!
# Affine coordinates on the connections near the wall

Near the wall the anti-self-dual connections are the translates of small solutions, which belong to
the non-zero vectors of a complex plane.  With affine coordinates on the lines of the plane they
form a family over the product of a real and a complex plane.

## Main definition

* `FurtherProofs.InstantonKnot.planeTranslate r a`: the family.

## Main results

* `FurtherProofs.InstantonKnot.planeTranslate_add_single_zero`,
  `FurtherProofs.InstantonKnot.planeTranslate_add_single_one`: its periods.
* `FurtherProofs.InstantonKnot.IsPlaneFamily.exists_planeTranslate_eq`: the change of the affine
  coordinate.
* `FurtherProofs.InstantonKnot.IsPlaneFamily.exists_isGaugeEquivalent_planeTranslate`: all
  solutions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth choice of the square roots of the inverse phases of complex numbers. -/
private theorem exists_sqrt_phase {z₀ : ℂ} (h : z₀ ≠ 0) : ∃ (U : Set ℂ) (g : ℂ → Circle),
    IsOpen U ∧ z₀ ∈ U ∧ 0 ∉ U ∧ ContDiffOn ℝ ∞ (fun z => (g z : ℂ)) U ∧
      ∀ z ∈ U, (g z : ℂ) ^ 2 * z = ‖z‖ := by
  refine ⟨{z | z / z₀ ∈ Complex.slitPlane}, fun z =>
    Circle.exp (-((z₀.arg + (Complex.log (z / z₀)).im) / 2)),
    Complex.isOpen_slitPlane.preimage (by fun_prop), ?_, by simp, ?_, fun z hz => ?_⟩
  · simp [div_self h]
  · simp only [Circle.coe_exp]
    have h1 : ContDiffOn ℝ ∞ (fun z => Complex.log (z / z₀)) {z | z / z₀ ∈ Complex.slitPlane} :=
      fun z hz => (((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z
        (contDiffAt_id.div_const z₀)).contDiffWithinAt
    have h2 : ContDiffOn ℝ ∞ (fun z => -((z₀.arg + (Complex.log (z / z₀)).im) / 2))
        {z | z / z₀ ∈ Complex.slitPlane} :=
      ((contDiffOn_const.add (Complex.imCLM.contDiff.comp_contDiffOn h1)).div_const 2).neg
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn h2).mul contDiffOn_const).cexp
  · have h1 : (Circle.exp (-((z₀.arg + (Complex.log (z / z₀)).im) / 2)) : ℂ) ^ 2 =
        (Complex.exp (z₀.arg * Complex.I) * Complex.exp ((z / z₀).arg * Complex.I))⁻¹ := by
      rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg,
        Complex.log_im]
      congr 1
      push_cast
      ring
    have h2 : z = z₀ * (z / z₀) := (mul_div_cancel₀ z h).symm
    have h3 : z = ‖z‖ *
        (Complex.exp (z₀.arg * Complex.I) * Complex.exp ((z / z₀).arg * Complex.I)) :=
      h2.trans ((congrArg₂ (· * ·) (Complex.norm_mul_exp_arg_mul_I z₀).symm
        (Complex.norm_mul_exp_arg_mul_I (z / z₀)).symm).trans (by
          rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← norm_mul, ← h2]))
    exact (congrArg (· * z) h1).trans
      ((inv_mul_eq_iff_eq_mul₀ (by simp)).2 (h3.trans (mul_comm _ _)))

variable {r ε : ℝ}
  {a : ℂ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
  {p : EuclideanSpace ℝ (Fin 4)}

/-- **The connections near the wall** with an affine coordinate on the lines of the plane. -/
def planeTranslate (r : ℝ)
    (a : ℂ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace)
    (p : EuclideanSpace ℝ (Fin 4)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace :=
  wallTranslate r !₂[p 0, p 1] (a (1, planePart p))

/-- **The period** of the family in the first direction, up to a gauge transformation. -/
theorem planeTranslate_add_single_zero (r : ℝ)
    (a : ℂ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace)
    (p : EuclideanSpace ℝ (Fin 4)) : planeTranslate r a (p + EuclideanSpace.single 0 2) =
      (wallLine r).toQuaternionBundle.gaugeTransform
        (fun x => ((((AddCircle.toCircle (T := (1 : ℝ)) (x.2 1))⁻¹ : Circle) *
          Circle.exp (-(2 * π * p 1)) : ℂ) : ℍ[ℝ])) (planeTranslate r a p) := by
  have h1 : (!₂[(p + EuclideanSpace.single 0 2 : EuclideanSpace ℝ (Fin 4)) 0,
      (p + EuclideanSpace.single 0 2 : EuclideanSpace ℝ (Fin 4)) 1] : EuclideanSpace ℝ (Fin 2)) =
        !₂[p 0, p 1] + EuclideanSpace.single 0 2 := by
    ext i
    fin_cases i <;> simp
  have h2 : planePart (p + EuclideanSpace.single 0 2) = planePart p := by simp [planePart]
  simp only [planeTranslate, h1, h2]
  exact_mod_cast (wallTranslate_add_single_zero r !₂[p 0, p 1] (a (1, planePart p))).2

/-- **The period** of the family in the second direction, up to a gauge transformation. -/
theorem planeTranslate_add_single_one (r : ℝ)
    (a : ℂ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace)
    (p : EuclideanSpace ℝ (Fin 4)) : planeTranslate r a (p + EuclideanSpace.single 1 2) =
      (wallLine r).toQuaternionBundle.gaugeTransform
        (fun x => ((AddCircle.toCircle (T := (1 : ℝ)) (x.2 0) : ℂ) : ℍ[ℝ]))
          (planeTranslate r a p) := by
  have h1 : (!₂[(p + EuclideanSpace.single 1 2 : EuclideanSpace ℝ (Fin 4)) 0,
      (p + EuclideanSpace.single 1 2 : EuclideanSpace ℝ (Fin 4)) 1] : EuclideanSpace ℝ (Fin 2)) =
        !₂[p 0, p 1] + EuclideanSpace.single 1 2 := by
    ext i
    fin_cases i <;> simp
  have h2 : planePart (p + EuclideanSpace.single 1 2) = planePart p := by simp [planePart]
  simp only [planeTranslate, h1, h2]
  exact (wallTranslate_add_single_one r !₂[p 0, p 1] (a (1, planePart p))).2

/-- Translates of rotated connections. -/
private theorem wallTranslate_phaseForm (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2)) (g : Circle)
    (b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    wallTranslate r τ (phaseForm (g⁻¹ ^ 2) b) = (wallLine r).toQuaternionBundle.gaugeTransform
      (fun _ => ((g : ℂ) : ℍ[ℝ])) (wallTranslate r τ b) := by
  refine funext fun x => PiLp.ext fun i => ?_
  rw [LineBundle.gaugeTransform_coe _ (v := fun _ => g) contMDiff_const (ρ := 0) fun i => by
    rw [frameDeriv_fun_const]; simp]
  show lineTurn _ (lineTurn _ _) + wallForm _ x i =
    lineTurn _ (lineTurn _ _ + wallForm _ x i) + (0 : ℝ) • _
  rw [map_add, wallForm_apply, map_smul, lineTurn_coe, lineTurn_lineTurn, lineTurn_lineTurn,
    mul_comm, zero_smul, add_zero]

private theorem swap_ne_zero {v : ℂ × ℂ} (hv : v ≠ 0) : v.swap ≠ 0 := fun h => hv (by
  simpa using congrArg Prod.swap h)

namespace IsPlaneFamily

variable (h : IsPlaneFamily r ε a)
include h

/-- The other affine coordinate. -/
theorem comp_swap : IsPlaneFamily r ε fun v => a v.swap where
  isSmoothFamily := h.isSmoothFamily.comp_param (φ := Prod.swap)
    (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hv => swap_ne_zero hv
  isSolution hv := h.isSolution (swap_ne_zero hv)
  isCoclosed hv := h.isCoclosed (swap_ne_zero hv)
  integral_eq_zero hv := h.integral_eq_zero (swap_ne_zero hv)
  eLpNorm_le hv := h.eLpNorm_le (swap_ne_zero hv)
  apply_smul hv _ ht := h.apply_smul (swap_ne_zero hv) ht
  apply_circle_smul hv c := h.apply_circle_smul (swap_ne_zero hv) c
  exists_norm_sub_le {v} hv := by
    obtain ⟨C, hC⟩ := h.exists_norm_sub_le (swap_ne_zero hv)
    refine ⟨C, fun v' hv' => (hC _ (swap_ne_zero hv')).imp fun t ht => ?_⟩
    rwa [Prod.norm_def, max_comm] at ht
  exists_isGaugeEquivalent hA := by
    obtain ⟨τ, v, hv, h1⟩ := h.exists_isGaugeEquivalent hA
    exact ⟨τ, v.swap, swap_ne_zero hv, h1⟩

/-- The family is smooth. -/
theorem isSmoothFamily_planeTranslate :
    (wallLine r).toQuaternionBundle.forms.IsSmoothFamily univ (planeTranslate r a) := by
  refine isSmoothFamily_wallTranslate (τ := fun p : EuclideanSpace ℝ (Fin 4) => !₂[p 0, p 1])
    (h.isSmoothFamily.comp_param (φ := fun p => (1, planePart p))
      (contDiff_const.prodMk contDiff_planePart).contDiffOn fun p _ => by simp) ?_
  refine (contDiff_euclidean.2 fun i => ?_).contDiffOn
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff

/-- The family consists of anti-self-dual connections. -/
theorem isSolution_planeTranslate (p : EuclideanSpace ℝ (Fin 4)) :
    (wallLine r).toQuaternionBundle.IsSolution 0 (planeTranslate r a p) :=
  isSolution_wallTranslate (h.isSolution (by simp))

/-- Complex multiples of the vectors. -/
theorem apply_smul_eq {v : ℂ × ℂ} (hv : v ≠ 0) {z : ℂ} {c : Circle} (hz : z ≠ 0)
    (hc : (‖z‖ : ℂ) * c = z) : a (z • v) = phaseForm c (a v) := by
  rw [← h.apply_circle_smul hv, ← h.apply_smul (smul_ne_zero (Circle.coe_ne_zero c) hv)
    (norm_pos_iff.2 hz), ← Complex.coe_smul, smul_smul, hc]

/-- **The change of the affine coordinate**, up to gauge transformations. -/
theorem exists_planeTranslate_eq (hp : planePart p ≠ 0) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 4))) (g : EuclideanSpace ℝ (Fin 4) → ℂ), IsOpen U ∧ p ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ ∀ q ∈ U, g q ^ 2 * planePart q = ‖planePart q‖ ∧
        planeTranslate r a q = (wallLine r).toQuaternionBundle.gaugeTransform
          (fun _ => (g q : ℍ[ℝ])) (planeTranslate r (fun v => a v.swap) (planeInversion q)) := by
  obtain ⟨U, g, hU, hpU, h0, hg, hg'⟩ := exists_sqrt_phase hp
  refine ⟨planePart ⁻¹' U, fun q => g (planePart q), hU.preimage contDiff_planePart.continuous, hpU,
    hg.comp contDiff_planePart.contDiffOn fun _ hq => hq, fun q hq => ⟨hg' _ hq, ?_⟩⟩
  have hz : planePart q ≠ 0 := fun hz => h0 (hz ▸ hq)
  have h1 := h.apply_smul_eq (v := ((planePart q)⁻¹, 1)) (by simp) (c := (g (planePart q))⁻¹ ^ 2) hz
    (by
      rw [← hg' _ hq]
      push_cast
      have h2 := Circle.coe_ne_zero (g (planePart q))
      field_simp)
  have h2 : a (1, planePart q) = phaseForm ((g (planePart q))⁻¹ ^ 2) (a ((planePart q)⁻¹, 1)) := by
    rw [← h1, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_inv_cancel₀ hz, mul_one]
  exact (congrArg (wallTranslate r !₂[q 0, q 1]) h2).trans (wallTranslate_phaseForm _ _ _ _)

/-- **Translates of the small solutions** belong to the family. -/
theorem isGaugeEquivalent_planeTranslate (τ : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) {v : ℂ × ℂ}
    (hv : v.1 ≠ 0) : (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r τ (a v))
      (planeTranslate r a !₂[τ 0 + m 0 • 2, τ 1 + m 1 • 2, (v.2 / v.1).re, (v.2 / v.1).im]) := by
  have h1 := (isGaugeEquivalent_wallTranslate_add_zsmul r τ (A := a v) 0 (m 0)).trans
    (isGaugeEquivalent_wallTranslate_add_zsmul r _ 1 (m 1))
  have h2 : τ + m 0 • EuclideanSpace.single 0 2 + m 1 • EuclideanSpace.single 1 2 =
      !₂[τ 0 + m 0 • 2, τ 1 + m 1 • 2] := by
    ext i
    fin_cases i <;> simp
  have h3 := h.apply_smul_eq (v := (1, v.2 / v.1)) (by simp) (c := Circle.exp v.1.arg) hv (by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I])
  rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_div_cancel₀ _ hv] at h3
  rw [h2, h3] at h1
  rw [h3]
  exact h1.trans (isGaugeEquivalent_wallTranslate (isGaugeEquivalent_phaseForm _ _)).symm

/-- **All solutions** belong to the family or to the other affine coordinate zero. -/
theorem exists_isGaugeEquivalent_planeTranslate
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hA : (wallLine r).toQuaternionBundle.IsSolution 0 A) (s t : ℝ) :
    ∃ p : EuclideanSpace ℝ (Fin 4), p 0 ∈ Ico s (s + 2) ∧ p 1 ∈ Ico t (t + 2) ∧
      ((wallLine r).toQuaternionBundle.IsGaugeEquivalent A (planeTranslate r a p) ∨
        planePart p = 0 ∧ (wallLine r).toQuaternionBundle.IsGaugeEquivalent A
          (planeTranslate r (fun v => a v.swap) p)) := by
  obtain ⟨τ, v, hv, h1⟩ := h.exists_isGaugeEquivalent hA
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico two_pos (τ 0) s
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico two_pos (τ 1) t
  by_cases h0 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h0 h2)
    refine ⟨_, hm, hn, .inr ⟨?_, h1.trans (h.comp_swap.isGaugeEquivalent_planeTranslate τ ![m, n]
      (v := v.swap) h2)⟩⟩
    simp [planePart, h0, Complex.ext_iff]
  · exact ⟨_, hm, hn, .inl (h1.trans (h.isGaugeEquivalent_planeTranslate τ ![m, n] h0))⟩

end IsPlaneFamily

end FurtherProofs.InstantonKnot
