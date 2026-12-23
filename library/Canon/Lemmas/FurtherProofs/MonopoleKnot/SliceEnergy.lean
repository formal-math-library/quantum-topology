/-
The gradient of the Chern-Simons-Dirac functional bounds the energy of a slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Calculus
import Canon.Lemmas.SeibergWitten.Compactness.APriori
import Canon.Lemmas.SeibergWitten.Dirac
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation

/-!
# The energy of a slice

For a pair `(a, Φ)` on a closed three-manifold the covariant derivative of the spinor, the
curvature and the square of the spinor are bounded in square mean by the gradient of the
functional: the mixed terms of the gradient cancel in the integrated Weitzenböck formula.  A
perturbation of linear growth does not change this.

## Main definitions

* `FurtherProofs.MonopoleKnot.sliceDensity`, `FurtherProofs.MonopoleKnot.sliceEnergy`: the
  three squares together and their integral.

## Main results

* `FurtherProofs.MonopoleKnot.integral_norm_sq_le`: the square of the spinor.
* `FurtherProofs.MonopoleKnot.exists_sliceEnergy_le`: the bound without a perturbation.
* `FurtherProofs.MonopoleKnot.exists_sliceEnergy_le_of_linear`: with a perturbation.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The density `|∇_a Φ|² + |Φ|⁴ + |F_a|²` of the energy of the pair `x = (a, Φ)`. -/
def sliceDensity (x : MonopoleFloer.Field Y) (y : Y) : ℝ :=
  ∑ i, ‖spinorDeriv he u y (x.1 y) (x.2 y) (fun j => frameDeriv e j x.2 y) i‖ ^ 2 +
    ‖x.2 y‖ ^ 4 + ∑ k, starCurvature he u x.1 y k ^ 2

/-- The integral of `|∇_a Φ|² + |Φ|⁴ + |F_a|²` for the pair `x = (a, Φ)`. -/
def sliceEnergy (x : MonopoleFloer.Field Y) : ℝ := ∫ y, sliceDensity he u x y ∂frameVolume e

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The density of the energy is not negative. -/
theorem sliceDensity_nonneg (x : MonopoleFloer.Field Y) (y : Y) : 0 ≤ sliceDensity he u x y := by
  unfold sliceDensity
  positivity

variable {u} in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The density of the energy of a smooth path is continuous. -/
theorem continuous_sliceDensity (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    Continuous fun p : ℝ × Y => sliceDensity he u (z p.1) p.2 :=
  ((continuous_finsetSum _ fun i _ =>
    (contMDiff_spinorDeriv_family he hdir hz i).continuous.norm.pow 2).add
      (hz.2.continuous.norm.pow 4)).add (continuous_finsetSum _ fun k _ =>
        (contMDiff_starCurvature_family he hdir hz k).continuous.pow 2)

variable {u} in
omit [T2Space Y] in
/-- The density of the energy of a smooth pair is integrable. -/
theorem integrable_sliceDensity (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    Integrable (sliceDensity he u x) (frameVolume e) :=
  integrable_frameVolume he ((continuous_sliceDensity he hdir (z := fun _ : ℝ => x)
    ⟨contMDiff_family_of_point hx.1, contMDiff_family_of_point hx.2⟩).comp
      (f := fun y : Y => ((0 : ℝ), y)) (by fun_prop))

variable {u} in
omit [T2Space Y] in
/-- The fourth power of the spinor is bounded by the energy. -/
theorem integral_norm_pow_four_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    ∫ y, ‖x.2 y‖ ^ 4 ∂frameVolume e ≤ sliceEnergy he u x := by
  refine integral_mono (integrable_frameVolume he (hx.2.continuous.norm.pow 4))
    (integrable_sliceDensity he hdir hx) fun y => ?_
  have h1 : 0 ≤ ∑ i, ‖spinorDeriv he u y (x.1 y) (x.2 y) (fun j => frameDeriv e j x.2 y) i‖ ^ 2 :=
    by positivity
  have h2 : 0 ≤ ∑ k, starCurvature he u x.1 y k ^ 2 := by positivity
  simp only [sliceDensity]
  linarith

variable {u} in
omit [T2Space Y] in
/-- **The square of the spinor** is small compared with the energy. -/
theorem integral_norm_sq_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {ε : ℝ} (hε : 0 < ε) :
    ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e ≤
      ε * sliceEnergy he u x + (frameVolume e).real univ / (4 * ε) := by
  have := isFiniteMeasure_frameVolume he
  have h1 : Integrable (fun y => ‖x.2 y‖ ^ 4) (frameVolume e) :=
    integrable_frameVolume he (hx.2.continuous.norm.pow 4)
  have h2 : ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e ≤
      ∫ y, ε * ‖x.2 y‖ ^ 4 + 1 / (4 * ε) ∂frameVolume e := by
    refine integral_mono (integrable_frameVolume he (hx.2.continuous.norm.pow 2))
      ((h1.const_mul ε).add (integrable_const _)) fun y => ?_
    have h3 : 0 ≤ (2 * ε * ‖x.2 y‖ ^ 2 - 1) ^ 2 / (4 * ε) := by positivity
    have h4 : (2 * ε * ‖x.2 y‖ ^ 2 - 1) ^ 2 / (4 * ε) =
        ε * ‖x.2 y‖ ^ 4 + 1 / (4 * ε) - ‖x.2 y‖ ^ 2 := by
      field_simp
      ring
    linarith
  rw [integral_add (h1.const_mul ε) (integrable_const _), integral_const_mul, integral_const,
    smul_eq_mul, mul_one_div] at h2
  exact h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (integral_norm_pow_four_le he hdir hx) hε.le) _)

/-- **The energy of a slice is bounded by the gradient.** -/
theorem exists_sliceEnergy_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) :
    ∃ C : ℝ, ∀ x : MonopoleFloer.Field Y, IsSmoothField x →
      sliceEnergy he u x ≤ C * (1 + fieldNorm e 0 (gradient he u (fun _ => 0) x) ^ 2) := by
  have := isFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu hu0
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => by simpa only [Fin.sum_univ_three] using sum_sq_direction he u (hu0 x)
  obtain ⟨K, hK0, hK⟩ := exists_bound_spinorRemainder (he := he) hdir
  set L := (3 * K + 14 * K ^ 2) ^ 2 * (frameVolume e).real univ with hLdef
  have hL : 0 ≤ L := mul_nonneg (sq_nonneg _) measureReal_nonneg
  refine ⟨24 * L + 12, fun x hx => ?_⟩
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (2 : ℝ) • x.2 y :=
    (contMDiff_const (c := (2 : ℝ)) (I' := 𝓘(ℝ, ℝ))).smul hx.2
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ fun y => ((2 : ℝ) • x.2 y, x.1 y) :=
    h2.prodMk_space hx.1
  have hd : ∀ i y, frameDeriv e i (fun y => ((2 : ℝ) • x.2 y, x.1 y)) y =
      ((2 : ℝ) • frameDeriv e i x.2 y, frameDeriv e i x.1 y) := fun i y => by
    have hm := hf.mdifferentiableAt (x := y) (by simp)
    refine Prod.ext ((frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
      hm).symm.trans ?_) (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      hm).symm
    exact frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hx.2.mdifferentiableAt (by simp))
  have hda : ∀ y, (fun i => frameDeriv e i x.1 y) =
      fun i j => frameDeriv e i (fun y => x.1 y j) y := fun y => funext fun i => funext fun j =>
      (frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j)
        (hx.1.mdifferentiableAt (by simp))).symm
  obtain ⟨c, hc⟩ := exists_configuration_of_contMDiff he hf
  simp only [hd] at hc
  set g := gradient he u (fun _ => 0) x with hg
  have hσ : ∀ k : Fin 3, ∀ᵐ y ∂frameVolume e, g.1 y k =
      curvature he u y (c.1 y).1.2 (fun m => ((c.1 y).2 m).2) (k + 1) (k + 2) +
        (1 / 4) * cliffordCLM k (c.1 y).1.1 ((c.1 y).1.1 * imQ (direction he u y)) := fun k => by
    filter_upwards [hc] with y hy
    rw [hy]
    simp only [hg, gradient, im_quadratic_eq_cliffordCLM, starCurvature, hda]
    simp
    ring
  obtain ⟨h1, h2⟩ := integral_le_of_configuration finrank_euclideanSpace_fin hdir hn hK0 hK c hσ
  set V := fun i y => spinorDeriv he u y (x.1 y) (x.2 y) (fun j => frameDeriv e j x.2 y) i
  set F := fun k y => starCurvature he u x.1 y k
  have hcV : ∀ᵐ y ∂frameVolume e, ∀ i, spinorDeriv he u y (c.1 y).1.2 (c.1 y).1.1
      (fun j => ((c.1 y).2 j).1) i = (2 : ℝ) • V i y := hc.mono fun y hy i => by
    rw [hy]
    simp only [V, spinorDeriv, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_comm (2 : ℝ)]
  have hcF : ∀ᵐ y ∂frameVolume e, ∀ k : Fin 3, curvature he u y (c.1 y).1.2
      (fun m => ((c.1 y).2 m).2) (k + 1) (k + 2) = F k y := hc.mono fun y hy k => by
    rw [hy]
    simp only [F, starCurvature, hda]
  have hcD : ∀ᵐ y ∂frameVolume e, ‖dirac he u y (c.1 y).1.2 (c.1 y).1.1
      (fun j => ((c.1 y).2 j).1)‖ ^ 2 = 4 * ‖g.2 y‖ ^ 2 := hc.mono fun y hy => by
    have h := dirac_smul he u y (x.1 y) 2 (x.2 y) fun j => frameDeriv e j x.2 y
    rw [hy]
    simp only [hg, gradient, diracOperator, Pi.zero_apply, Prod.snd_zero, add_zero, norm_neg]
    rw [show (fun j => (2 : ℝ) • frameDeriv e j x.2 y) = (2 : ℝ) • fun j => frameDeriv e j x.2 y
      from rfl, h, norm_smul, mul_pow]
    norm_num
  obtain ⟨-, mV, mF, mβ⟩ := memLp_configuration_fields finrank_euclideanSpace_fin hdir c
  have iV : Integrable (fun y => ∑ i, ‖V i y‖ ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun i _ => ((memLp_congr_ae (hcV.mono fun y hy => by
      rw [Pi.smul_apply, ← inv_smul_smul₀ (two_ne_zero' ℝ) (V i y), ← hy i])).2
        ((mV i).const_smul (2 : ℝ)⁻¹)).norm.integrable_sq
  have i4 : Integrable (fun y => ‖x.2 y‖ ^ 4) (frameVolume e) :=
    (hx.2.continuous.norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have iF : Integrable (fun y => ∑ k, F k y ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun k _ => ((memLp_congr_ae (hcF.mono fun y hy => (hy k).symm)).2
      (mF (k + 1) (k + 2))).integrable_sq
  have iS : Integrable (fun y => ∑ k, g.1 y k ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun k _ => ((memLp_congr_ae (hσ k)).2
      ((mF _ _).add ((mβ k).const_mul (1 / 4)))).integrable_sq
  have iD : Integrable (fun y => ‖g.2 y‖ ^ 2) (frameVolume e) := by
    have h : MemLp (fun y => dirac he u y (c.1 y).1.2 (c.1 y).1.1 fun j => ((c.1 y).2 j).1) 2
        (frameVolume e) := (memLp_congr_ae (ae_of_all _ fun y => by
      simp [dirac_eq_sum, clifford])).2 (memLp_finsetSum Finset.univ fun i _ =>
        (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))).comp_memLp' (mV i))
    refine ((h.norm.integrable_sq.congr hcD).const_mul (1 / 4)).congr (ae_of_all _ fun y => ?_)
    ring
  have e1 : ∫ y, (8 * ∑ i, ‖spinorDeriv he u y (c.1 y).1.2 (c.1 y).1.1
      (fun j => ((c.1 y).2 j).1) i‖ ^ 2 + ‖(c.1 y).1.1‖ ^ 4) ∂frameVolume e =
      32 * ∫ y, ∑ i, ‖V i y‖ ^ 2 ∂frameVolume e + 16 * ∫ y, ‖x.2 y‖ ^ 4 ∂frameVolume e := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iV.const_mul _) (i4.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hc, hcV] with y hy hV
    simp only [hV, norm_smul, mul_pow, ← Finset.mul_sum]
    rw [hy]
    simp only [norm_smul, mul_pow]
    norm_num
    ring
  have e2 : ∫ y, ‖dirac he u y (c.1 y).1.2 (c.1 y).1.1
      (fun j => ((c.1 y).2 j).1)‖ ^ 2 ∂frameVolume e = 4 * ∫ y, ‖g.2 y‖ ^ 2 ∂frameVolume e := by
    rw [integral_congr_ae hcD, integral_const_mul]
  have e3 : ∫ y, ∑ k : Fin 3, curvature he u y (c.1 y).1.2
      (fun m => ((c.1 y).2 m).2) (k + 1) (k + 2) ^ 2 ∂frameVolume e =
      ∫ y, ∑ k, F k y ^ 2 ∂frameVolume e :=
    integral_congr_ae (hcF.mono fun y hy => by simp only [hy])
  rw [e1, e2, mul_assoc 128, ← hLdef] at h1
  rw [e2, e3, mul_assoc 16, ← hLdef] at h2
  have e4 : sliceEnergy he u x = ∫ y, ∑ i, ‖V i y‖ ^ 2 ∂frameVolume e +
      ∫ y, ‖x.2 y‖ ^ 4 ∂frameVolume e + ∫ y, ∑ k, F k y ^ 2 ∂frameVolume e :=
    (integral_add (iV.add i4) iF).trans (congrArg (· + _) (integral_add iV i4))
  rw [e4, fieldNorm_zero_sq, integral_add iD iS]
  have hS : 0 ≤ ∫ y, ∑ k, g.1 y k ^ 2 ∂frameVolume e := integral_nonneg fun y => by positivity
  have hD : 0 ≤ ∫ y, ‖g.2 y‖ ^ 2 ∂frameVolume e := integral_nonneg fun y => by positivity
  have hV : 0 ≤ ∫ y, ∑ i, ‖V i y‖ ^ 2 ∂frameVolume e := integral_nonneg fun y => by positivity
  linarith [mul_nonneg hL hS, mul_nonneg hL hD]

/-- **The energy of a slice is bounded by the perturbed gradient** if the term `v` of the
perturbation grows at most linearly in the spinor. -/
theorem exists_sliceEnergy_le_of_linear
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : MonopoleFloer.Field Y, IsSmoothField x → IsSmoothField v →
      fieldNorm e 0 v ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) →
      sliceEnergy he u x ≤ C * (1 + fieldNorm e 0 (gradient he u (fun _ => v) x) ^ 2) := by
  obtain ⟨C, hC⟩ := exists_sliceEnergy_le he u hu hu0
  have hdir := contMDiff_direction he u hu hu0
  set S := (frameVolume e).real univ
  have hS : 0 ≤ S := measureReal_nonneg
  set ε : ℝ := 1 / (8 * |C| * B ^ 2 + 1) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨2 * |C| * (2 + 4 * B ^ 2 + 4 * B ^ 2 * (S / (4 * ε))), by positivity,
    fun x v hx hv hB => ?_⟩
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e
  have hN : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  set G := fieldNorm e 0 (gradient he u (fun _ => v) x)
  -- the gradient without the perturbation
  have h1 : fieldNorm e 0 (gradient he u (fun _ => 0) x) ^ 2 ≤ 2 * G ^ 2 + 4 * B ^ 2 * (N + 1) := by
    set g := gradient he u (fun _ => 0) x with hg
    have hgs : IsSmoothField g := isSmoothField_gradient he hdir hx
    have hgq : gradient he u (fun _ => v) x = g + v := gradient_eq_add he u (fun _ => v) x
    have hi : ∀ {v : MonopoleFloer.Field Y}, IsSmoothField v →
        Integrable (fun y => ‖v.2 y‖ ^ 2 + ∑ i, v.1 y i ^ 2) (frameVolume e) := fun hv =>
      integrable_frameVolume he ((hv.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hv.1.continuous).pow 2))
    have hs : IsSmoothField (gradient he u (fun _ => v) x) := by
      rw [hgq]
      exact ⟨hgs.1.add hv.1, hgs.2.add hv.2⟩
    have h := integral_mono (hi hgs) (((hi hs).const_mul 2).add ((hi hv).const_mul 2)) fun y => by
      have h1 : ∀ a b : ℝ, a ^ 2 ≤ 2 * (a + b) ^ 2 + 2 * b ^ 2 := fun a b => by
        nlinarith [sq_nonneg (a + 2 * b)]
      have h2 : ‖g.2 y‖ ^ 2 ≤ 2 * ‖(gradient he u (fun _ => v) x).2 y‖ ^ 2 + 2 * ‖v.2 y‖ ^ 2 := by
        have h3 := norm_le_add_norm_add (g.2 y) (v.2 y)
        rw [hgq]
        simp only [Prod.snd_add, Pi.add_apply]
        nlinarith [sq_nonneg (‖g.2 y + v.2 y‖ - ‖v.2 y‖), norm_nonneg (g.2 y),
          norm_nonneg (g.2 y + v.2 y), norm_nonneg (v.2 y)]
      have h3 := fun i => h1 (g.1 y i) (v.1 y i)
      simp only [Fin.sum_univ_three, Pi.add_apply, hgq, Prod.fst_add, Prod.snd_add] at h2 ⊢
      linarith [h3 0, h3 1, h3 2]
    simp only [Pi.add_apply] at h
    rw [integral_add ((hi hs).const_mul 2) ((hi hv).const_mul 2), integral_const_mul,
      integral_const_mul, ← fieldNorm_zero_sq, ← fieldNorm_zero_sq, ← fieldNorm_zero_sq] at h
    have h4 : fieldNorm e 0 v ^ 2 ≤ (B * (√N + 1)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2
    have h5 : (√N + 1) ^ 2 ≤ 2 * (N + 1) := by
      nlinarith [Real.sq_sqrt hN, sq_nonneg (√N - 1)]
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg B)
    rw [mul_pow] at h4
    linarith
  have h2 : N ≤ ε * sliceEnergy he u x + S / (4 * ε) := integral_norm_sq_le he hdir hx hε0
  have h3 : 8 * |C| * B ^ 2 * ε ≤ 1 := by
    rw [hε, mul_one_div, div_le_one (by positivity)]
    linarith
  have h4 : sliceEnergy he u x ≤
      |C| * (1 + fieldNorm e 0 (gradient he u (fun _ => 0) x) ^ 2) :=
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h5 : 0 ≤ sliceEnergy he u x := integral_nonneg (sliceDensity_nonneg he u x)
  have h6 : 4 * |C| * B ^ 2 * N ≤
      sliceEnergy he u x / 2 + 4 * |C| * B ^ 2 * (S / (4 * ε)) := by
    have h := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * |C| * B ^ 2 by positivity)
    have h' := mul_le_mul_of_nonneg_right h3 h5
    linarith
  have h7 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
  have h8 : 0 ≤ |C| * (G ^ 2 * (B ^ 2 * (1 + S / (4 * ε)))) := by positivity
  nlinarith

end FurtherProofs.MonopoleKnot
