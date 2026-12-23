/-
The value of a form at the centre of a ball, for bundles with curvature.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RadialGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame

/-!
# The value at the centre of a ball

On a ball of radius `r` let a connection have curvature at most `K`, and let a one-form with values
in the bundle and its image under the operator `(d*, d⁺)` be bounded by `m`.  Then its value at the
centre is at most a constant times `(r + r² K) m` plus a mean of its length.

## Main result

* `FurtherProofs.InstantonKnot.exists_norm_centre_le_of_potential`.
-/

open Set Metric MeasureTheory Module
open scoped ContDiff RealInnerProductSpace NNReal Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (IsDiracSymbol IsFieldBound)

/-- The model space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

/-- The symbol of the deformation operator commutes with linear maps of the values. -/
theorem mapForm_valueSymbol (L : V →ₗ[ℝ] V') (j : Fin 4) (a : PiLp 2 fun _ : Fin 4 => V) :
    mapForm 4 L (valueSymbol V j a) = valueSymbol V' j (mapForm 4 L a) := by
  ext i
  simp [valueSymbol_apply]

theorem norm_mapForm_le {n : ℕ} (L : V →L[ℝ] V) (a : PiLp 2 fun _ : Fin n => V) :
    ‖mapForm n (L : V →ₗ[ℝ] V) a‖ ≤ ‖L‖ * ‖a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

theorem norm_mapForm_of_isometry {n : ℕ} {L : V →L[ℝ] V} (hL : ∀ p, ‖L p‖ = ‖p‖)
    (a : PiLp 2 fun _ : Fin n => V) : ‖mapForm n (L : V →ₗ[ℝ] V) a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (hL (a i))

variable [FiniteDimensional ℝ V]

variable (V) in
/-- **The value at the centre of a ball.** -/
theorem exists_norm_centre_le_of_potential {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (Λ : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Fin 4 → E₄ → E₄) (A : E₄ → E₄ →L[ℝ] V →L[ℝ] V)
      (v : E₄ → PiLp 2 fun _ : Fin 4 => V) (r R K m f : ℝ), 0 < r → r ≤ 1 → r < R →
      IsFieldBound c Λ X (ball 0 r) → ContDiffOn ℝ ∞ A (ball 0 R) →
      (∀ x ∈ ball (0 : E₄) R, ∀ w p q, ⟪A x w p, q⟫ + ⟪p, A x w q⟫ = 0) →
      (∀ x ∈ ball (0 : E₄) r, ∀ i j : Fin 4,
        ‖fderiv ℝ A x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          fderiv ℝ A x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) +
            ⁅A x (EuclideanSpace.single i 1), A x (EuclideanSpace.single j 1)⁆‖ ≤ K) →
      ContDiffOn ℝ 1 v (ball 0 R) → (∀ y ∈ ball 0 r, ‖v y‖ ≤ m) →
      (∀ y ∈ ball 0 r, ‖∑ j, valueSymbol V j (fderiv ℝ v y (X j y) +
        mapForm 4 (A y (X j y) : V →ₗ[ℝ] V) (v y))‖ ≤ f) →
      ‖v 0‖ ≤ C * (r * (f + m) + r ^ 2 * K * m + (r ^ 4)⁻¹ * ∫ y in ball 0 r, ‖v y‖) := by
  have hγ : IsDiracSymbol (valueSymbol V) := isDiracSymbol_valueSymbol
  obtain ⟨C, hC0, hC⟩ := hγ.exists_norm_centre_le hc hc1 Λ
  refine ⟨C * (1 + 64 * c⁻¹), by positivity, fun X A v r R K m f hr hr1 hrR hX hA hskew hK hv hvm
    hvf => ?_⟩
  have hR : 0 < R := hr.trans hrR
  have hrb := mem_ball_self (x := (0 : E₄)) hr
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 hrb 0 0)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hvm 0 hrb)
  have hf0 : 0 ≤ f := (norm_nonneg _).trans (hvf 0 hrb)
  obtain ⟨g, hg, hgi, hg0, hgA⟩ := exists_radialGauge hR hrR.le hA hskew hK
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : (V →L[ℝ] V) →L[ℝ] (PiLp 2 fun _ : Fin 4 => V) →L[ℝ]
      PiLp 2 fun _ : Fin 4 => V, ∀ L a, Γ L a = mapForm 4 (L : V →ₗ[ℝ] V) a :=
    ⟨(mapForm 4 ∘ₗ ContinuousLinearMap.coeLM ℝ).toContinuousBilinearMap, fun _ _ => rfl⟩
  have hΓmul (L L' : V →L[ℝ] V) (a) : Γ (L * L') a = Γ L (Γ L' a) := by
    rw [hΓ, hΓ, hΓ]
    rfl
  have hΓγ (L : V →L[ℝ] V) (j a) : Γ L (valueSymbol V j a) = valueSymbol V j (Γ L a) := by
    rw [hΓ, hΓ, mapForm_valueSymbol]
  have hΓle (L : V →L[ℝ] V) (a) : ‖Γ L a‖ ≤ ‖L‖ * ‖a‖ := by
    rw [hΓ]
    exact norm_mapForm_le L a
  have hΓg {y : E₄} (hy : y ∈ ball (0 : E₄) R) (a) : ‖Γ (g y) a‖ = ‖a‖ := by
    rw [hΓ]
    exact norm_mapForm_of_isometry (hgi y hy) a
  simp only [← hΓ] at hvf
  -- the section in the new gauge, cut off outside the ball
  let χ : ContDiffBump (0 : E₄) := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hχR : closedBall (0 : E₄) χ.rOut ⊆ ball 0 R :=
    closedBall_subset_ball (show (r + R) / 2 < R by linarith)
  have hg1 : ContDiffOn ℝ 1 g (ball 0 R) := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hw0 : ContDiffOn ℝ 1 (fun y => Γ (g y) (v y)) (ball 0 R) :=
    Γ.isBoundedBilinearMap.contDiff.comp_contDiffOn (hg1.prodMk hv)
  let w : E₄ → PiLp 2 fun _ : Fin 4 => V := fun y => χ y • Γ (g y) (v y)
  have hwc : ContDiff ℝ 1 w := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · rw [χ.tsupport_eq] at hy
      exact χ.contDiffAt.smul (hw0.contDiffAt (isOpen_ball.mem_nhds (hχR hy)))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      show χ z • Γ (g z) (v z) = 0
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hwv {y : E₄} (hy : y ∈ ball (0 : E₄) r) : w =ᶠ[𝓝 y] fun y => Γ (g y) (v y) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    show χ z • Γ (g z) (v z) = _
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  have hwn {y : E₄} (hy : y ∈ ball (0 : E₄) r) : ‖w y‖ = ‖v y‖ := by
    rw [(hwv hy).eq_of_nhds, hΓg (ball_subset_ball hrR.le hy)]
  have hXc {y : E₄} (hy : y ∈ ball (0 : E₄) r) (j : Fin 4) : ‖X j y‖ ≤ c⁻¹ := by
    have h1 := hX.norm_sum_le y hy (EuclideanSpace.single j 1)
    have h2 : ∑ i, (EuclideanSpace.single j (1 : ℝ) : E₄) i • X i y = X j y := by
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
    rwa [h2, PiLp.norm_single, norm_one, mul_one] at h1
  -- the equation in the new gauge
  have hwD (y : E₄) (hy : y ∈ ball (0 : E₄) r) :
      ‖∑ j, valueSymbol V j (fderiv ℝ w y (X j y))‖ ≤ f + 64 * c⁻¹ * (r * K * m) := by
    have hyR := ball_subset_ball hrR.le hy
    have h1 : HasFDerivAt v (fderiv ℝ v y) y :=
      ((hv.differentiableOn one_ne_zero y hyR).differentiableAt
        (isOpen_ball.mem_nhds hyR)).hasFDerivAt
    have h2 : HasFDerivAt g (fderiv ℝ g y) y :=
      ((hg.differentiableOn (by simp) y hyR).differentiableAt
        (isOpen_ball.mem_nhds hyR)).hasFDerivAt
    have h3 (z : E₄) : fderiv ℝ w y z = Γ (fderiv ℝ g y z - g y * A y z) (v y) +
        Γ (g y) (fderiv ℝ v y z + Γ (A y z) (v y)) := by
      rw [(hwv hy).fderiv_eq, ((Γ.hasFDerivAt.comp y h2).clm_apply h1).fderiv]
      simp only [hΓmul, map_sub, map_add, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
        ContinuousLinearMap.flip_apply]
      abel
    have h4 : ∑ j, valueSymbol V j (fderiv ℝ w y (X j y)) =
        ∑ j, valueSymbol V j (Γ (fderiv ℝ g y (X j y) - g y * A y (X j y)) (v y)) +
          Γ (g y) (∑ j, valueSymbol V j (fderiv ℝ v y (X j y) + Γ (A y (X j y)) (v y))) := by
      simp only [h3, map_add (valueSymbol V _), Finset.sum_add_distrib, map_sum, hΓγ, map_add]
    rw [h4, add_comm f]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ?_)
    · have h5 (j : Fin 4) : ‖valueSymbol V j (Γ (fderiv ℝ g y (X j y) - g y * A y (X j y)) (v y))‖ ≤
          16 * K * r * c⁻¹ * m := by
        rw [hγ.norm_map]
        refine (hΓle _ _).trans (mul_le_mul ((hgA y hy _).trans ?_) (hvm y hy)
          (norm_nonneg _) (by positivity))
        have := (mem_ball_zero_iff.1 hy).le
        have := hXc hy j
        gcongr
      exact (Finset.sum_le_sum fun j _ => h5 j).trans_eq (by simp; ring)
    · rw [hΓg hyR]
      exact hvf y hy
  have key := hC X w 0 r hr hr1 hX.contDiff hwc (fun j y hy => hX.norm_fderiv_le j y hy)
    (fun y => ⟨hX.le_norm_sum 0 hrb y, hX.norm_sum_le 0 hrb y⟩) m (f + 64 * c⁻¹ * (r * K * m)) hm0
    (by positivity) (fun y hy => (hwn hy).trans_le (hvm y hy)) hwD
  rw [hwn hrb, setIntegral_congr_fun measurableSet_ball fun y hy => hwn hy] at key
  refine key.trans ?_
  have hJ : 0 ≤ (r ^ 4)⁻¹ * ∫ y in ball (0 : E₄) r, ‖v y‖ := by positivity
  have h6 : 0 ≤ r * (f + m) := by positivity
  have h7 : 0 ≤ r ^ 2 * K * m := by positivity
  refine (mul_le_mul_of_nonneg_left ?_ hC0.le).trans_eq (mul_assoc _ _ _).symm
  have h8 : 0 < c⁻¹ := inv_pos.2 hc
  nlinarith [mul_nonneg h8.le hJ, mul_nonneg h8.le h6]

end FurtherProofs.InstantonKnot
