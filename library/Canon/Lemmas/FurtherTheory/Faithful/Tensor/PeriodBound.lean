/-
Bounds for twisted holomorphic forms and their periods.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliFamily
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.MeanValue
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AffineFamily
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.PairingFormula

/-!
# Bounds for the periods of twisted forms

The periods of a twisted holomorphic form over a marked surface are bounded by the norm of the form,
with one bound for all representations and all markings near a given one.

## Main results

* `FurtherTheory.Faithful.IsCutoff.norm_sq_le`: the values of a form.
* `FurtherTheory.Faithful.exists_norm_harmonicPeriod_le`: its periods.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge MeasureTheory Set Filter
open Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

section Cutoff

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {B : Set ℂ} {S : Finset Γ}

/-- The products of continuous functions with a cut-off are integrable. -/
theorem IsCutoff.integrable_mul (hχ : IsCutoff ι χ) {F : ℂ → ℝ}
    (hF : ContinuousOn F upperHalfPlaneSet) : Integrable fun z => χ z * F z :=
  Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
    (hχ.contDiff.continuous.continuousOn.mul hF) isOpen_upperHalfPlaneSet
    ((tsupport_mul_subset_left (f := χ)).trans hχ.tsupport_subset)) hχ.hasCompactSupport.mul_right

/-- The integral of an invariant density over a small set is at most a multiple of its integral over
the surface. -/
theorem IsCutoff.setIntegral_le (hχ : IsCutoff ι χ) (hB : MeasurableSet B)
    (hBU : B ⊆ upperHalfPlaneSet) (hS : ∀ z ∈ B, ∀ γ, moebius (ι γ) z ∈ tsupport χ → γ ∈ S)
    {F : ℂ → ℝ} (hF : ContinuousOn F upperHalfPlaneSet) (hF0 : ∀ z, 0 ≤ F z) (hFγ : ∀ γ,
      ∀ z ∈ upperHalfPlaneSet, ‖deriv (moebius (ι γ)) z‖ ^ 2 * F (moebius (ι γ) z) = F z) :
    ∫ z in B, F z ≤ S.card * ∫ z, χ z * F z := by
  have hi := hχ.integrable_mul hF
  have hγ := fun γ => integrableOn_comp_moebius (ι γ) hi.integrableOn
  have h1 : ∀ z ∈ B, F z = ∑ γ ∈ S, ‖deriv (moebius (ι γ)) z‖ ^ 2 •
      (χ (moebius (ι γ) z) * F (moebius (ι γ) z)) := fun z hz => by
    have e := hχ.periodize_eq z (hBU hz)
    rw [periodize, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ =>
      hS z hz γ (subset_tsupport _ fun hn => hγ (by simp [hn]))] at e
    have e' : ∑ γ ∈ S, χ (moebius (ι γ) z) = 1 := by exact_mod_cast e
    rw [← one_mul (F z), ← e', Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [smul_eq_mul, mul_left_comm, hFγ γ z (hBU hz)]
  rw [setIntegral_congr_fun hB h1, integral_finsetSum _ fun γ _ => (hγ γ).mono_set hBU,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun γ _ => ?_
  refine (setIntegral_mono_set (hγ γ) (Eventually.of_forall fun z => ?_)
    (Eventually.of_forall hBU)).trans ?_
  · exact smul_nonneg (sq_nonneg _) (mul_nonneg (hχ.nonneg _) (hF0 _))
  · rw [setIntegral_comp_moebius (ι γ) fun z => χ z * F z]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm), zero_mul]).le

/-- The square of an equivariant holomorphic form at a point is at most a multiple of its integral
over the surface. -/
theorem IsCutoff.norm_sq_le {J : Type*} [Fintype J]
    {R : Γ →* (EuclideanSpace ℂ J ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)} (hχ : IsCutoff ι χ) {z : ℂ} {r : ℝ}
    (hB : closedBall z r ⊆ upperHalfPlaneSet)
    (hS : ∀ w ∈ ball z r, ∀ γ, moebius (ι γ) w ∈ tsupport χ → γ ∈ S) {F : ℂ → EuclideanSpace ℂ J}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hFγ : IsEquivariantForm ι R F) :
    volume.real (ball z r) * ‖F z‖ ^ 2 ≤ S.card * ∫ z, χ z * ‖F z‖ ^ 2 := by
  have h1 := hχ.setIntegral_le measurableSet_ball (ball_subset_closedBall.trans hB) hS
    (F := fun z => ‖F z‖ ^ 2) (hF.continuousOn.norm.pow 2) (fun z => sq_nonneg _) fun γ z hz => by
      rw [← mul_pow, ← norm_smul, hFγ γ z hz, LinearIsometryEquiv.norm_map]
  refine le_trans ?_ h1
  have hi : ∀ j, IntegrableOn (fun w => ‖F w j‖ ^ 2) (ball z r) := fun j =>
    (((differentiableOn_euclidean.1 hF j).continuousOn.mono hB).norm.pow 2).integrableOn_compact
      (isCompact_closedBall z r) |>.mono_set ball_subset_closedBall
  simp only [EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum _ fun j _ => hi j, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => measureReal_ball_mul_norm_sq_le volume
    isOpen_upperHalfPlaneSet hB (differentiableOn_euclidean.1 hF j)

end Cutoff

variable {g n : ℕ} {d : ZMod n} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}

/-- A compact convex set in the half-plane with all images of the point `√-1` under the marked
generators, for all markings near a given one. -/
theorem exists_convex_moebius {y₀ : T}
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun y => (markedGenerator (h y) x).1 i j) y₀) :
    ∃ K : Set ℂ, IsCompact K ∧ Convex ℝ K ∧ K ⊆ upperHalfPlaneSet ∧ I ∈ K ∧
      ∀ᶠ y in 𝓝 y₀, ∀ x, moebius (markedGenerator (h y) x) I ∈ K := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  set A : Set ℂ := insert I (range fun x => moebius (markedGenerator (h y₀) x) I)
  have hA : A ⊆ upperHalfPlaneSet :=
    insert_subset hI (range_subset_iff.2 fun x => moebius_mem _ hI)
  have hAc : IsCompact (convexHull ℝ A) := ((finite_range _).insert I).isCompact_convexHull ℝ
  obtain ⟨r, hr, hrU⟩ := hAc.exists_cthickening_subset_open isOpen_upperHalfPlaneSet
    (convexHull_min hA (convex_halfSpace_im_gt 0))
  refine ⟨cthickening r (convexHull ℝ A), hAc.cthickening, (convex_convexHull ℝ A).cthickening r,
    hrU, self_subset_cthickening _ (subset_convexHull ℝ A (mem_insert I _)),
    eventually_all.2 fun x => ?_⟩
  have h1 : ContinuousAt (fun y => moebius (markedGenerator (h y) x) I) y₀ :=
    ((contDiffAt_moebius_param (hs x) hI).1.continuousAt).comp (f := fun y => (y, I)) (by fun_prop)
  filter_upwards [h1.eventually (closedBall_mem_nhds _ hr)] with y hy
  exact closedBall_subset_cthickening (subset_convexHull ℝ A (mem_insert_of_mem I ⟨x, rfl⟩)) r hy

/-- The adjoint of a matrix has the same norm as a vector. -/
theorem norm_toVec_star (A : Matrix (Fin n) (Fin n) ℂ) : ‖toVec (star A)‖ = ‖toVec A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (ofReal_injective ?_)
  rw [norm_toVec_sq, norm_toVec_sq, star_star, Matrix.trace_mul_comm]

/-- The square of the norm of a form. -/
theorem formInner_self (χ : ℂ → ℝ) (f : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    formInner χ f f = ((∫ z, χ z * ‖toVec (f z)‖ ^ 2 : ℝ) : ℂ) := by
  rw [formInner_eq_integral, ← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp [inner_self_eq_norm_sq_to_K])

/-- **The periods of a twisted holomorphic form** are bounded by the norm of the form, with one
bound for all representations and all markings near a given one. -/
theorem exists_norm_harmonicPeriod_le (hg : 2 ≤ g) (hh : ∀ y, IsTeichmullerPoint (h y))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j) (y₀ : T) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 y₀, ∀ χ, IsCutoff (markingHom (h y)) χ → ∀ (ρ : IrreducibleRep g n d) f
      (hf : IsAdjointDifferential (h y) ρ f) (x : Fin g × Fin 2),
        ‖toVec (harmonicPeriod (h y) (hh y) hf (PresentedGroup.of (some x)))‖ ^ 2 ≤
          C * (formInner χ f f).re := by
  let ι : T → RelatorGroup g →* SL(2, ℝ) := fun y => markingHom (h y)
  have hι : ∀ y γ i j, ContDiffAt ℝ ∞ (fun y => (ι y γ).1 i j) y := fun y =>
    contDiffAt_markingHom hg hh fun x i j => (hs x i j).contDiffAt
  have hp : ∀ y, IsProperCocompact (ι y) := fun y => isProperCocompact_markingHom hg (hh y)
  obtain ⟨K, hK, hKc, hKU, hIK, hKx⟩ := exists_convex_moebius (y₀ := y₀)
    fun x i j => (hs x i j).contDiffAt
  obtain ⟨U', L, χ', hU', hy₀, -, hL, hLU, -, hχ'⟩ := exists_cutoffFamily (ι := ι) isOpen_univ
    (fun y _ => hp y) (fun y _ => hι y) (mem_univ y₀)
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open isOpen_upperHalfPlaneSet hKU
  obtain ⟨S, hS⟩ := exists_finset_moebius (hp y₀) (fun γ i j => (hι y₀ γ i j).continuousAt)
    hK.cthickening hrU hL hLU
  refine ⟨(2 * diam K) ^ 2 * (S.card / volume.real (ball (0 : ℂ) r)), ?_⟩
  filter_upwards [hKx, hS, hU'.mem_nhds hy₀] with y h1 h2 h3 χ hχ ρ f hf x
  obtain ⟨P, hP, hP0, -, hPd, hPe⟩ := exists_skewPrimitive (hh y) hf
  have hfd : DifferentiableOn ℂ (fun z => toVec (f z)) upperHalfPlaneSet :=
    (toVecCLM n).differentiable.comp_differentiableOn (differentiableOn_of_isAdjointDifferential hf)
  have hfe : IsEquivariantForm (ι y) (adjointRep ρ) fun z => toVec (f z) :=
    toVec_smul_moebius (markingHom_of hg (hh y)) hf
  have hnorm : (formInner χ f f).re = ∫ z, χ' y z * ‖toVec (f z)‖ ^ 2 := by
    rw [formInner_congr_cutoff (markingHom_of hg (hh y)) (hp y) hχ (hχ' y h3).1 hf hf,
      formInner_self, ofReal_re]
  set v := volume.real (ball (0 : ℂ) r)
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  have hN : 0 ≤ S.card / v * (formInner χ f f).re := mul_nonneg (by positivity) (by
    rw [hnorm]
    exact integral_nonneg fun z => mul_nonneg ((hχ' y h3).1.nonneg z) (sq_nonneg _))
  set M := √(S.card / v * (formInner χ f f).re)
  have hM : ∀ z ∈ K, ‖toVec (f z)‖ ≤ M := fun z hz => by
    have hb := closedBall_subset_cthickening hz r
    have e := (hχ' y h3).1.norm_sq_le (hb.trans hrU) (S := S) (fun w hw γ hγ =>
      h2 w (hb (ball_subset_closedBall hw)) γ ((hχ' y h3).2 hγ)) hfd hfe
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hnorm, Measure.addHaar_real_ball_center] at e
    rw [div_mul_eq_mul_div, le_div_iff₀ hv]
    linarith
  have hPx : toVec (harmonicPeriod (h y) (hh y) hf (PresentedGroup.of (some x))) =
      P (moebius (markedGenerator (h y) x) I) - P I := by
    rw [hPe x I (hKU hIK), hP0, map_zero, add_zero, sub_zero]
  have h4 : ‖P (moebius (markedGenerator (h y) x) I) - P I‖ ≤
      2 * M * ‖moebius (markedGenerator (h y) x) I - I‖ :=
    hKc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => differentiableAt_of_contDiffOn hP (hKU hz)) (fun z hz => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        rw [fderiv_apply_eq_dz, (hPd z (hKU hz)).1, (hPd z (hKU hz)).2]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_neg, norm_toVec_star, RCLike.norm_conj]
        nlinarith [hM z hz, norm_nonneg v]) hIK (h1 x)
  rw [hPx]
  have h5 : ‖moebius (markedGenerator (h y) x) I - I‖ ≤ diam K := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem hK.isBounded (h1 x) hIK
  have h6 : ‖P (moebius (markedGenerator (h y) x) I) - P I‖ ≤ 2 * diam K * M :=
    h4.trans (by nlinarith [Real.sqrt_nonneg (S.card / v * (formInner χ f f).re)])
  refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hN, mul_assoc]

end FurtherTheory.Faithful

end
