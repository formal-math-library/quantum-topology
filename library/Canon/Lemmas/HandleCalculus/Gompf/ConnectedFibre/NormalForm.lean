/-
The normal form of a map along a chord of its zero set.
-/
import Canon.Lemmas.HandleCalculus.Gompf.ConnectedFibre.Frame
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic
import Canon.Lemmas.TopologicalFour.Immersion.GermAlongArc
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Normal form along a chord

Let `f` be a smooth map on `ℝ × (ℝᵏ × V)` which vanishes at the ends of the chord `[-1, 1] × 0` and
nowhere else on it, is a submersion at the ends, and whose kernel there does not contain the chord.
In suitable coordinates along the chord, and after a linear change of the values that depends on the
point, `f` is near both ends the map `(u, t, v) ↦ (1 - u ^ 2, v)`.

## Main results

* `HandleCalculus.Gompf.exists_end_coordinates`: the coordinates at one end.
* `HandleCalculus.Gompf.exists_normalForm`: the coordinates along the chord.
-/

open Set Metric Function Filter Module
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus.Gompf

variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A linear map onto `V` is the second component of a linear map of positive determinant. -/
theorem exists_det_prod_pos (hk : k ≠ 0) {L : EuclideanSpace ℝ (Fin k) × V →L[ℝ] V}
    (hL : Surjective L) : ∃ τ : EuclideanSpace ℝ (Fin k) × V →L[ℝ] EuclideanSpace ℝ (Fin k),
      0 < LinearMap.det (τ.prod L : EuclideanSpace ℝ (Fin k) × V →ₗ[ℝ]
        EuclideanSpace ℝ (Fin k) × V) := by
  obtain ⟨π, T, hT⟩ := Manifold.exists_continuousLinearEquiv_prod_of_surjective (n := k)
    (by rw [finrank_prod, finrank_euclideanSpace_fin]) hL
  have hne : LinearMap.det (π.prod L : EuclideanSpace ℝ (Fin k) × V →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × V) ≠ 0 := by
    rw [← hT]
    exact T.toLinearEquiv.isUnit_det'.ne_zero
  rcases hne.lt_or_gt with h | h
  · obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
    let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
    let ρ := (ℝ ∙ e)ᗮ.reflection
    have hρ : LinearMap.det (ρ.toLinearMap) = -1 := by
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton,
        pow_one]
      simp [e]
    refine ⟨(ρ.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin k) →L[ℝ] _).comp π, ?_⟩
    have h1 : ((((ρ.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin k) →L[ℝ] _).comp π).prod L :
        EuclideanSpace ℝ (Fin k) × V →L[ℝ] EuclideanSpace ℝ (Fin k) × V) :
        EuclideanSpace ℝ (Fin k) × V →ₗ[ℝ] EuclideanSpace ℝ (Fin k) × V) =
        (ρ.toLinearMap.prodMap LinearMap.id) ∘ₗ (π.prod L : EuclideanSpace ℝ (Fin k) × V →ₗ[ℝ]
          EuclideanSpace ℝ (Fin k) × V) := rfl
    rw [h1, LinearMap.det_comp, LinearMap.det_prodMap, hρ, LinearMap.det_id]
    linarith
  · exact ⟨π, h⟩

/-- **Coordinates at an end of the chord.** -/
theorem exists_end_coordinates (hk : k ≠ 0) {ε : ℝ} (hε : ε ^ 2 = 1)
    {m : ℝ × (EuclideanSpace ℝ (Fin k) × V) → ℝ × V} (hm : ContDiff ℝ ∞ m)
    (hm0 : ∀ᶠ u in 𝓝 ε, m (u, 0) = (1 - u ^ 2, 0)) (hs : Surjective (fderiv ℝ m (ε, 0))) :
    ∃ R : ℝ × (EuclideanSpace ℝ (Fin k) × V) → ℝ × (EuclideanSpace ℝ (Fin k) × V),
      (∀ᶠ z in 𝓝 (ε, 0), ContDiffAt ℝ ∞ R z) ∧ (∀ᶠ u in 𝓝 ε, R (u, 0) = (u, 0)) ∧
      0 < LinearMap.det (fderiv ℝ R (ε, 0) : ℝ × (EuclideanSpace ℝ (Fin k) × V) →ₗ[ℝ]
        ℝ × (EuclideanSpace ℝ (Fin k) × V)) ∧
      ∀ᶠ w in 𝓝 (ε, 0), m (R w) = (1 - w.1 ^ 2, w.2.2) := by
  set D := fderiv ℝ m (ε, 0)
  have hD : HasFDerivAt m D (ε, 0) := (hm.differentiable (by simp) _).hasFDerivAt
  -- the kernel of the second component of the differential
  have hD1 : (D (1, 0)).2 = 0 := by
    have h1 : HasDerivAt (fun u : ℝ => m (u, 0)) (D (1, 0)) ε :=
      hD.comp_hasDerivAt ε ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε 0))
    have h2 : HasDerivAt (fun u : ℝ => ((1 - u ^ 2, 0) : ℝ × V)) (-(2 * ε), 0) ε := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const ε 0)
      simpa using ((hasDerivAt_pow 2 ε).const_sub 1)
    rw [(h1.congr_of_eventuallyEq (hm0.mono fun _ h => h.symm)).unique h2]
  let L : EuclideanSpace ℝ (Fin k) × V →L[ℝ] V :=
    (ContinuousLinearMap.snd ℝ ℝ V).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ _))
  have hL : Surjective L := fun v => by
    obtain ⟨w, hw⟩ := hs (0, v)
    refine ⟨w.2, ?_⟩
    have hw' : w = w.1 • ((1, 0) : ℝ × (EuclideanSpace ℝ (Fin k) × V)) + (0, w.2) := by simp
    have h1 : (D w).2 = v := congrArg Prod.snd hw
    rw [hw', map_add, map_smul, Prod.snd_add, Prod.smul_snd, hD1, smul_zero, zero_add] at h1
    exact h1
  obtain ⟨τ, hτ⟩ := exists_det_prod_pos hk hL
  -- the coordinates
  let F : ℝ × (EuclideanSpace ℝ (Fin k) × V) → ℝ × (EuclideanSpace ℝ (Fin k) × V) :=
    fun w => (ε * √(1 - (m w).1), (τ w.2, (m w).2))
  let U : Set (ℝ × (EuclideanSpace ℝ (Fin k) × V)) := {w | (m w).1 < 1}
  have hU : IsOpen U := isOpen_lt (continuous_fst.comp hm.continuous) continuous_const
  have hεm : m (ε, 0) = 0 := by
    rw [hm0.self_of_nhds, hε, sub_self]
    rfl
  have hεU : (ε, 0) ∈ U := by
    show (m (ε, 0)).1 < 1
    rw [hεm]
    exact one_pos
  have hF : ContDiffOn ℝ ∞ F U := fun w hw => by
    have h1 : ContDiffAt ℝ ∞ (fun w => 1 - (m w).1) w :=
      contDiffAt_const.sub (contDiff_fst.comp hm).contDiffAt
    exact ((contDiffAt_const.mul (h1.sqrt (sub_pos.2 hw).ne')).prodMk
      ((τ.contDiff.comp contDiff_snd).contDiffAt.prodMk
        (contDiff_snd.comp hm).contDiffAt)).contDiffWithinAt
  have hfix : ∀ᶠ u in 𝓝 ε, F (u, 0) = (u, 0) := by
    have hpos : ∀ᶠ u in 𝓝 ε, 0 < ε * u :=
      (continuous_const.mul continuous_id).continuousAt.eventually_const_lt (by
        show 0 < ε * ε
        nlinarith)
    filter_upwards [hm0, hpos] with u hu hup
    have h1 : √(u ^ 2) = ε * u := by
      rw [show u ^ 2 = (ε * u) ^ 2 by rw [mul_pow, hε, one_mul], Real.sqrt_sq hup.le]
    simp only [F, hu, sub_sub_cancel, h1, map_zero]
    refine Prod.ext ?_ rfl
    show ε * (ε * u) = u
    rw [← mul_assoc, ← pow_two, hε, one_mul]
  have hFd : DifferentiableAt ℝ F (ε, 0) :=
    ((hF _ hεU).contDiffAt (hU.mem_nhds hεU)).differentiableAt (by simp)
  have hdet : 0 < LinearMap.det (fderiv ℝ F (ε, 0) : ℝ × (EuclideanSpace ℝ (Fin k) × V) →ₗ[ℝ]
      ℝ × (EuclideanSpace ℝ (Fin k) × V)) := by
    rw [← TopologicalFour.det_fibreDeriv hFd hfix]
    have h1 : HasFDerivAt (fun w => (F w).2)
        ((τ.comp (ContinuousLinearMap.snd ℝ ℝ _)).prod ((ContinuousLinearMap.snd ℝ ℝ V).comp D))
        (ε, 0) :=
      (τ.hasFDerivAt.comp _ hasFDerivAt_snd).prodMk (hasFDerivAt_snd.comp _ hD)
    have h2 : TopologicalFour.fibreDeriv F ε = τ.prod L := by
      have h3 := hFd.hasFDerivAt.snd.unique h1
      exact ContinuousLinearMap.ext fun q => congr($h3 (0, q))
    rwa [h2]
  let A := (LinearMap.equivOfDetNeZero _ hdet.ne').toContinuousLinearEquiv
  have hA : HasFDerivAt F (A : ℝ × (EuclideanSpace ℝ (Fin k) × V) →L[ℝ]
      ℝ × (EuclideanSpace ℝ (Fin k) × V)) (ε, 0) := hFd.hasFDerivAt
  obtain ⟨Γ, hΓ, hΓU, hΓF, -, hΓs⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hU hεU hF hA
  have hΓε : Γ (ε, 0) = (ε, 0) := (hΓF _).trans hfix.self_of_nhds
  have hεt : (ε, 0) ∈ Γ.target := hΓε ▸ Γ.map_source hΓ
  have hΓA : HasFDerivAt Γ (A : ℝ × (EuclideanSpace ℝ (Fin k) × V) →L[ℝ]
      ℝ × (EuclideanSpace ℝ (Fin k) × V)) (Γ.symm (ε, 0)) := by
    rw [← hΓε, Γ.left_inv hΓ]
    exact hA.congr_of_eventuallyEq (Eventually.of_forall hΓF)
  refine ⟨Γ.symm, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Γ.open_target.mem_nhds hεt] with z hz
    exact (hΓs z hz).contDiffAt (Γ.open_target.mem_nhds hz)
  · have hc : ContinuousAt (fun u : ℝ => ((u, 0) : ℝ × (EuclideanSpace ℝ (Fin k) × V))) ε := by
      fun_prop
    filter_upwards [hfix, hc.eventually_mem (Γ.open_source.mem_nhds hΓ)] with u hu hus
    rw [← hu, ← hΓF, Γ.left_inv hus, hΓF, hu]
  · rw [(Γ.hasFDerivAt_symm hεt hΓA).fderiv]
    have h1 := A.toLinearEquiv.det_symm_mul_det
    have h2 : 0 < LinearMap.det (A.toLinearEquiv : ℝ × (EuclideanSpace ℝ (Fin k) × V) →ₗ[ℝ]
      ℝ × (EuclideanSpace ℝ (Fin k) × V)) := hdet
    exact pos_of_mul_pos_left (h1.symm ▸ one_pos) h2.le
  · filter_upwards [Γ.open_target.mem_nhds hεt] with w hw
    have h1 : F (Γ.symm w) = w := by rw [← hΓF, Γ.right_inv hw]
    have h2 : (m (Γ.symm w)).1 < 1 := hΓU (Γ.map_target hw)
    refine Prod.ext ?_ (congrArg (fun w => w.2.2) h1)
    have h3 : w.1 = ε * √(1 - (m (Γ.symm w)).1) := (congrArg Prod.fst h1).symm
    show _ = 1 - w.1 ^ 2
    rw [h3, mul_pow, hε, one_mul, Real.sq_sqrt (sub_nonneg.2 h2.le), sub_sub_cancel]

/-- **The normal form along a chord.** -/
theorem exists_normalForm (hk : k ≠ 0) {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (hG : finrank ℝ G = finrank ℝ V + 1)
    {f : ℝ × (EuclideanSpace ℝ (Fin k) × V) → G} (hf : ContDiff ℝ ∞ f)
    (hmid : ∀ u ∈ Ioo (-1 : ℝ) 1, f (u, 0) ≠ 0) (h0 : ∀ ε : ℝ, ε ^ 2 = 1 → f (ε, 0) = 0)
    (hs : ∀ ε : ℝ, ε ^ 2 = 1 → Surjective (fderiv ℝ f (ε, 0)))
    (ht : ∀ ε : ℝ, ε ^ 2 = 1 → fderiv ℝ f (ε, 0) (1, 0) ≠ 0) :
    ∃ (R : ℝ × (EuclideanSpace ℝ (Fin k) × V) → ℝ × (EuclideanSpace ℝ (Fin k) × V))
      (A : ℝ × (EuclideanSpace ℝ (Fin k) × V) → (ℝ × V) ≃L[ℝ] G)
      (q : ℝ × (EuclideanSpace ℝ (Fin k) × V) → ℝ × V),
      ContDiff ℝ ∞ R ∧ (∀ u, R (u, 0) = (u, 0)) ∧ (∀ u, Bijective (fderiv ℝ R (u, 0))) ∧
      ContDiff ℝ ∞ (fun w => (A w : ℝ × V →L[ℝ] G)) ∧ ContDiff ℝ ∞ q ∧
      (∀ w, f (R w) = A w (q w)) ∧
      (∀ ε : ℝ, ε ^ 2 = 1 → ∀ᶠ w in 𝓝 (ε, 0), q w = (1 - w.1 ^ 2, w.2.2)) ∧
      ∃ δ > 0, ∀ u, |u| < 1 + δ → q (u, 0) = (1 - u ^ 2, 0) := by
  have hp : ContDiff ℝ ∞ fun u : ℝ => f (u, 0) := hf.comp (contDiff_prodMk_left 0)
  -- division by `1 - u ^ 2`
  obtain ⟨d, hd, hfd⟩ : ∃ d : ℝ → G, ContDiff ℝ ∞ d ∧ ∀ u, f (u, 0) = (1 - u ^ 2) • d u := by
    obtain ⟨q, hq, hfq⟩ := exists_eq_smul hp (h0 (-1) (by norm_num))
    have hq1 : q 1 = 0 := by
      have h1 := hfq 1
      rw [h0 1 (one_pow 2)] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left (by norm_num)
    obtain ⟨r, hr, hqr⟩ := exists_eq_smul hq hq1
    refine ⟨fun u => -r u, hr.neg, fun u => ?_⟩
    rw [hfq, hqr, smul_smul, smul_neg, ← neg_smul]
    congr 1
    ring
  have hd0 : ∀ u ∈ Icc (-1 : ℝ) 1, d u ≠ 0 := fun u hu hdu => by
    by_cases hu1 : u ^ 2 = 1
    · refine ht u hu1 ?_
      have h1 : HasDerivAt (fun u : ℝ => f (u, 0)) (fderiv ℝ f (u, 0) (1, 0)) u :=
        (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id u).prodMk (hasDerivAt_const u 0))
      have h2 := ((hasDerivAt_pow 2 u).const_sub 1).smul (hd.differentiable (by simp) u).hasDerivAt
      rw [hdu, hu1, sub_self, smul_zero, zero_smul, add_zero] at h2
      exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall hfd))
    · refine hmid u ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩ (by rw [hfd, hdu, smul_zero])
      · rintro rfl
        norm_num at hu1
      · rintro rfl
        norm_num at hu1
  obtain ⟨g, hg, δ, hδ, hgd⟩ := exists_frame hd hd0
  -- the frames
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : (ℝ × V) ≃L[ℝ] G, A₀ (1, 0) = d 0 := by
    let e : (ℝ × V) ≃L[ℝ] G := ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_self, hG, add_comm])
    obtain ⟨B, hB⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      (x := e (1, 0)) (y := d 0) (by simp) (hd0 0 (by norm_num))
    exact ⟨e.trans B, hB⟩
  let A' : ℝ → (ℝ × V) ≃L[ℝ] G := fun u => A₀.trans (g u)
  have hA' : ContDiff ℝ ∞ fun u => (A' u : ℝ × V →L[ℝ] G) :=
    hg.clm_comp (contDiff_const (c := (A₀ : ℝ × V →L[ℝ] G)))
  have hA's : ContDiff ℝ ∞ fun u => ((A' u).symm : G →L[ℝ] ℝ × V) := by
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    have h1 := (contDiffAt_map_inverse (n := ∞) (A' u)).comp u hA'.contDiffAt
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    exact (ContinuousLinearMap.inverse_equiv (A' x)).symm
  let m : ℝ × (EuclideanSpace ℝ (Fin k) × V) → ℝ × V := fun w => (A' w.1).symm (f w)
  have hm : ContDiff ℝ ∞ m := (hA's.comp contDiff_fst).clm_apply hf
  have hm0 : ∀ u : ℝ, |u| < 1 + δ → m (u, 0) = (1 - u ^ 2, 0) := fun u hu => by
    refine (A' u).symm_apply_eq.2 ?_
    have h1 : ((1 - u ^ 2, 0) : ℝ × V) = (1 - u ^ 2) • (1, 0) := by simp
    rw [hfd, h1, map_smul]
    exact congrArg _ ((hgd u hu).symm.trans (congrArg (g u) hA₀.symm))
  have hm0' : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ᶠ u in 𝓝 ε, m (u, 0) = (1 - u ^ 2, 0) := fun ε hε => by
    have h1 : |ε| < 1 + δ := by
      rw [(sq_eq_sq_iff_abs_eq_abs ε 1).1 (by rw [hε, one_pow]), abs_one]
      linarith
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const h1] with u hu
    exact hm0 u hu
  have hms : ∀ ε : ℝ, ε ^ 2 = 1 → Surjective (fderiv ℝ m (ε, 0)) := fun ε hε => by
    have h1 := ((hA's.comp contDiff_fst).differentiable (by simp)
      (ε, (0 : EuclideanSpace ℝ (Fin k) × V))).hasFDerivAt.clm_apply
        (hf.differentiable (by simp) (ε, 0)).hasFDerivAt
    rw [h0 ε hε, map_zero, add_zero] at h1
    have h2 : fderiv ℝ m (ε, 0) = ((A' ε).symm : G →L[ℝ] ℝ × V).comp (fderiv ℝ f (ε, 0)) :=
      h1.fderiv
    rw [h2]
    exact (A' ε).symm.surjective.comp (hs ε hε)
  obtain ⟨R₀, hR₀, hf₀, hp₀, hn₀⟩ := exists_end_coordinates hk (ε := -1) (by norm_num) hm
    (hm0' _ (by norm_num)) (hms _ (by norm_num))
  obtain ⟨R₁, hR₁, hf₁, hp₁, hn₁⟩ := exists_end_coordinates hk (ε := 1) (by norm_num) hm
    (hm0' _ (by norm_num)) (hms _ (by norm_num))
  obtain ⟨R, hR, hfix, hbij, he₀, he₁⟩ := TopologicalFour.exists_contDiff_germs_fixing_sheet
    (ContinuousLinearMap.id ℝ ℝ) (a₀ := -1) (a₁ := 1) rfl rfl hR₀ hf₀ hp₀ hR₁ hf₁ hp₁
  refine ⟨R, fun w => A' (R w).1, fun w => m (R w), hR, hfix, hbij,
    hA'.comp (contDiff_fst.comp hR), hm.comp hR, fun w => ?_, fun ε hε => ?_, δ, hδ, fun u hu => ?_⟩
  · exact ((A' (R w).1).apply_symm_apply _).symm
  · rcases mul_self_eq_one_iff.1 ((pow_two ε).symm.trans hε) with rfl | rfl
    · filter_upwards [he₁, hn₁] with w h1 h2
      rw [h1, h2]
    · filter_upwards [he₀, hn₀] with w h1 h2
      rw [h1, h2]
  · exact (congrArg m (hfix u)).trans (hm0 u hu)

end HandleCalculus.Gompf
