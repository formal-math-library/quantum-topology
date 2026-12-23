/-
Half disc coordinates on the region between two arcs of a surface.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Bridge.Proofs.RogerYang.Disc.PlaneChart
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.LensPlane
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TranslateDisc

/-!
# Half disc coordinates on the region between two arcs

The closed region between two arcs lies in a plane, in which band coordinates about the first
circle extend to coordinates of the whole plane, so that the first arc is a segment of the real
line.  The plane coordinates on such a region then are coordinates in the surface.

## Main results

* `FloerTheory.AbsoluteGrading.exists_plane_of_disc`: a smooth plane about a disc.
* `FloerTheory.AbsoluteGrading.exists_lens_coordinates`: the coordinates.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric FloerAnalysis HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A closed disc lies in a smooth plane. -/
theorem exists_plane_of_disc {d : ℕ} (hS : Surface.IsOfType S d 0 0) {k : ℂ → S}
    (hk : Canon.IsDiscMap k) :
    ∃ e : ℂ → S, Topology.IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e ∧
      (∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z)) ∧ k '' closedBall 0 1 ⊆ range e := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨T, D, -, -⟩ := MOV.exists_closedSurface_diffeomorph S hS
  have : SecondCountableTopology T.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) T.carrier
  have hDk : Canon.IsDiscMap (D ∘ k) :=
    ⟨D.continuous.comp_continuousOn hk.continuousOn, D.injective.comp_injOn hk.injOn⟩
  obtain ⟨e, he, hes, hei, hsub, -⟩ := hDk.exists_smooth_plane isOpen_univ (subset_univ _)
  refine ⟨D.symm ∘ e, D.symm.toHomeomorph.isOpenEmbedding.comp he, D.symm.contMDiff.comp hes,
    fun z => ?_, fun x hx => ?_⟩
  · have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.symm ∘ e) z) := by
      rw [mfderiv_comp z (D.symm.contMDiff.mdifferentiableAt (by simp))
        (hes.mdifferentiableAt (by simp))]
      exact (D.symm.mfderivToContinuousLinearEquiv (by simp) (e z)).injective.comp (hei z)
    let L : ℂ →ₗ[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.symm ∘ e) z).toLinearMap
    exact ⟨hinj, (L.injective_iff_surjective.1 hinj)⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨w, hw⟩ := hsub ⟨y, hy, rfl⟩
    exact ⟨w, by simp only [comp_apply] at hw ⊢; rw [hw, D.symm_apply_apply]⟩

omit [CompactSpace S] in
/-- Where it is defined, a left inverse of a plane immersed bijectively in the surface is
smooth. -/
theorem contMDiffAt_of_leftInverse {Φ : ℂ → S} (hΦ : Topology.IsOpenEmbedding Φ)
    (hΦs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ)
    (hΦb : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z)) {P : S → ℂ} (hP : ∀ z, P (Φ z) = z)
    {x : S} (hx : x ∈ range Φ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P x := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨z, rfl⟩ := hx
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hΦs y) (hΦb z)
  refine (hloc.localInverse_contMDiffOn.contMDiffAt
    (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)).congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_eventuallyEq_right, hΦ.isOpen_range.mem_nhds (mem_range_self z)]
    with y hy hy'
  conv_lhs => rw [← show Φ (hloc.localInverse y) = y from hy]
  exact hP _

omit [CompactSpace S] in
/-- The coordinates of a band over a segment extend to coordinates of a plane about the
segment. -/
theorem exists_straight_plane {G : ℝ × ℝ → S} (hG : IsBand G) {e : ℂ → S}
    (he : Topology.IsOpenEmbedding e) (hes : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (heb : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z)) {m l : ℝ} (hl : 0 < l) (hlπ : l < π)
    (hrange : ∀ s ∈ Icc (m - l) (m + l), G (s, 0) ∈ range e) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (Φ : ℂ → S) (L ε : ℝ), Topology.IsOpenEmbedding Φ ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ ∧ (∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z)) ∧
      range Φ = range e ∧ l < L ∧ 0 < ε ∧
      ∀ z : ℂ, ‖z‖ ≤ L → |σ * ε * z.im| < 1 ∧ Φ z = G (m + z.re, σ * ε * z.im) := by
  have := SmoothEmbedding.isManifold_real S
  have hsub : Icc (m - l) (m + l) ×ˢ ({0} : Set ℝ) ⊆ G ⁻¹' range e := by
    rintro ⟨s, t⟩ ⟨hs, rfl⟩
    exact hrange s hs
  obtain ⟨δ, hδ, hδs⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    (he.isOpen_range.preimage hG.contMDiff.continuous) hsub
  set η := min δ (π - l) / 2
  have hη : 0 < η := half_pos (lt_min hδ (sub_pos.2 hlπ))
  have hη1 : η < δ ∧ l + η < π := by
    have hm : 0 < min δ (π - l) := lt_min hδ (sub_pos.2 hlπ)
    constructor <;> simp only [η] <;> linarith [min_le_left δ (π - l), min_le_right δ (π - l)]
  set R₁ := l + η
  have hR₁ : 0 < R₁ := by positivity
  set ε := min η (1 / 2) / R₁
  have hε : 0 < ε := by positivity
  have hsmall : ∀ z : ℂ, ‖z‖ < R₁ → |σ * ε * z.im| < η ∧ |σ * ε * z.im| < 1 := fun z hz => by
    have h1 : |σ * ε * z.im| ≤ min η (1 / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hε, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp,
        one_mul, div_mul_eq_mul_div, div_le_iff₀ hR₁]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hz.le) (by positivity)
    have h2 : |σ * ε * z.im| < η ∨ z.im ≠ 0 := by
      rcases eq_or_ne z.im 0 with h | h
      exacts [Or.inl (by simpa [h] using hη), Or.inr h]
    refine ⟨?_, h1.trans_lt ((min_le_right η (1 / 2)).trans_lt (by norm_num))⟩
    rcases h2 with h | h
    · exact h
    · rw [abs_mul, abs_mul, abs_of_pos hε, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp,
        one_mul, div_mul_eq_mul_div, div_lt_iff₀ hR₁]
      exact (mul_lt_mul_of_pos_left ((Complex.abs_im_le_norm z).trans_lt hz)
          (by positivity)).trans_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hR₁.le)
  set aff : ℂ → ℝ × ℝ := fun z => (m + z.re, σ * ε * z.im)
  set K : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod ((σ * ε) • Complex.imCLM)
  have haffd : ∀ z, HasFDerivAt aff K z := fun z =>
    (Complex.reCLM.hasFDerivAt.const_add m).prodMk ((Complex.imCLM.hasFDerivAt).const_mul (σ * ε))
  have haffs : ContDiff ℝ ∞ aff :=
    (contDiff_const.add Complex.reCLM.contDiff).prodMk (contDiff_const.mul Complex.imCLM.contDiff)
  have hmem : ∀ z ∈ ball (0 : ℂ) R₁, G (aff z) ∈ range e := fun z hz => by
    have hz' := mem_ball_zero_iff.1 hz
    have hre := abs_le.1 (Complex.abs_re_le_norm z)
    refine hδs (mem_thickening_iff.2 ⟨(max (m - l) (min (m + l) (m + z.re)), 0), ⟨?_, rfl⟩, ?_⟩)
    · exact ⟨le_max_left _ _, max_le (le_add_of_le_of_nonneg (sub_le_self _ hl.le) hl.le)
        (min_le_left _ _)⟩
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      refine ⟨?_, (hsmall z hz').1.trans hη1.1⟩
      show |m + z.re - _| < δ
      rw [abs_lt]
      rcases max_cases (m - l) (min (m + l) (m + z.re)) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        rcases min_cases (m + l) (m + z.re) with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
        constructor <;> linarith [hη1.1, hre.1, hre.2]
  set E := he.toOpenPartialHomeomorph e
  have hEi : ∀ z, E.symm (e z) = z := fun z => he.toOpenPartialHomeomorph_left_inv
  set g₁ : ℂ → ℂ := fun z => E.symm (G (aff z))
  have heg : ∀ z ∈ ball (0 : ℂ) R₁, e (g₁ z) = G (aff z) := fun z hz => by
    obtain ⟨w, hw⟩ := hmem z hz
    simp only [g₁, ← hw, hEi]
  have hg₁ : ContDiffOn ℝ ∞ g₁ (ball 0 R₁) := fun z hz =>
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_leftInverse he hes heb hEi (hmem z hz)).comp z
      ((hG.contMDiff.comp haffs.contMDiff) z))).contDiffWithinAt
  have hinj : InjOn g₁ (ball 0 R₁) := fun z hz w hw h => by
    have hz' := mem_ball_zero_iff.1 hz
    have hw' := mem_ball_zero_iff.1 hw
    obtain ⟨him, k, hk⟩ := hG.injective _ _ (hsmall z hz').2 (hsmall w hw').2
      (((heg z hz).symm.trans (congrArg e h)).trans (heg w hw))
    have hre : |z.re - w.re| < 2 * π := (abs_sub _ _).trans_lt (by
      linarith [Complex.abs_re_le_norm z, Complex.abs_re_le_norm w, hη1.2])
    simp only [aff, add_sub_add_left_eq_sub] at hk him
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hre
    have hk1 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right (by simpa using hre) Real.two_pi_pos.le
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Complex.ext hk (mul_left_cancel₀ (mul_ne_zero
      (by rcases hσ with rfl | rfl <;> norm_num) hε.ne') him)
  have hd : ∀ z ∈ ball (0 : ℂ) R₁, Injective (fderiv ℝ g₁ z) := fun z hz x y hxy => by
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e ∘ g₁) z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G ∘ aff) z :=
      (Filter.EventuallyEq.mfderiv_eq (by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw using heg w hw))
    rw [mfderiv_comp z (hes.mdifferentiableAt (by simp))
        ((hg₁.contDiffAt (isOpen_ball.mem_nhds hz)).contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_comp z (hG.contMDiff.mdifferentiableAt (by simp))
        (haffd z).hasMFDerivAt.mdifferentiableAt, (haffd z).hasMFDerivAt.mfderiv,
      mfderiv_eq_fderiv] at hcomp
    have h := (congrArg (fun T : ℂ →L[ℝ] ℂ => T x) hcomp).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (g₁ z)) hxy).trans
        (congrArg (fun T : ℂ →L[ℝ] ℂ => T y) hcomp))
    have hK := hG.bandDeriv_injective (hsmall z (mem_ball_zero_iff.1 hz)).2 h
    change (x.re, σ * ε * x.im) = (y.re, σ * ε * y.im) at hK
    exact Complex.ext (Prod.mk.inj hK).1 (mul_left_cancel₀ (mul_ne_zero
      (by rcases hσ with rfl | rfl <;> norm_num) hε.ne') (Prod.mk.inj hK).2)
  set r := l + η / 2
  have hr : 0 < r := by positivity
  have hrR : r < R₁ := by simp only [r, R₁]; exact add_lt_add_of_le_of_lt le_rfl (half_lt_self hη)
  set ι := Complex.orthonormalBasisOneI.repr
  set T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := ι.symm.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne'))
  have hT : ∀ x, ‖T x‖ = r * ‖x‖ := fun x => by
    show ‖r • ι.symm x‖ = _
    rw [norm_smul, Real.norm_of_nonneg hr.le, ι.symm.norm_map]
  obtain ⟨D, hD⟩ := Canon.exists_diffeomorph_eqOn_closedBall
    (h := fun x => ι (g₁ (T x))) (isOpen_ball.preimage T.continuous)
    (fun x hx => mem_ball_zero_iff.2 (by
      rw [hT]
      exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hx)).trans_lt hrR))
    (ι.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hg₁.comp T.contDiff.contDiffOn fun x hx => hx))
    (fun x hx y hy h => T.injective (hinj hx hy (ι.injective h))) (fun x hx => by
      rw [show fderiv ℝ (fun x => ι (g₁ (T x))) x = _ from
        (ι.toContinuousLinearEquiv.hasFDerivAt.comp x (((hg₁.contDiffAt (isOpen_ball.mem_nhds hx)
          ).differentiableAt (by simp)).hasFDerivAt.comp x T.hasFDerivAt)).fderiv]
      exact ι.injective.comp ((hd _ hx).comp T.injective))
  set J : ℂ ≃ₘ[ℝ] ℂ :=
    (T.symm.toDiffeomorph.trans D).trans ι.symm.toContinuousLinearEquiv.toDiffeomorph
  have hJ : EqOn J g₁ (closedBall 0 r) := fun z hz => by
    have hz' : T.symm z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      have h := hT (T.symm z)
      rw [T.apply_symm_apply] at h
      rw [mem_closedBall_zero_iff]
      nlinarith [mem_closedBall_zero_iff.1 hz]
    show ι.symm (D (T.symm z)) = g₁ z
    rw [hD.self_of_nhdsSet _ hz', T.apply_symm_apply, ι.symm_apply_apply]
  refine ⟨e ∘ J, l + η / 2, ε, he.comp J.toHomeomorph.isOpenEmbedding, hes.comp J.contMDiff,
    fun z => ?_, J.surjective.range_comp e, lt_add_of_pos_right _ (div_pos hη zero_lt_two), hε,
        fun z hz => ?_⟩
  · rw [mfderiv_comp z (hes.mdifferentiableAt (by simp)) (J.contMDiff.mdifferentiableAt (by simp))]
    exact (heb (J z)).comp (J.mfderivToContinuousLinearEquiv (by simp) z).bijective
  · have hz' : z ∈ ball (0 : ℂ) R₁ := mem_ball_zero_iff.2 (hz.trans_lt (by
      simp only [R₁]; exact add_lt_add_of_le_of_lt le_rfl (half_lt_self hη)))
    exact ⟨(hsmall z (mem_ball_zero_iff.1 hz')).2, by
      rw [comp_apply, hJ (mem_closedBall_zero_iff.2 hz), heg z hz']⟩

/-- **Half disc coordinates on the closed region between two arcs**: the diameter goes to the
first circle, the semicircle to the second, and nothing else meets them. -/
theorem exists_lens_coordinates {d : ℕ} (hS : Surface.IsOfType S d 0 0) {b : Fin d → Circle → S}
    (hb : MOV.IsSystem ∅ b) (i : Fin d) {G H : ℝ × ℝ → S} (hG : IsBand G) (hH : IsBand H)
    (hcore : (range fun s => G (s, 0)) = range (b i)) {W R : Set S}
    (hGW : Disjoint (G '' {p | |p.2| < 1}) W) (hbW : ∀ j, j ≠ i → range (b j) ⊆ W)
    {g₀ h₀ g h : S → ℝ} (hg₀ : ∀ p : ℝ × ℝ, |p.2| < 1 → g₀ (G p) = p.2)
    (hg₀s : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g₀ (G '' {p | |p.2| < 1}))
    (hh₀ : ∀ p : ℝ × ℝ, |p.2| < 1 → h₀ (H p) = p.2) (hg : g = g₀ ∨ g = -g₀)
    (hsB : IsSided (range fun s => G (s, 0)) g) (hsC : IsSided (range fun r => H (r, 0)) h)
    (hx : ∀ s r, H (r, 0) = G (s, 0) →
      signedArea (bandDeriv G (s, 0) (1, 0)) (bandDeriv H (r, 0) (1, 0)) ≠ 0)
    (hR : IsLensRegion R W (fun s => G (s, 0)) (fun r => H (r, 0)) g h) :
    ∃ (ψ : ℂ → S) (Ω : Set ℂ), IsOpen Ω ∧ closedBall 0 1 ∩ {z | 0 ≤ z.im} ⊆ Ω ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ Ω ∧ InjOn ψ Ω ∧
      (∀ z ∈ Ω, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z)) ∧
      closure R ⊆ ψ '' (closedBall 0 1 ∩ {z | 0 ≤ z.im}) ∧
      (∀ z : ℂ, ‖z‖ < 1 → 0 < z.im → ψ z ∈ R) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ z.im},
        (z.im = 0 ↔ ψ z ∈ range fun s => G (s, 0)) ∧
          (‖z‖ = 1 ↔ ψ z ∈ range fun r => H (r, 0)) := by
  have := SmoothEmbedding.isManifold_real S
  set γ : ℝ → S := fun s => G (s, 0)
  set δ : ℝ → S := fun r => H (r, 0)
  have hγc : Continuous γ := hG.contMDiff.continuous.comp (by fun_prop)
  have hδs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ δ :=
    hH.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hδi : ∀ s t, δ s = δ t → ∃ k : ℤ, s - t = k * (2 * π) := fun s t he =>
    (hH.injective _ _ (by simp) (by simp) he).2
  by_contra hgoal
  obtain ⟨k, hk, hki, hkc⟩ := exists_disc_of_isLensRegion hS hb i hG hcore hGW hbW hg₀ hg
    hsB hsC hδs.continuous hδi hR
  obtain ⟨e, he, hes, heb, hrange⟩ := exists_plane_of_disc hS (k := k) ⟨hk, hki⟩
  rw [hkc] at hrange
  obtain ⟨a, a', haa, ha', hends, hcla, hIa⟩ := hR.exists_arc_left
  obtain ⟨c, c', hcc, hc', hendc, hclc, hIc⟩ := hR.exists_arc_right
  -- the arcs are in the closure of the region
  have harcs : ∀ {B : Set S} {f : S → ℝ} {η : ℝ → S} {u u' : ℝ}, Continuous η → u < u' →
      IsSided B f → (∀ s, η s ∈ B) → (∀ s ∈ Ioo u u', ∀ᶠ y in 𝓝 (η s), y ∈ R ↔ 0 < f y) →
      η '' Icc u u' ⊆ closure R := fun {B f η u u'} hη hu hB hm hev => by
    rw [← closure_Ioo hu.ne]
    refine (image_closure_subset_closure_image hη).trans (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨N, -, -, -, -, -, hc, -⟩ := hB ∅ isClosed_empty _ (hm t) (notMem_empty _)
    refine mem_closure_iff_nhds.2 fun M hM => ?_
    obtain ⟨y, ⟨hyM, hy⟩, -, hyf⟩ := mem_closure_iff_nhds.1 hc _ (inter_mem hM (hev t ht))
    exact ⟨y, hyM, hy.2 hyf⟩
  have hγR := harcs hγc haa hsB mem_range_self fun s hs => (hIa s hs).2
  have hδR := harcs hδs.continuous hcc hsC mem_range_self fun s hs => (hIc s hs).2
  obtain ⟨σ, hσ, hgσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x, g x = σ * g₀ x := by
    rcases hg with rfl | rfl
    exacts [⟨1, Or.inl rfl, fun x => (one_mul _).symm⟩, ⟨-1, Or.inr rfl, fun x => by simp⟩]
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set m := (a + a') / 2
  set l := (a' - a) / 2
  have hl : 0 < l := half_pos (sub_pos.2 haa)
  have hml : m - l = a ∧ m + l = a' := ⟨by simp only [m, l]; ring, by simp only [m, l]; ring⟩
  obtain ⟨Φ, L, ε, hΦ, hΦs, hΦb, hΦr, hlL, hε, hΦG⟩ := exists_straight_plane hG he hes heb (m := m)
    hl (show l < π by simp only [l]; linarith)
    (fun s hs => hrange (hγR ⟨s, by rwa [hml.1, hml.2] at hs, rfl⟩)) hσ
  set Q := hΦ.toOpenPartialHomeomorph Φ
  have hQ : ∀ z, Q.symm (Φ z) = z := fun z => hΦ.toOpenPartialHomeomorph_left_inv
  have hΦQ : ∀ x ∈ range Φ, Φ (Q.symm x) = x := fun x ⟨z, hz⟩ => by rw [← hz, hQ]
  have hQs : ∀ x ∈ range Φ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q.symm x := fun x hx =>
    contMDiffAt_of_leftInverse hΦ hΦs hΦb hQ hx
  have hcl : closure R ⊆ range Φ := hΦr ▸ hrange
  have hseg : ∀ x : ℝ, |x| ≤ L → Φ x = γ (m + x) := fun x hx => by
    rw [(hΦG x (by simpa using hx)).2]
    simp [γ]
  have hheight : ∀ z : ℂ, ‖z‖ ≤ L → g (Φ z) = ε * z.im := fun z hz => by
    obtain ⟨h1, h2⟩ := hΦG z hz
    rw [h2, hgσ, hg₀ _ h1, ← mul_assoc, ← mul_assoc, hσσ, one_mul]
  -- the region and the second arc in the plane
  set Z := Φ ⁻¹' R
  have hZcl : closure Z = Φ ⁻¹' closure R :=
    (hΦ.isOpenMap.preimage_closure_eq_closure_preimage hΦ.continuous R).symm
  set U₀ : Set ℝ := (fun t => δ (c + t * (c' - c))) ⁻¹' range Φ
  set u₀ : ℝ → ℂ := fun t => Q.symm (δ (c + t * (c' - c)))
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, c + t * (c' - c) ∈ Icc c c' := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hlin' : ∀ t ∈ Ioo (0 : ℝ) 1, c + t * (c' - c) ∈ Ioo c c' := fun t ht =>
    ⟨lt_add_of_pos_right _ (mul_pos ht.1 (sub_pos.2 hcc)), lt_sub_iff_add_lt'.1
        (mul_lt_of_lt_one_left (sub_pos.2 hcc) ht.2)⟩
  have hsurj : ∀ r ∈ Icc c c', ∃ t ∈ Icc (0 : ℝ) 1, c + t * (c' - c) = r := fun r hr =>
    ⟨(r - c) / (c' - c), ⟨div_nonneg (sub_nonneg.2 hr.1) (sub_nonneg.2 hcc.le),
      (div_le_one (sub_pos.2 hcc)).2 (sub_le_sub hr.2 le_rfl)⟩,
      by rw [div_mul_cancel₀ _ ((sub_pos.2 hcc).ne')]; exact add_sub_cancel _ _⟩
  have hU₀ : IsOpen U₀ := hΦ.isOpen_range.preimage (hδs.continuous.comp (by fun_prop))
  have hsub : Icc (0 : ℝ) 1 ⊆ U₀ := fun t ht => hcl (hδR ⟨_, hlin t ht, rfl⟩)
  have hδl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => δ (c + t * (c' - c)) :=
    hδs.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
  have hu₀ : ContDiffOn ℝ ∞ u₀ U₀ := fun t ht =>
    (contMDiffAt_iff_contDiffAt.1 ((hQs _ ht).comp t (hδl t))).contDiffWithinAt
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv u₀ t ≠ 0 := fun t ht h0 => by
    have hev : (Φ ∘ u₀) =ᶠ[𝓝 t] H ∘ fun r => (c + r * (c' - c), (0 : ℝ)) := by
      filter_upwards [hU₀.mem_nhds (hsub ht)] with r hr using hΦQ _ hr
    have h1 := hH.curveVelocity_eq (((hasDerivAt_id t).mul_const (c' - c)).const_add c |>.prodMk
      (hasDerivAt_const t (0 : ℝ))) hev
    have h2 : curveVelocity (Φ ∘ u₀) t = 0 := by
      have hdu := ((hu₀.contDiffAt (hU₀.mem_nhds (hsub ht))).differentiableAt (by simp))
      rw [curveVelocity, mfderiv_comp t (hΦs.mdifferentiableAt (by simp)) hdu.mdifferentiableAt,
        mfderiv_eq_fderiv]
      exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (u₀ t))
        (show fderiv ℝ u₀ t (1 : ℝ) = 0 from h0)).trans (map_zero _)
    refine (sub_ne_zero.2 hcc.ne') ?_
    simpa using congrArg Prod.fst
      (hH.bandDeriv_injective (by simp) ((h1.symm.trans h2).trans (map_zero _).symm))
  have hinj : InjOn u₀ (Icc 0 1) := fun s hs t ht hst => by
    obtain ⟨n, hn⟩ := hδi _ _ (((hΦQ _ (hsub hs)).symm.trans (congrArg Φ hst)).trans
      (hΦQ _ (hsub ht)))
    rw [show c + s * (c' - c) - (c + t * (c' - c)) = (s - t) * (c' - c) by ring] at hn
    have h1 : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hn, abs_mul, abs_of_pos Real.two_pi_pos,
        one_mul, abs_of_pos (sub_pos.2 hcc)]
      have : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], sub_le_iff_le_add.2
          (le_add_of_le_of_nonneg hs.2 ht.1)⟩
      nlinarith
    have hn0 : n = 0 := Int.abs_lt_one_iff.1
      (by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le)
    rw [hn0, Int.cast_zero, zero_mul, mul_eq_zero] at hn
    exact sub_eq_zero.1 (hn.resolve_right (sub_ne_zero.2 hcc.ne'))
  have hQγ : ∀ x : ℝ, |x| ≤ L → Q.symm (γ (m + x)) = (x : ℂ) := fun x hx => by
    rw [← hseg x hx, hQ]
  have hQseg : ∀ s ∈ Icc a a', Q.symm (γ s) ∈ Complex.ofReal '' Icc (-l) l := fun s hs => by
    refine ⟨s - m, ⟨?_, ?_⟩, ?_⟩
    · exact le_sub_iff_add_le'.2 (hml.1.le.trans hs.1)
    · exact sub_le_iff_le_add'.2 (hs.2.trans hml.2.ge)
    · rw [← hQγ (s - m) (abs_le.2 ⟨by linarith [hs.1, hml.1], by linarith [hs.2, hml.2]⟩)]
      congr 2
      exact add_sub_cancel _ _
  have hQl : ({u₀ 0, u₀ 1} : Set ℂ) = {(l : ℂ), -(l : ℂ)} := by
    have h1 := hQγ l (by rw [abs_of_pos hl]; exact hlL.le)
    have h2 := hQγ (-l) (by rw [abs_neg, abs_of_pos hl]; exact hlL.le)
    rw [hml.2] at h1
    rw [← sub_eq_add_neg, hml.1, Complex.ofReal_neg] at h2
    have h := congrArg (fun T => Q.symm '' T) ((inter_comm _ _).trans hends ▸ hendc : _ = _)
    simp only [image_pair, h1, h2] at h
    simpa [u₀, pair_comm] using h.symm
  have hpair : ∀ t : ℝ, t = 0 ∨ t = 1 → δ (c + t * (c' - c)) ∈ range γ := fun t ht =>
    (hendc.symm.subset (by rcases ht with rfl | rfl <;> simp : _ ∈ ({δ c, δ c'} : Set S))).2
  have hder : ∀ t : ℝ, t = 0 ∨ t = 1 → (deriv u₀ t).im ≠ 0 := fun t ht h0 => by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    set r := c + t * (c' - c)
    obtain ⟨s, hs⟩ := hpair t ht
    have hswap : signedArea (bandDeriv H (r, 0) (1, 0)) (bandDeriv G (s, 0) (1, 0)) ≠ 0 :=
      fun h' => hx s r hs.symm (by simp only [signedArea] at h' ⊢; linarith)
    obtain ⟨-, -, D, -, hD, hD', -⟩ := exists_crossing_coordinates hH hG hh₀ hg₀ hg₀s hs hswap
    have hnorm : ‖u₀ t‖ < L := by
      have hm : u₀ t ∈ ({(l : ℂ), -(l : ℂ)} : Set ℂ) :=
        hQl.subset (by rcases ht with rfl | rfl <;> simp)
      rcases hm with e | e <;> rw [e] <;> simpa [abs_of_pos hl] using hlL
    have hdu : HasDerivAt u₀ (deriv u₀ t) t :=
      ((hu₀.contDiffAt (hU₀.mem_nhds (hsub htI))).differentiableAt (by simp)).hasDerivAt
    have h1 : HasDerivAt (fun p => ε * (u₀ p).im) (ε * (deriv u₀ t).im) t :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdu).const_mul ε
    have h2 : HasDerivAt (fun p => σ * g₀ (δ (c + p * (c' - c)))) (σ * (D * (c' - c))) t := by
      refine ((HasDerivAt.comp (h₂ := fun q => g₀ (H (q, 0))) t hD' ?_)).const_mul σ
      simpa using ((hasDerivAt_id t).mul_const (c' - c)).const_add c
    have h3 := h2.congr_of_eventuallyEq (f₁ := fun p => ε * (u₀ p).im) (by
      filter_upwards [hdu.continuousAt.norm.eventually_lt_const hnorm,
        hU₀.mem_nhds (hsub htI)] with p hp hp'
      rw [← hheight _ hp.le, hgσ, hΦQ _ hp'])
    have := h1.unique h3
    rw [h0, mul_zero] at this
    rcases hσ with rfl | rfl <;>
      simp [hD, (sub_ne_zero.2 hcc.ne' : c' - c ≠ 0)] at this
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, u₀ t ∉ Complex.ofReal '' Icc (-L) L := fun t ht ⟨x, hx, e⟩ =>
    (hIc _ (hlin' t ht)).1 ⟨m + x, show γ (m + x) = δ _ by
      rw [← hseg x (abs_le.2 ⟨hx.1, hx.2⟩), e]
      exact hΦQ _ (hsub (Ioo_subset_Icc_self ht))⟩
  have hZoff : Disjoint Z (Complex.ofReal '' Icc (-L) L ∪ u₀ '' Icc 0 1) := by
    refine disjoint_left.2 fun z hz hm => hR.subset_compl hz ?_
    rcases hm with ⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨m + x, (hseg x (abs_le.2 ⟨hx.1, hx.2⟩)).symm⟩
    · exact Or.inr ⟨_, (hΦQ _ (hsub ht)).symm⟩
  have hfr : closure Z \ Z ⊆ Complex.ofReal '' Icc (-l) l ∪ u₀ '' Icc 0 1 := by
    rw [hZcl]
    rintro z ⟨hz, hn⟩
    rcases hR.frontier_subset (show Φ z ∈ frontier R by
      rw [hR.isOpen.frontier_eq]; exact ⟨hz, hn⟩) with h' | h'
    · obtain ⟨s, hs, e⟩ := hcla ⟨hz, h'⟩
      exact Or.inl (hQ z ▸ e ▸ hQseg s hs)
    · obtain ⟨r, hr, e⟩ := hclc ⟨hz, h'⟩
      obtain ⟨t, ht, rfl⟩ := hsurj r hr
      exact Or.inr ⟨t, ht, (congrArg Q.symm e).trans (hQ z)⟩
  have harc : ∀ t ∈ Ioo (0 : ℝ) 1, u₀ t ∈ closure Z := fun t ht => by
    rw [hZcl, mem_preimage, hΦQ _ (hsub (Ioo_subset_Icc_self ht))]
    exact hδR ⟨_, hlin t (Ioo_subset_Icc_self ht), rfl⟩
  have hball : ∀ x ∈ Icc (-l) l, ∀ᶠ z : ℂ in 𝓝 (x : ℂ), ‖z‖ ≤ L := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds (show (x : ℂ) ∈ ball (0 : ℂ) L by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact (abs_le.2 ⟨hx.1, hx.2⟩).trans_lt hlL)] with z hz using (mem_ball_zero_iff.1 hz).le
  have hpos : ∀ x ∈ Icc (-l) l, ∀ᶠ z in 𝓝 (x : ℂ), z ∈ Z → 0 < z.im := fun x hx => by
    have hev := hΦ.continuous.continuousAt.eventually (hR.eventually_pos_left (Φ x)
      ⟨m + x, (hseg x (abs_le.2 ⟨hx.1, hx.2⟩ |>.trans hlL.le)).symm⟩)
    filter_upwards [hball x hx, hev] with z hz hz' hzZ
    exact pos_of_mul_pos_right (lt_of_lt_of_eq (hz' hzZ) (hheight z hz)) hε.le
  have habove : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → z ∈ Z := by
    have h0 : (0 : ℝ) ∈ Icc (-l) l := ⟨neg_nonpos.2 hl.le, hl.le⟩
    have hev := (hIa m
        ⟨hml.1.symm.trans_lt (sub_lt_self _ hl), (lt_add_of_pos_right _ hl).trans_eq hml.2⟩).2
    rw [show γ m = Φ 0 by simpa using (hseg 0 (by simpa using hl.le.trans hlL.le)).symm] at hev
    filter_upwards [Complex.ofReal_zero ▸ hball 0 h0, hΦ.continuous.continuousAt.eventually hev]
      with z hz hz' hzi
    exact hz'.2 (by rw [hheight z hz]; exact mul_pos hε hzi)
  have hZb : Bornology.IsBounded Z := by
    refine (((isClosed_closure (s := R)).isCompact.image_of_continuousOn
      fun x hx => (hQs x (hcl hx)).continuousAt.continuousWithinAt).isBounded).subset ?_
    exact fun z hz => ⟨Φ z, subset_closure hz, hQ z⟩
  have hZc : IsPreconnected Z := hR.isPreconnected.preimage_of_isOpenMap hΦ.injective hΦ.isOpenMap
    (subset_closure.trans hcl)
  obtain ⟨ψ, Ω, hΩ, hHΩ, hψ, hψi, hψd, hcov, hinner, hsides⟩ :=
    exists_halfDisc_coordinates hl hlL hU₀ hsub hu₀ hd hinj hQl (hder 0 (Or.inl rfl))
      (hder 1 (Or.inr rfl)) hoff (hR.isOpen.preimage hΦ.continuous) hZc hZb hZoff hfr harc hpos
      habove
  set D := ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}
  have hclosed : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ z.im}, ψ z ∈ closure Z := fun z hz =>
    ((hψ.continuousOn.continuousAt (hΩ.mem_nhds (hHΩ hz))).continuousWithinAt.mem_closure
      (closedBall_inter_subset_closure hz) fun w hw => hinner w (mem_ball_zero_iff.1 hw.1) hw.2)
  refine hgoal ⟨Φ ∘ ψ, Ω, hΩ, hHΩ, hΦs.comp_contMDiffOn hψ.contMDiffOn, hΦ.injective.comp_injOn hψi,
    fun z hz => ?_, ?_, fun z h1 h2 => hinner z h1 h2, fun z hz => ⟨⟨fun h => ?_, fun h => ?_⟩,
      fun h => ?_, fun h => ?_⟩⟩
  · have hψz := (hψ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [mfderiv_comp z (hΦs.mdifferentiableAt (by simp)) hψz.mdifferentiableAt, mfderiv_eq_fderiv]
    exact (hΦb _).comp ⟨hψd z hz,
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ z).toLinearMap)).1 (hψd z hz)⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := hcl hx
    obtain ⟨w, hw, rfl⟩ := hcov (hZcl.symm ▸ hx : z ∈ closure Z)
    exact ⟨w, hw, rfl⟩
  · obtain ⟨x, hx, e⟩ := (hsides z hz).1.1 h
    exact ⟨m + x, ((hseg x (abs_le.2 ⟨hx.1, hx.2⟩)).symm.trans (congrArg Φ e))⟩
  · obtain ⟨s, hs, e⟩ := hcla ⟨hZcl.subset (hclosed z hz), h⟩
    exact (hsides z hz).1.2 (image_mono (Icc_subset_Icc (neg_le_neg hlL.le) hlL.le)
      (hQ (ψ z) ▸ congrArg Q.symm e ▸ hQseg s hs))
  · obtain ⟨t, ht, e⟩ := (hsides z hz).2.1 h
    exact ⟨_, ((hΦQ _ (hsub ht)).symm.trans (congrArg Φ e))⟩
  · obtain ⟨r, hr, e⟩ := hclc ⟨hZcl.subset (hclosed z hz), h⟩
    obtain ⟨t, ht, rfl⟩ := hsurj r hr
    exact (hsides z hz).2.2 ⟨t, ht, (congrArg Q.symm e).trans (hQ _)⟩

end FloerTheory.AbsoluteGrading
