/-
Boxes round parts of a glued sphere.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Side
import Canon.Lemmas.FurtherProofs.TightWeb.SphereCoordinates
import Canon.Lemmas.FurtherProofs.TightWeb.Vertical
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Boxes round parts of a glued sphere

A smooth sphere that meets the new web at most once is made vertical in a box whose middle disc is
the part of a glued sphere with bounded stereographic coordinates.

## Main results

* `FurtherProofs.TightWeb.CircleBox.IsVertical.areTransverseAt`
* `FurtherProofs.TightWeb.IsGluing.exists_circleBox`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- A vertical sphere is transverse to the middle disc of its box. -/
theorem CircleBox.IsVertical.areTransverseAt {N : Type*} [TopologicalSpace N]
    [ChartedSpace Space N] {C : CircleBox N} {S Z : Set N} {J : Finset (Fin C.numCircles)} {w : ℝ}
    (h : C.IsVertical Z J w)
    (hS : ∀ p ∈ C.chart.source, p.1 ∈ ball 0 1 → (C.chart p ∈ S ↔ p.2 = 0))
    {j : Fin C.numCircles} (hj : j ∈ J) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    AreTransverseAt S Z (C.chart (C.circle j θ, 0)) := by
  obtain ⟨hw, hwC, hZ⟩ := h
  have hθ0 : θ ≠ 0 := norm_ne_zero_iff.1 (hθ ▸ one_ne_zero)
  have hi (i : Fin 3) : ContDiff ℝ ∞ fun x : Space => x i := contDiff_euclidean.1 contDiff_id i
  -- logarithmic coordinates
  let u : ℂ × ℝ → ℂ := fun p => θ⁻¹ * (C.circle j).symm p.1
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul ((C.circle j).symm.contDiff.comp contDiff_fst)
  let f : Space → ℂ × ℝ := fun x => (C.circle j (θ * Complex.exp ⟨x 1, x 2⟩), x 0)
  have hf : ContDiff ℝ ∞ f := ((C.circle j).contDiff.comp (contDiff_const.mul
    (Complex.equivRealProdCLM.symm.contDiff.comp ((hi 1).prodMk (hi 2))).cexp)).prodMk (hi 0)
  have huf (x : Space) : u (f x) = Complex.exp ⟨x 1, x 2⟩ := by simp [u, f, hθ0]
  let g : ℂ × ℝ → Space := fun p => !₂[p.2, (Complex.log (u p)).re, (Complex.log (u p)).im]
  have hg : ContDiffOn ℝ ∞ g (u ⁻¹' Complex.slitPlane) := by
    have hlog : ContDiffOn ℝ ∞ (Complex.log ∘ u) (u ⁻¹' Complex.slitPlane) := fun p hp =>
      (((Complex.contDiffAt_log hp).restrict_scalars ℝ).comp p hu.contDiffAt).contDiffWithinAt
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiffOn_snd
    · exact Complex.reCLM.contDiff.comp_contDiffOn hlog
    · exact Complex.imCLM.contDiff.comp_contDiffOn hlog
  let E : OpenPartialHomeomorph (ℂ × ℝ) Space :=
    { toFun := g
      invFun := f
      source := u ⁻¹' Complex.slitPlane
      target := {x | x 2 ∈ Ioo (-Real.pi) Real.pi}
      map_source' := fun p hp => Complex.expOpenPartialHomeomorph.map_target hp
      map_target' := fun x hx => by
        rw [mem_preimage, huf]
        exact Complex.expOpenPartialHomeomorph.map_source hx
      left_inv' := fun p hp => by
        simp [g, f, Complex.exp_log (Complex.slitPlane_ne_zero hp), u, hθ0]
      right_inv' := fun x hx => by
        have e : Complex.log (u (f x)) = ⟨x 1, x 2⟩ := by rw [huf, Complex.log_exp hx.1 hx.2.le]
        ext i
        fin_cases i <;> simp [g, f, e]
      open_source := Complex.isOpen_slitPlane.preimage hu.continuous
      open_target := isOpen_Ioo.preimage (hi 2).continuous
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := hf.continuous.continuousOn }
  -- off the other circles
  set O : Set (ℂ × ℝ) := (ball 0 1 \ ⋃ k ∈ J.erase j, C.circle k '' sphere 0 1) ×ˢ Ioo (-w) w
  have hO : IsOpen O := (isOpen_ball.sdiff ((Finset.finite_toSet _).isClosed_biUnion
    fun k _ => ((isCompact_sphere 0 1).image (C.circle k).continuous).isClosed)).prod isOpen_Ioo
  have hθs : θ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hθ
  have hθb : C.circle j θ ∈ ball (0 : ℂ) 1 :=
    C.circle_subset j (mem_image_of_mem _ (sphere_subset_closedBall hθs))
  have hθC : (C.circle j θ, (0 : ℝ)) ∈ C.chart.source :=
    C.box_subset ⟨ball_subset_closedBall hθb, by linarith, by linarith⟩
  have hu0 : u (C.circle j θ, 0) = 1 := by simp [u, hθ0]
  refine ⟨C.chart.symm.trans (E.restrOpen O hO), ⟨C.chart.map_source hθC, ?_⟩, ?_,
    hg.contMDiffOn.comp (C.smooth_symm.mono fun y hy => hy.1) fun y hy => hy.2.1,
    C.smooth.comp hf.contMDiff.contMDiffOn fun x hx => hx.2, fun y hy => ?_⟩
  · change C.chart.symm (C.chart _) ∈ E.source ∩ O
    rw [C.chart.left_inv hθC]
    refine ⟨?_, ⟨hθb, ?_⟩, by linarith, hw⟩
    · change u _ ∈ Complex.slitPlane
      rw [hu0]
      exact Complex.one_mem_slitPlane
    · simp only [mem_iUnion, Finset.mem_erase, exists_prop, not_exists, not_and, and_imp]
      exact fun k hkj hk h => disjoint_left.1 (C.disjoint_circle hkj) h (mem_image_of_mem _ hθs)
  · change g (C.chart.symm _) = 0
    rw [C.chart.left_inv hθC]
    ext i
    fin_cases i <;> simp [g, hu0]
  · obtain ⟨hy, hyO⟩ : y ∈ C.chart.target ∧ C.chart.symm y ∈ u ⁻¹' Complex.slitPlane ∩ O := hy
    obtain ⟨p, hp, rfl⟩ := C.chart.image_source_eq_target.superset hy
    change (_ ↔ g (C.chart.symm _) 0 = 0) ∧ (_ ↔ g (C.chart.symm _) 1 = 0)
    rw [C.chart.left_inv hp] at hyO ⊢
    obtain ⟨hpu, ⟨hpb, hpJ⟩, hpw⟩ := hyO
    have hn : ‖u p‖ = ‖(C.circle j).symm p.1‖ := by simp [u, hθ]
    have h0 : 0 < ‖u p‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hpu)
    refine ⟨hS p hp hpb, (hZ _ (ball_subset_closedBall hpb) _ ⟨hpw.1.le, hpw.2.le⟩).trans ?_⟩
    change _ ↔ (Complex.log (u p)).re = 0
    rw [Complex.log_re, Real.log_eq_zero]
    constructor
    · rintro ⟨k, hk, hkp⟩
      obtain rfl : k = j := by_contra fun hkj =>
        hpJ (mem_iUnion₂.2 ⟨k, Finset.mem_erase.2 ⟨hkj, hk⟩, hkp⟩)
      obtain ⟨z, hz, hzp⟩ := hkp
      refine .inr (.inl ?_)
      rw [hn, ← hzp, Diffeomorph.symm_apply_apply]
      exact mem_sphere_zero_iff_norm.1 hz
    · intro h
      have h1 : ‖u p‖ = 1 := by rcases h with h | h | h <;> linarith
      exact ⟨j, hj, _, mem_sphere_zero_iff_norm.2 (hn ▸ h1), (C.circle j).apply_symm_apply _⟩

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace Space N]
  [TopologicalSpace N'] [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'}
  {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}

/-- A sphere that is off a curve or crosses it once meets it in one point at most. -/
theorem MeetsOnce.subsingleton {Z : Set N} (h : MeetsOnce K V Z) : (Z ∩ K).Subsingleton := by
  obtain h | ⟨x, -, h, -⟩ := h
  · exact h.inter_eq ▸ subsingleton_empty
  · exact h ▸ subsingleton_singleton

/-- A smooth sphere is made vertical in a box round a part of a glued sphere, and meets the glued
sphere in this box only. -/
theorem IsGluing.exists_circleBox [T2Space N'] [IsManifold (𝓡 3) ∞ N']
    (h : IsGluing K V K' V' b A q) {Z : Set N'} (hZ : Port.IsLevelSphere Z)
    (hZK : MeetsOnce K' V' Z) :
    ∃ ρ ∈ Ioo (1 / 2 : ℝ) 2, ∃ (C : CircleBox N') (w : ℝ), C.IsVertical Z Finset.univ w ∧
      MeetsOnce K' (V' ∪ q '' (b false '' sphere 0 ρ)) Z ∧
      Disjoint Z (q '' (b false '' sphere 0 ρ) \ C.chart '' ball 0 1 ×ˢ {0}) ∧
      (∀ p ∈ C.chart.source, p.1 ∈ ball 0 1 →
        (C.chart p ∈ q '' (b false '' sphere 0 ρ) ↔ p.2 = 0)) ∧
      ∃ v ∈ tripod ∩ sphere 0 ρ, q (b false v) ∉ C.chart.target := by
  obtain ⟨τ, hτ1, hτ2, hτs, hτ, hτS⟩ := h.exists_shellChart
  -- a shell in which the sphere is off the web
  obtain ⟨r, hr, hrK⟩ : ∃ r ∈ Icc (7 / 8 : ℝ) (11 / 8), ∀ z, |‖z‖ - r| ≤ 1 / 8 → τ z ∈ Z →
      τ z ∉ K' := by
    by_contra! hcon
    obtain ⟨z₁, h₁, h₁K⟩ := hcon (7 / 8) ⟨le_rfl, by norm_num⟩
    obtain ⟨z₂, h₂, h₂K⟩ := hcon (11 / 8) ⟨by norm_num, le_rfl⟩
    rw [abs_le] at h₁ h₂
    have e := τ.injOn (hτs.superset ⟨by linarith [h₁.1], by linarith [h₁.2]⟩)
      (hτs.superset ⟨by linarith [h₂.1], by linarith [h₂.2]⟩) (hZK.subsingleton h₁K h₂K)
    rw [e] at h₁
    linarith [h₁.2, h₂.1]
  have hsh : ∀ z : Space, |‖z‖ - r| ≤ 1 / 8 → z ∈ τ.source := fun z hz => by
    rw [abs_le] at hz
    exact hτs.superset ⟨by linarith [hz.1, hr.1], by linarith [hz.2, hr.2]⟩
  have hK : ∀ z, |‖z‖ - r| ≤ 1 / 8 → τ z ∈ Z → z 0 < ‖z‖ := fun z hz hzZ => not_le.1 fun hle => by
    refine hrK z hz hzZ ?_
    rw [hτ, h.mem_web _ ((h.mem_outside_iff _ _).2 (hτs.subset (hsh z hz)).1)]
    exact (h.isConeChart false).preimage_web.superset (mem_tripod_of_le hle)
  obtain ⟨R, hR0, hR⟩ : ∃ R > (0 : ℝ), ∀ z, |‖z‖ - r| ≤ 1 / 8 → τ z ∈ Z →
      ‖(stereoNorm z).1‖ < R := by
    have hP : IsCompact ({z : Space | |‖z‖ - r| ≤ 1 / 8} ∩ τ ⁻¹' Z) := by
      have hc : IsClosed {z : Space | |‖z‖ - r| ≤ 1 / 8} :=
        isClosed_le (by fun_prop) continuous_const
      refine (isCompact_closedBall (0 : Space) 2).of_isClosed_subset
        ((τ.continuousOn.mono hsh).preimage_isClosed_of_isClosed hc hZ.isCompact.isClosed)
        fun z hz => mem_closedBall_zero_iff.2 (hτs.subset (hsh z hz.1)).2.le
    obtain ⟨M, hM⟩ := hP.exists_bound_of_continuousOn (continuous_fst.comp_continuousOn
      (contDiffOn_stereoNorm.continuousOn.mono fun z hz => hK z hz.1 hz.2))
    exact ⟨max M 0 + 1, by positivity, fun z hz hzZ =>
      (hM z ⟨hz, hzZ⟩).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))⟩
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  -- coordinates in the shell
  let σ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    ⟨⟨fun p => (R * p.1, r + p.2 / 8), fun p => ((R : ℂ)⁻¹ * p.1, (p.2 - r) * 8),
        fun p => by simp [hR'], fun p => by simp [hR']⟩,
      ((contDiff_const.mul contDiff_fst).prodMk
        (contDiff_const.add (contDiff_snd.div_const 8))).contMDiff,
      ((contDiff_const.mul contDiff_fst).prodMk
        ((contDiff_snd.sub contDiff_const).mul contDiff_const)).contMDiff⟩
  set B : Set (ℂ × ℝ) := ball 0 2 ×ˢ Ioo (-1) 1
  let ι : OpenPartialHomeomorph (ℂ × ℝ) N' := ((σ.toHomeomorph.toOpenPartialHomeomorph.trans
    sphereCoordinates).trans τ).restrOpen B (isOpen_ball.prod isOpen_Ioo)
  have hσ : ∀ p ∈ B, ‖sphereCoordinates (σ p)‖ = r + p.2 / 8 := fun p hp =>
    norm_smul_spherePoint (show 0 < r + p.2 / 8 by linarith [hp.2.1, hr.1]) _
  have hσr : ∀ p ∈ B, |‖sphereCoordinates (σ p)‖ - r| ≤ 1 / 8 := fun p hp => by
    rw [hσ p hp, abs_le]
    exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsrc : ι.source = B := inter_eq_right.2 fun p hp =>
    ⟨⟨mem_univ _, mem_univ _, show 0 < r + p.2 / 8 by linarith [hp.2.1, hr.1]⟩, hsh _ (hσr p hp)⟩
  have hι : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι ι.source :=
    hτ1.comp (contDiff_sphereCoordinates.comp σ.contDiff).contMDiff.contMDiffOn fun p hp =>
      hsh _ (hσr p (hsrc.subset hp))
  have hι' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ι.symm ι.target :=
    (σ.symm.contDiff.comp_contDiffOn contDiffOn_stereoNorm).contMDiffOn.comp
      (hτ2.mono fun y hy => hy.1.1) fun y hy => hy.1.2.1
  have hfar : ∀ p ∈ ι.source, ι p ∈ Z → ‖p.1‖ < 1 := fun p hp hpZ => by
    have hpB := hsrc.subset hp
    have h1 := hR _ (hσr p hpB) hpZ
    rw [show stereoNorm (sphereCoordinates (σ p)) = σ p from sphereCoordinates.left_inv
      ⟨mem_univ _, show 0 < r + p.2 / 8 by linarith [hpB.2.1, hr.1]⟩] at h1
    change ‖(R : ℂ) * p.1‖ < R at h1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le] at h1
    exact (mul_lt_iff_lt_one_right hR0).1 h1
  obtain ⟨a, ha, -, C, w, hV, hCι, hC⟩ :=
    TightWeb.exists_circleBox hι hι' hsrc hZ hfar finite_empty
  have hρ : r + a / 8 ∈ Ioo (1 / 2 : ℝ) 2 :=
    ⟨by linarith [ha.1, hr.1], by linarith [ha.2, hr.2]⟩
  have hρr : ∀ z : Space, ‖z‖ = r + a / 8 → |‖z‖ - r| ≤ 1 / 8 := fun z hz => by
    rw [hz, abs_le]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hιS : ∀ p ∈ B, ι p ∈ q '' (b false '' sphere 0 (r + a / 8)) ↔ p.2 = a := fun p hp => by
    refine (hτS _ hρ _ (hsh _ (hσr p hp))).trans ?_
    rw [hσ p hp]
    constructor <;> intro h <;> linarith
  have hv : ‖EuclideanSpace.single (0 : Fin 3) (r + a / 8)‖ = r + a / 8 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith [hρ.1])]
  refine ⟨r + a / 8, hρ, C, w, hV, hZK.imp_right ?_, disjoint_left.2 ?_,
    fun p hp hpb => ⟨fun hpS => ?_, fun h0 => ?_⟩, EuclideanSpace.single 0 (r + a / 8),
    ⟨mem_tripod_of_le (by simp [hv]), mem_sphere_zero_iff_norm.2 hv⟩, fun hvC => ?_⟩
  · rintro ⟨x, hx, hxK, hc⟩
    refine ⟨x, ?_, hxK, hc⟩
    rintro (hxV | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · exact hx hxV
    · have h1 := hxK.superset rfl
      rw [← hτ] at h1
      exact hrK z (hρr z (mem_sphere_zero_iff_norm.1 hz)) h1.1 h1.2
  · rintro _ hy ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hyC⟩
    rw [← hτ] at hy hyC
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 : (R : ℂ)⁻¹ * (stereoNorm z).1 ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le,
        inv_mul_lt_one₀ hR0]
      exact hR z (hρr z hz) hy
    refine hyC ⟨((R : ℂ)⁻¹ * (stereoNorm z).1, 0), ⟨h1, rfl⟩, ?_⟩
    rw [(hC _ (ball_subset_ball one_le_two h1)).2]
    change τ (sphereCoordinates (σ _)) = τ z
    rw [show σ ((R : ℂ)⁻¹ * (stereoNorm z).1, a) = stereoNorm z from
      Prod.ext (mul_inv_cancel_left₀ hR' _) hz.symm]
    exact congrArg τ (sphereCoordinates.right_inv (hK z (hρr z hz) hy))
  · obtain ⟨p', hp', hpp⟩ := ι.image_source_eq_target.superset (hCι (C.chart.map_source hp))
    rw [hsrc] at hp'
    rw [← hpp, hιS p' hp'] at hpS
    have e : C.chart (p'.1, 0) = C.chart p := by rw [(hC _ hp'.1).2, ← hpS]; exact hpp
    rw [← C.chart.injOn (hC _ hp'.1).1 hp e]
  · have hp2 := ball_subset_ball one_le_two hpb
    rw [show p = (p.1, 0) from Prod.ext rfl h0, (hC _ hp2).2]
    exact (hιS (p.1, a) ⟨hp2, by linarith [ha.1], by linarith [ha.2]⟩).2 rfl
  · obtain ⟨p, hp, hpv⟩ := ι.image_source_eq_target.superset (hCι hvC)
    rw [hsrc] at hp
    have e : sphereCoordinates (σ p) = _ := τ.injOn (hsh _ (hσr p hp)) (hsh _ (hρr _ hv))
      (hpv.trans (hτ _).symm)
    have h1 := sphereCoordinates.map_source (x := σ p)
      ⟨mem_univ _, show 0 < r + p.2 / 8 by linarith [hp.2.1, hr.1]⟩
    rw [e] at h1
    exact absurd h1 (by simp [sphereCoordinates, hv])

end FurtherProofs.TightWeb
