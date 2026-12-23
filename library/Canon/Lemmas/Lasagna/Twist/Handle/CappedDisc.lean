/-
The capped standard handle moved to the flat disc.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.RadialChange
import Canon.Lemmas.Lasagna.Twist.Base.PlaneTurn
import Canon.Lemmas.Lasagna.Twist.Handle.CappedGraph
import Canon.Lemmas.Manifold.RadialShift

/-!
# The capped handle is a flat disc

A shift along the rays of the inverted coordinates carries the capped handle to a graph over the
plane of the rim; after a shrinking, which keeps the part near the sphere, a shear flattens it.
All of it is one diffeomorphism supported in the open unit ball.

## Main results

* `Lasagna.StandardHandle.exists_flattening`: **the diffeomorphism**.
* `Lasagna.StandardHandle.isPreconnected_cappedSet_interior`: the open capped handle is connected.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function

noncomputable section

namespace Lasagna.StandardHandle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

theorem norm_spot_le : ‖spot‖ ≤ 3 := by nlinarith [norm_spot_sq, norm_nonneg spot]

/-- A map of the torus space which is the identity far out and around the spot, in the
coordinates of the inversion. -/
def conjInvert (f : E4 → E4) (z : E4) : E4 := if z = 0 then 0 else invert (f (uninvert z))

theorem conjInvert_eventuallyEq_zero {f : E4 → E4} {R : ℝ} (hf : ∀ y, R ≤ ‖y‖ → f y = y) :
    conjInvert f =ᶠ[𝓝 0] id := by
  filter_upwards [closedBall_mem_nhds (0 : E4) (show 0 < (10 * (|R| + 4))⁻¹ by positivity)] with z hz
  unfold conjInvert
  split_ifs with h0
  · exact h0.symm
  rw [hf, invert_uninvert h0]
  · rfl
  have hn := norm_pos_iff.2 h0
  have h1 : |R| + 4 ≤ (10 * ‖z‖)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity)]
    calc 10 * ‖z‖ ≤ 10 * (10 * (|R| + 4))⁻¹ := by
          gcongr; exact mem_closedBall_zero_iff.1 hz
      _ = _ := by field_simp
  have h2 : (10 * ‖z‖)⁻¹ ≤ ‖uninvert z‖ + ‖spot‖ :=
    norm_uninvert_sub z ▸ norm_sub_le (uninvert z) spot
  linarith [le_abs_self R, norm_spot_le]

theorem conjInvert_conjInvert {f g : E4 → E4} (hgf : ∀ y, g (f y) = y) (hg : g spot = spot)
    (z : E4) : conjInvert g (conjInvert f z) = z := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp [conjInvert]
  have hne : f (uninvert z) ≠ spot := fun e =>
    uninvert_ne_spot h0 (by rw [← hgf (uninvert z), e, hg])
  simp only [conjInvert, if_neg h0, if_neg (invert_ne_zero hne), uninvert_invert hne, hgf,
    invert_uninvert h0]

theorem contDiff_conjInvert {f : E4 → E4} (hfs : ContDiff ℝ ∞ f)
    (hinj : ∀ y, f y = spot → y = spot) {R : ℝ} (hf : ∀ y, R ≤ ‖y‖ → f y = y) :
    ContDiff ℝ ∞ (conjInvert f) := contDiff_iff_contDiffAt.2 fun z => by
  rcases eq_or_ne z 0 with rfl | h0
  · exact contDiffAt_id.congr_of_eventuallyEq (conjInvert_eventuallyEq_zero hf)
  refine ContDiffAt.congr_of_eventuallyEq (f := invert ∘ f ∘ uninvert) ?_
    (by filter_upwards [isOpen_ne.mem_nhds h0] with w hw using if_neg hw)
  exact (contDiffAt_invert fun e => uninvert_ne_spot h0 (hinj _ e)).comp z
    (hfs.contDiffAt.comp z (contDiffAt_uninvert h0))

/-- The inversion carries a diffeomorphism fixed near infinity and the spot to one of `ℝ⁴`. -/
theorem exists_conjInvert (f : E4 ≃ₘ[ℝ] E4) {R : ℝ} (hf : ∀ y, R ≤ ‖y‖ → f y = y)
    (hs : f spot = spot) : ∃ g : E4 ≃ₘ[ℝ] E4, ⇑g = conjInvert f := by
  have hs' : f.symm spot = spot := by
    conv_lhs => rw [← hs]
    exact f.symm_apply_apply spot
  have hf' : ∀ y, R ≤ ‖y‖ → f.symm y = y := fun y hy => by
    conv_lhs => rw [← hf y hy]
    exact f.symm_apply_apply y
  refine ⟨{
    toFun := conjInvert f
    invFun := conjInvert f.symm
    left_inv := conjInvert_conjInvert f.symm_apply_apply hs'
    right_inv := conjInvert_conjInvert f.apply_symm_apply hs
    contMDiff_toFun := (contDiff_conjInvert f.contMDiff.contDiff
      (fun y e => f.injective (e.trans hs.symm)) hf).contMDiff
    contMDiff_invFun := (contDiff_conjInvert f.symm.contMDiff.contDiff
      (fun y e => f.symm.injective (e.trans hs'.symm)) hf').contMDiff }, rfl⟩

/-- The slice of the hypersurface, shifted along the rays, inverted, is a graph. -/
theorem exists_graphMove :
    ∃ g : E4 ≃ₘ[ℝ] E4, (∀ z : E4, 9 / 5 ≤ ‖z‖ → g z = z) ∧
      ∀ z, (g z 3 = 0 ∧ g z 2 + graphHeight (g z) = 0) ↔
        z ≠ 0 ∧ uninvert z 3 = 0 ∧ uninvert z ∈ cappedSphere := by
  obtain ⟨τ₀, s₀, hom₀, mem₀, eq₀⟩ := exists_cappedRadius
  obtain ⟨τ₁, s₁, hom₁, mem₁, eq₁⟩ := exists_graphRadius
  obtain ⟨f, hray, hlevel, hfix, δ, R, -, hout⟩ := Manifold.exists_radialShift s₀ s₁ hom₀ hom₁
    (fun y hy => (mem₀ y hy).1) fun y hy => (mem₁ y hy).1
  have hfix' : ∀ y, ‖y - spot‖ ≤ 1 / 18 → f y = y := fun y hy => by
    obtain ⟨c, hc, h0, h1⟩ := exists_common_point hy
    exact hfix y (by rw [← hom₀ y c hc, ← hom₁ y c hc, eq₀ _ h0, eq₁ _ h1])
  obtain ⟨g, hg⟩ := exists_conjInvert f (fun y hy => hout y (Or.inr hy))
    (hfix' spot (by rw [sub_self, norm_zero]; norm_num))
  refine ⟨g, fun z hz => ?_, fun z => ?_⟩
  · have h0 : z ≠ 0 := fun e => by rw [e, norm_zero] at hz; norm_num at hz
    rw [hg, conjInvert, if_neg h0, hfix', invert_uninvert h0]
    rw [norm_uninvert_sub, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  rcases eq_or_ne z 0 with rfl | h0
  · simp [hg, conjInvert, graphHeight]
  rw [hg, conjInvert, if_neg h0]
  simp only [ne_eq, h0, not_false_eq_true, true_and]
  set y := uninvert z
  have hy0 : f y ≠ spot := fun e => uninvert_ne_spot h0
    (f.injective (e.trans (hfix' spot (by rw [sub_self, norm_zero]; norm_num)).symm))
  rw [← uninvert_mem_graphSphere_iff (invert_ne_zero hy0), uninvert_invert hy0]
  have hn : ‖f y - spot‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy0)
  have e3 : invert (f y) 3 = 0 ↔ f y 3 = 0 := by
    have e : invert (f y) 3 = (10 * ‖f y - spot‖ ^ 2)⁻¹ * f y 3 := by
      rw [invert, PiLp.smul_apply, PiLp.sub_apply, spot_apply.2.2.2, sub_zero, smul_eq_mul]
    simp [e, hn]
  obtain ⟨c, hc, hcy⟩ := hray y
  have e3' : f y 3 = 0 ↔ y 3 = 0 := by simp [hcy, hc.ne']
  rw [e3, e3']
  refine and_congr_right fun _ => ?_
  rcases eq_or_ne y 0 with hy | hy
  · rw [show f y = y from hcy.trans (by rw [hy, smul_zero]), hy]
    refine iff_of_false (fun h => ?_) zero_notMem_cappedSphere
    have : graphLevel 0 = 0 := h
    rw [graphLevel_zero] at this
    norm_num at this
  have hfy : f y ≠ 0 := hcy ▸ smul_ne_zero hc.ne' hy
  have key : ∀ {T : Set E4} {τ : E4 → ℝ},
      (∀ y : E4, y ≠ 0 → 0 < τ y ∧ (τ y / ‖y‖) • y ∈ T) → (∀ x ∈ T, τ x = ‖x‖) →
      ∀ x : E4, x ≠ 0 → (x ∈ T ↔ ‖x‖ = τ x) := fun hmem heq x hx =>
    ⟨fun h => (heq x h).symm, fun h => by
      have := (hmem x hx).2
      rwa [← h, div_self (norm_ne_zero_iff.2 hx), one_smul] at this⟩
  rw [key mem₁ eq₁ _ hfy, key mem₀ eq₀ _ hy, ← hlevel y hy, hcy, hom₁ y c hc]

/-- **The capped handle is moved to the flat disc** by a diffeomorphism supported in the open
unit ball. -/
theorem exists_flattening :
    ∃ F : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) F ∧
      (∃ C : Set E4, IsCompact C ∧ C ⊆ ball 0 1 ∧ ∀ x ∉ C, F x = x) ∧
      F '' cappedSet = flatDisc := by
  obtain ⟨g, hgfix, hg⟩ := exists_graphMove
  obtain ⟨H, hH⟩ := exists_graphShear
  obtain ⟨Θ, -, κ, -, hΘ, -⟩ := exists_isRadialChange (a := 11 / 20) (b := 11 / 40)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨Θ', hΘ's, hinv⟩ := hΘ.supported.exists_inverse
  obtain ⟨C, hC, hCb, hCfix⟩ := hΘ.supported.2.2.2
  let P : E4 ≃ₘ[ℝ] E4 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := (hΘ.supported.contDiff 1).contMDiff
      contMDiff_invFun := (hΘ's.contDiff 1).contMDiff }
  let S : E4 ≃ₘ[ℝ] E4 := (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)).toDiffeomorph
  let F : E4 ≃ₘ[ℝ] E4 := ((P.trans S).trans (g.trans H)).trans S.symm
  have hF : ∀ z, F z = (2 : ℝ)⁻¹ • H (g ((2 : ℝ) • Θ 1 z)) := fun z => rfl
  have hplane : ∀ w : E4, ((H w) 2 = 0 ∧ (H w) 3 = 0) ↔ (w 3 = 0 ∧ w 2 + graphHeight w = 0) :=
    fun w => by
    have e : H w 2 = w 2 + graphHeight w ∧ H w 3 = w 3 := by simp [hH]
    rw [e.1, e.2, and_comm]
  have hfixed : ∀ z ∉ C ∪ closedBall 0 (9 / 10), F z = z := fun z hz => by
    rw [mem_union, not_or, mem_closedBall_zero_iff, not_le] at hz
    have h2 : 9 / 5 ≤ ‖(2 : ℝ) • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg two_pos.le]; linarith
    have h3 : graphHeight ((2 : ℝ) • z) = 0 := by
      rw [graphHeight, Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_div]
    rw [hF, hCfix 1 z hz.1, hgfix _ h2, hH, h3, zero_smul, add_zero, inv_smul_smul₀ two_ne_zero]
  have hCK : C ∪ closedBall 0 (9 / 10) ⊆ ball (0 : E4) 1 :=
    union_subset hCb (closedBall_subset_ball (by norm_num))
  have hball : ∀ z : E4, ‖F z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    constructor <;> intro h <;> by_contra h1
    · rw [hfixed z fun hm => h1 (mem_ball_zero_iff.1 (hCK hm)).le] at h
      exact h1 h
    · have := hfixed (F z) fun hm => h1 (mem_ball_zero_iff.1 (hCK hm)).le
      rw [F.injective this] at h1
      exact h1 h
  have hcap : ∀ z : E4, ‖z‖ ≤ 1 → (F z 2 = 0 ∧ F z 3 = 0 ↔ z ∈ cappedSet) := fun z hz => by
    rw [hF]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, two_ne_zero, false_or]
    rw [hplane, hg]
    rcases le_or_gt ‖z‖ (11 / 20) with h | h
    · have e : (2 : ℝ) • Θ 1 z = z := by
        rw [hΘ.apply_of_le z h, smul_smul]
        norm_num
      rw [e, mem_cappedSet_iff]
      simp [hz]
    -- out here all three are the plane of the disc
    have hz0 : z ≠ 0 := fun e => by rw [e, norm_zero] at h; norm_num at h
    have hn := norm_pos_iff.2 hz0
    obtain ⟨c, hc, hcz, hk⟩ : ∃ c : ℝ, 0 < c ∧ (2 : ℝ) • Θ 1 z = c • z ∧ 11 / 20 ≤ c * ‖z‖ := by
      have hκ := hΘ.mapsTo (show ‖z‖ ∈ Icc (11 / 20) 1 from ⟨h.le, hz⟩)
      have e := hΘ.apply_smul ‖z‖ (norm_nonneg z) (‖z‖⁻¹ • z) (by simp [norm_smul, hn.ne'])
      rw [smul_inv_smul₀ hn.ne', smul_smul] at e
      refine ⟨2 * (κ ‖z‖ * ‖z‖⁻¹), mul_pos two_pos (mul_pos ?_ (inv_pos.2 hn)),
        by rw [e, smul_smul], ?_⟩
      · linarith [hκ.1]
      · rw [mul_assoc, inv_mul_cancel_right₀ hn.ne']
        linarith [hκ.1]
    rw [hcz, mem_cappedSet_iff]
    have key : ∀ w : E4, 1 / 2 ≤ ‖w‖ →
        (uninvert w 3 = 0 ∧ uninvert w ∈ cappedSphere ↔ w 3 = 0 ∧ w 2 = 0) := fun w hw => by
      have hw0 : ‖w‖ ≠ 0 := by linarith
      have hd : ‖uninvert w - spot‖ ≤ 1 / 5 := by
        rw [norm_uninvert_sub, one_div]
        exact inv_anti₀ (by norm_num) (by linarith)
      have e3 : uninvert w 3 = 0 ↔ w 3 = 0 := by simp [uninvert, spot, hw0]
      rw [e3]
      refine and_congr_right fun h3 => ?_
      rw [mem_cappedSphere_iff_of_near (e3.2 h3) hd]
      simp [uninvert, spot, hw0]
    have hcn : 1 / 2 ≤ ‖c • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]; linarith
    rw [key _ hcn, key z (by linarith)]
    simp [hc.ne', hz0, hz]
  have himg : F '' cappedSet = flatDisc := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 := (norm_le_one_of_mem_cappedSet hz).2
      exact ⟨(hball z).2 h1, (hcap z h1).2 hz⟩
    · rintro ⟨h1, h23⟩
      obtain ⟨z, rfl⟩ := F.surjective w
      exact ⟨z, (hcap z ((hball z).1 h1)).1 h23, rfl⟩
  refine ⟨F, TurnedPlane.preserves_of_eventuallyEq F (a := (2 : ℝ) • EuclideanSpace.single 0 1) ?_,
    ⟨_, hC.union (isCompact_closedBall _ _), hCK, hfixed⟩, himg⟩
  filter_upwards [(isClosed_closedBall (x := (0 : E4)) (ε := 1)).isOpen_compl.mem_nhds
    (show (2 : ℝ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ (closedBall (0 : E4) 1)ᶜ by
      simp [norm_smul])] with z hz
  exact hfixed z fun hm => hz (ball_subset_closedBall (hCK hm))

/-- **The open capped handle is connected.** -/
theorem isPreconnected_cappedSet_interior : IsPreconnected (cappedSet \ {z | ‖z‖ = 1}) := by
  obtain ⟨F, -, ⟨C, -, hCb, hfix⟩, himg⟩ := exists_flattening
  have hsph : ∀ z, ‖F z‖ = 1 ↔ ‖z‖ = 1 := fun z => by
    constructor <;> intro h
    · have := hfix (F z) fun hm => (mem_ball_zero_iff.1 (hCb hm)).ne h
      rwa [F.injective this] at h
    · rwa [hfix z fun hm => (mem_ball_zero_iff.1 (hCb hm)).ne h]
  have e : cappedSet \ {z | ‖z‖ = 1} = F.symm '' (ball 0 1 ∩ {x | x 2 = 0 ∧ x 3 = 0}) := by
    ext z
    have hm : z ∈ cappedSet ↔ F z ∈ flatDisc := by
      rw [← himg]; exact (F.injective.mem_set_image).symm
    refine ⟨fun ⟨hz, hne⟩ => ?_, ?_⟩
    · obtain ⟨h1, h23⟩ := hm.1 hz
      exact ⟨F z, ⟨mem_ball_zero_iff.2 (h1.lt_of_ne fun e => hne ((hsph z).1 e)), h23⟩,
        F.symm_apply_apply z⟩
    · rintro ⟨x, ⟨hx, h23⟩, rfl⟩
      rw [mem_ball_zero_iff] at hx
      refine ⟨hm.2 ?_, fun e => ?_⟩
      · rw [F.apply_symm_apply]
        exact ⟨hx.le, h23⟩
      · have := (hsph _).2 e
        rw [F.apply_symm_apply] at this
        exact hx.ne this
  rw [e]
  refine ((convex_ball _ _).inter ?_).isPreconnected.image _ F.symm.continuous.continuousOn
  intro x hx y hy a b _ _ _
  simp_all

end Lasagna.StandardHandle

end
