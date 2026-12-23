/-
Turning the normal plane of a flattened ball so that the field is constant.
-/
import Canon.Lemmas.Lasagna.DotSlide.Graph
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A ball on a framed sheet

A ball which meets a surface in the flat disc, with the positive bases and the field of the great
circle on the boundary of the disc, is carried by a motion which fixes the points of the surface
to a sheet chart: the field, read in the ball, is turned to `e₂` in the normal planes, which can be
done relative to the circle as the disc is simply connected.

## Main results

* `Lasagna.DotSlide.exists_twist`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric

noncomputable section

namespace Lasagna.DotSlide

/-- An injective linear map which keeps the plane has nonzero determinant on it. -/
theorem planeDet_ne_zero {L : Space →ₗ[ℝ] Space} (hinj : Injective L)
    (h : ∀ a ∈ flatPlane, L a ∈ flatPlane) :
    planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) ≠ 0 := fun e => by
  have h0 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
  have h1 : EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
  obtain ⟨p, hp, hpe⟩ := exists_preimage_mem hinj h h0
  obtain ⟨q, hq, hqe⟩ := exists_preimage_mem hinj h h1
  have e2 := planeDet_map L hp hq
  rw [hpe, hqe, e, zero_mul] at e2
  simp [planeDet] at e2

/-- Differentiable maps equal on the closed unit ball have the same differentials there. -/
theorem fderiv_eq_of_eqOn_closedBall {f g : Space → Space} {x : Space}
    (hx : x ∈ closedBall (0 : Space) 1) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (h : EqOn f g (closedBall 0 1)) :
    fderiv ℝ f x = fderiv ℝ g x := by
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : Space) 1) x :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ x hx
  rw [← fderivWithin_eq_fderiv hu hf, ← fderivWithin_eq_fderiv hu hg, fderivWithin_congr' h hx]

/-- A continuous logarithm of a smooth function is smooth. -/
theorem contDiff_of_exp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f L : E → ℂ}
    (hL : Continuous L) (hf : ContDiff ℝ ∞ f) (h : ∀ x, Complex.exp (L x) = f x) :
    ContDiff ℝ ∞ L := contDiff_iff_contDiffAt.2 fun x₀ => by
  have h0 : f x₀ ≠ 0 := h x₀ ▸ Complex.exp_ne_zero _
  have hev : ∀ᶠ x in 𝓝 x₀, L x = Complex.log (f x / f x₀) + L x₀ := by
    have hc : Continuous fun x => (L x - L x₀).im :=
      Complex.continuous_im.comp (hL.sub continuous_const)
    filter_upwards [hc.continuousAt.eventually_mem (Ioo_mem_nhds
      (by simp [Real.pi_pos] : -Real.pi < (L x₀ - L x₀).im)
      (by simp [Real.pi_pos] : (L x₀ - L x₀).im < Real.pi))] with x hx
    rw [← h x, ← h x₀, ← Complex.exp_sub, Complex.log_exp hx.1 hx.2.le, sub_add_cancel]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hs : f x₀ / f x₀ ∈ Complex.slitPlane := by
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  exact (ContDiffAt.comp x₀ ((Complex.contDiffAt_log (n := ∞) hs).restrict_scalars ℝ)
    (hf.contDiffAt.div_const (f x₀))).add contDiffAt_const

/-- The point of the great circle at an angle. -/
def circlePoint (t : ℝ) : Space := !₂[Real.cos t, Real.sin t, 0, 0]

theorem circlePoint_mem (t : ℝ) :
    circlePoint t ∈ sphere (0 : Space) 1 ∧ circlePoint t ∈ flatPlane := by
  refine ⟨?_, by simp [mem_flatPlane, circlePoint]⟩
  simp [circlePoint, EuclideanSpace.norm_eq, Fin.sum_univ_four]

/-- The points of the plane on the sphere are on the great circle. -/
theorem exists_circlePoint_eq {x : Space} (hx : x ∈ sphere (0 : Space) 1) (hxP : x ∈ flatPlane) :
    ∃ t, circlePoint t = x := by
  set z : ℂ := ⟨x 0, x 1⟩ with hz
  have hn : ‖z‖ = 1 := by
    have h1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_four, hxP.1, hxP.2] using h1
  have h0 : z ≠ 0 := fun h => by simp [h] at hn
  refine ⟨z.arg, ?_⟩
  have hc : Real.cos z.arg = x 0 := by
    rw [Complex.cos_arg h0, hn, div_one]
  have hs : Real.sin z.arg = x 1 := by
    rw [Complex.sin_arg, hn, div_one]
  ext i
  fin_cases i <;> simp [circlePoint, hc, hs, hxP.1, hxP.2]

/-- A smooth function without zeros on the disc, one on its circle, has an argument vanishing on
the circle. -/
theorem exists_angle {ρ : ℝ} {z : Space → ℂ}
    (hz : ContDiffOn ℝ ∞ z (ball 0 ρ)) (h0 : ∀ x ∈ ball (0 : Space) ρ, z x ≠ 0)
    (h1 : ∀ x ∈ sphere (0 : Space) 1, x ∈ flatPlane → z x = 1) {r : ℝ} (hr : 1 < r) (hrρ : r < ρ) :
    ∃ (θ : Space → ℝ), ContDiff ℝ ∞ θ ∧ (∀ x ∈ sphere (0 : Space) 1, x ∈ flatPlane → θ x = 0) ∧
      ∀ x ∈ closedBall (0 : Space) r, ∃ s : ℝ, 0 < s ∧ (z x).re = s * Real.cos (θ x) ∧
        (z x).im = s * Real.sin (θ x) := by
  let χ : ContDiffBump (0 : Space) := ⟨r, ρ, zero_le_one.trans_lt hr, hrρ⟩
  let g : Space → Space := fun x => χ x • x
  have hg : ContDiff ℝ ∞ g := χ.contDiff.smul contDiff_id
  have hgB : ∀ x, g x ∈ ball (0 : Space) ρ := fun x => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hx : ‖x‖ < ρ
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) hx
    · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.1 hx), zero_mul]
      exact (zero_le_one.trans hr.le).trans_lt hrρ
  have hgr : ∀ x ∈ closedBall (0 : Space) r, g x = x := fun x hx => by
    simp [g, χ.one_of_mem_closedBall hx]
  have hzg : ContDiff ℝ ∞ fun x => z (g x) := hz.comp_contDiff hg hgB
  obtain ⟨L, hL, hexp⟩ :=
    CircleLog.exists_continuous_log (fun x => z (g x)) hzg.continuous fun x => h0 _ (hgB x)
  have hLs := contDiff_of_exp_eq hL hzg hexp
  have hcirc : ∀ t, Complex.exp (L (circlePoint t)) = 1 := fun t => by
    rw [hexp, hgr _ ((sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.le))
      (circlePoint_mem t).1), h1 _ (circlePoint_mem t).1 (circlePoint_mem t).2]
  have hconst : ∀ t, L (circlePoint t) = L (circlePoint 0) := fun t => by
    refine isPreconnected_univ.constant_of_mapsTo
      (T := (AddSubgroup.zmultiples (2 * Real.pi * Complex.I : ℂ) : Set ℂ))
      (isDiscrete_iff_discreteTopology.2
        (NormedSpace.discreteTopology_zmultiples (2 * Real.pi * Complex.I : ℂ)))
      (f := fun t => L (circlePoint t)) ?_ (fun s _ => ?_) (mem_univ t) (mem_univ 0)
    · exact (hL.comp (by unfold circlePoint; fun_prop)).continuousOn
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hcirc s)
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [zsmul_eq_mul]; exact hn.symm⟩
  refine ⟨fun x => (L x - L (circlePoint 0)).im,
    Complex.imCLM.contDiff.comp (hLs.sub contDiff_const), fun x hx hxP => ?_, fun x hx => ?_⟩
  · obtain ⟨t, rfl⟩ := exists_circlePoint_eq hx hxP
    simp [hconst t]
  · have e : Complex.exp (L x - L (circlePoint 0)) = z x := by
      rw [Complex.exp_sub, hexp, hcirc, div_one, hgr x hx]
    refine ⟨Real.exp ((L x - L (circlePoint 0)).re), Real.exp_pos _, ?_, ?_⟩
    · rw [← e, Complex.exp_re]
    · rw [← e, Complex.exp_im]

/-- The turn of the last two coordinates by `t` times the angle `α`. -/
def normalTurn (α : Space → ℝ) (t : ℝ) (x : Space) : Space :=
  !₂[x 0, x 1, Real.cos (t * α x) * x 2 - Real.sin (t * α x) * x 3,
    Real.sin (t * α x) * x 2 + Real.cos (t * α x) * x 3]

theorem normalTurn_zero (α : Space → ℝ) (x : Space) : normalTurn α 0 x = x := by
  ext i
  fin_cases i <;> simp [normalTurn]

theorem planeFoot_normalTurn (α : Space → ℝ) (t : ℝ) (x : Space) :
    planeFoot (normalTurn α t x) = planeFoot x := by
  ext i
  fin_cases i <;> simp [normalTurn, planeFoot]

theorem norm_normalTurn (α : Space → ℝ) (t : ℝ) (x : Space) : ‖normalTurn α t x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg _ ?_
  simp [normalTurn, Fin.sum_univ_four]
  linear_combination (x 2 ^ 2 + x 3 ^ 2) * Real.cos_sq_add_sin_sq (t * α x)

theorem normalTurn_of_mem (α : Space → ℝ) (t : ℝ) {x : Space} (hx : x ∈ flatPlane) :
    normalTurn α t x = x := by
  ext i
  fin_cases i <;> simp [normalTurn, hx.1, hx.2]

/-- Where the angle is kept, turning back undoes turning. -/
theorem normalTurn_neg (α : Space → ℝ) (t : ℝ) (x : Space)
    (h : α (normalTurn α t x) = α x) : normalTurn α (-t) (normalTurn α t x) = x := by
  have hcs := Real.cos_sq_add_sin_sq (t * α x)
  ext i
  unfold normalTurn at h ⊢
  rw [h]
  fin_cases i <;> simp
  · linear_combination x 2 * hcs
  · linear_combination x 3 * hcs

theorem contDiff_normalTurn {α : Space → ℝ} (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (uncurry (normalTurn α)) := by
  have hx : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun q : ℝ × Space => q.1 * α q.2 :=
    contDiff_fst.mul (hα.comp contDiff_snd)
  have hc := Real.contDiff_cos.comp ha
  have hs := Real.contDiff_sin.comp ha
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [uncurry, normalTurn] using hx 0
  · simpa [uncurry, normalTurn] using hx 1
  · simpa [uncurry, normalTurn] using (hc.mul (hx 2)).sub (hs.mul (hx 3))
  · simpa [uncurry, normalTurn] using (hs.mul (hx 2)).add (hc.mul (hx 3))

/-- At a point of the plane the differential turns the last two coordinates. -/
theorem fderiv_normalTurn {α : Space → ℝ} (hα : ContDiff ℝ ∞ α) (t : ℝ) {x : Space}
    (hx : x ∈ flatPlane) (v : Space) :
    fderiv ℝ (normalTurn α t) x v = !₂[v 0, v 1,
      Real.cos (t * α x) * v 2 - Real.sin (t * α x) * v 3,
      Real.sin (t * α x) * v 2 + Real.cos (t * α x) * v 3] := by
  have hd : DifferentiableAt ℝ (normalTurn α t) x :=
    (((contDiff_normalTurn hα).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) x)
  have hi : ∀ i, fderiv ℝ (normalTurn α t) x v i =
      fderiv ℝ (fun y => normalTurn α t y i) x v := fun i => by
    have e := ((EuclideanSpace.proj i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    exact (congrArg (fun L : Space →L[ℝ] ℝ => L v) e).symm
  have hp : ∀ i, HasFDerivAt (fun y : Space => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have ha : HasFDerivAt (fun y => t * α y) (fderiv ℝ (fun y => t * α y) x) x :=
    ((contDiff_const.mul hα).differentiable (by simp) x).hasFDerivAt
  ext i
  rw [hi]
  fin_cases i <;> simp only [normalTurn]
  · simp [(hp 0).fderiv]
  · simp [(hp 1).fderiv]
  · simp [((ha.cos.fun_mul (hp 2)).fun_sub (ha.sin.fun_mul (hp 3))).fderiv, hx.1, hx.2]
  · simp [((ha.sin.fun_mul (hp 2)).fun_add (ha.cos.fun_mul (hp 3))).fderiv, hx.1, hx.2]

/-- The supported turn whose angle is `θ` of the foot near the closed ball of radius `r₀`. -/
theorem exists_normalTurn_family {θ : Space → ℝ} (hθ : ContDiff ℝ ∞ θ) {r₀ ρ : ℝ} (h0 : 0 ≤ r₀)
    (hr : r₀ < ρ) :
    ∃ α : Space → ℝ, ContDiff ℝ ∞ α ∧
      Manifold.IsSupportedFamily (ball 0 ρ) (normalTurn α) ∧
      ∀ x ∈ closedBall (0 : Space) r₀, α x = θ (planeFoot x) := by
  obtain ⟨r₁, h01, h1ρ⟩ := exists_between hr
  have hden : 0 < r₁ ^ 2 - r₀ ^ 2 := by nlinarith
  let α : Space → ℝ := fun x =>
    Real.smoothTransition ((r₁ ^ 2 - ‖x‖ ^ 2) / (r₁ ^ 2 - r₀ ^ 2)) * θ (planeFoot x)
  have hα : ContDiff ℝ ∞ α :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)).mul
      (hθ.comp planeProj.contDiff)
  have hinv : ∀ t x, α (normalTurn α t x) = α x := fun t x => by
    simp only [α, norm_normalTurn, planeFoot_normalTurn]
  have hout : ∀ x ∉ closedBall (0 : Space) r₁, α x = 0 := fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp only [α]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_pow_left₀ (h0.trans h01.le) hx.le _))
          hden.le), zero_mul]
  refine ⟨α, hα, ⟨contDiff_normalTurn hα, normalTurn_zero α,
    ⟨fun t => normalTurn α (-t), (contDiff_normalTurn hα).comp (contDiff_fst.neg.prodMk contDiff_snd),
      fun t x => ⟨normalTurn_neg α t x (hinv t x), ?_⟩⟩,
    closedBall 0 r₁, isCompact_closedBall _ _, closedBall_subset_ball h1ρ, fun t x hx => ?_⟩,
    fun x hx => ?_⟩
  · simpa using normalTurn_neg α (-t) x (hinv (-t) x)
  · ext i
    fin_cases i <;> simp [normalTurn, hout x hx]
  · rw [mem_closedBall_zero_iff] at hx
    simp only [α]
    rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [one_le_div hden]
    exact sub_le_sub le_rfl (pow_le_pow_left₀ (norm_nonneg x) hx _)

variable {S : SurfaceInSpace} {O U : Set Space} {φ Φ : Space → Space} {B : Set Space}

/-- A flattened ball read in a sheet chart at one of its points of the plane. -/
private theorem exists_transition (hO : IsOpen O) (hOb : ∀ y ∈ O, y ∉ S.boundary) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ B) (hΦd : ∀ x ∈ B, Bijective (fderiv ℝ Φ x)) (hΦO : MapsTo Φ B O)
    (hΦm : ∀ x ∈ B, Φ x ∈ S.carrier ↔ x ∈ flatPlane) {x : Space} (hx : x ∈ B)
    (hxP : x ∈ flatPlane) :
    ∃ (Ψ : Space → Space) (V : Set Space) (H : Space → Space) (N : Set Space),
      IsSheetChart S O Ψ V ∧ IsOpen N ∧ x ∈ N ∧ N ⊆ B ∧ ContDiffOn ℝ ∞ H N ∧
      ∀ y ∈ N, y ∈ flatPlane → H y ∈ V ∧ H y ∈ flatPlane ∧ Ψ (H y) = Φ y ∧
        fderiv ℝ Φ y = (fderiv ℝ Ψ (H y)).comp (fderiv ℝ H y) ∧
        Injective (fderiv ℝ H y) ∧ (∀ a ∈ flatPlane, fderiv ℝ H y a ∈ flatPlane) ∧
        (⟨Φ y, fderiv ℝ Ψ (H y) planeNormal⟩ : TangentBundle (𝓡 4) Space) ∈ S.normal := by
  obtain ⟨Ψ, V, hΨ, h0V, hΨ0, hΨn⟩ :=
    exists_sheetChart S hO ((hΦm x hx).2 hxP) (hΦO hx) (hOb _ (hΦO hx))
  obtain ⟨hVo, hinv⟩ :=
    Manifold.contDiffOn_invFunOn_of_bijective_fderiv hΨ.isOpen hΨ.contDiffOn hΨ.injOn
      hΨ.bijective_fderiv
  set N : Set Space := B ∩ Φ ⁻¹' (Ψ '' V)
  have hN : IsOpen N := hΦ.continuousOn.isOpen_inter_preimage hB hVo
  set H : Space → Space := fun y => invFunOn Ψ V (Φ y)
  have hH : ContDiffOn ℝ ∞ H N := hinv.comp (hΦ.mono inter_subset_left) fun y hy => hy.2
  have hΨH : ∀ y ∈ N, Ψ (H y) = Φ y := fun y hy => invFunOn_eq hy.2
  have hHV : ∀ y ∈ N, H y ∈ V := fun y hy => invFunOn_mem hy.2
  have hHP : ∀ y ∈ N, y ∈ flatPlane → H y ∈ flatPlane := fun y hy hyP => by
    rw [← hΨ.mem_iff _ (hHV y hy), hΨH y hy]
    exact (hΦm y hy.1).2 hyP
  refine ⟨Ψ, V, H, N, hΨ, hN, ⟨hx, 0, h0V, hΨ0⟩, inter_subset_left, hH, fun y hy hyP => ?_⟩
  have hHd : DifferentiableAt ℝ H y :=
    (hH.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  have e : fderiv ℝ Φ y = (fderiv ℝ Ψ (H y)).comp (fderiv ℝ H y) := by
    rw [← fderiv_comp y (hΨ.differentiableAt (hHV y hy)) hHd]
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [hN.mem_nhds hy] with z hz using (hΨH z hz).symm
  refine ⟨hHV y hy, hHP y hy hyP, hΨH y hy, e, fun v w h => (hΦd y hy.1).1 ?_, fun a ha => ?_,
    hΨH y hy ▸ hΨn _ (hHV y hy) (hHP y hy hyP)⟩
  · rw [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]
  · refine fderiv_mem_of_mapsTo hHd hyP ?_ ha
    filter_upwards [hN.mem_nhds hy] with z hz using hHP z hz

/-- The positive bases of a flattened ball are those of the plane when one of them is. -/
private theorem frames_iff_of_flattened (hO : IsOpen O) (hOb : ∀ y ∈ O, y ∉ S.boundary)
    (hB : IsOpen B) (hBc : Convex ℝ B) (hΦ : ContDiffOn ℝ ∞ Φ B)
    (hΦd : ∀ x ∈ B, Bijective (fderiv ℝ Φ x)) (hΦO : MapsTo Φ B O)
    (hΦm : ∀ x ∈ B, Φ x ∈ S.carrier ↔ x ∈ flatPlane) {p a b : Space} (hp : p ∈ B)
    (hpP : p ∈ flatPlane) (hab : 0 < planeDet a b)
    (hq : ((⟨Φ p, fderiv ℝ Φ p a⟩, ⟨Φ p, fderiv ℝ Φ p b⟩) :
      TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ S.frames)
    {x : Space} (hx : x ∈ B) (hxP : x ∈ flatPlane) (v w : Space) :
    ((⟨Φ x, v⟩, ⟨Φ x, w⟩) : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ S.frames ↔
      ∃ a ∈ flatPlane, ∃ b ∈ flatPlane,
        fderiv ℝ Φ x a = v ∧ fderiv ℝ Φ x b = w ∧ 0 < planeDet a b := by
  choose Ψ V H N hΨ hN hxN hNB hH hloc using fun y : ↥(B ∩ (flatPlane : Set Space)) =>
    exists_transition hO hOb hB hΦ hΦd hΦO hΦm y.2.1 y.2.2
  -- the sign of the transition
  set σ : ↥(B ∩ (flatPlane : Set Space)) → Space → ℝ := fun y z =>
    planeDet (fderiv ℝ (H y) z (EuclideanSpace.single 0 1))
      (fderiv ℝ (H y) z (EuclideanSpace.single 1 1))
  have key : ∀ y, ∀ z ∈ N y, z ∈ flatPlane → ∀ v w : Space,
      ((⟨Φ z, v⟩, ⟨Φ z, w⟩) : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ S.frames ↔
        ∃ a ∈ flatPlane, ∃ b ∈ flatPlane,
          fderiv ℝ Φ z a = v ∧ fderiv ℝ Φ z b = w ∧ 0 < σ y z * planeDet a b := by
    intro y z hz hzP v w
    obtain ⟨hV, hP', hΨH, hD, hinj, hmem, -⟩ := hloc y z hz hzP
    rw [← hΨH, (hΨ y).frames_iff _ hV hP', hD]
    constructor
    · rintro ⟨a', ha', b', hb', rfl, rfl, hdet⟩
      obtain ⟨a, ha, rfl⟩ :=
        exists_preimage_mem (L := (fderiv ℝ (H y) z : Space →ₗ[ℝ] Space)) hinj hmem ha'
      obtain ⟨b, hb, rfl⟩ :=
        exists_preimage_mem (L := (fderiv ℝ (H y) z : Space →ₗ[ℝ] Space)) hinj hmem hb'
      rw [planeDet_map _ ha hb] at hdet
      exact ⟨a, ha, b, hb, rfl, rfl, hdet⟩
    · rintro ⟨a, ha, b, hb, rfl, rfl, hdet⟩
      refine ⟨_, hmem a ha, _, hmem b hb, rfl, rfl, ?_⟩
      exact (planeDet_map (fderiv ℝ (H y) z : Space →ₗ[ℝ] Space) ha hb).symm ▸ hdet
  have hσ : ∀ y, ∀ z ∈ N y, z ∈ flatPlane → σ y z ≠ 0 := fun y z hz hzP => by
    obtain ⟨-, -, -, -, hinj, hmem, -⟩ := hloc y z hz hzP
    exact planeDet_ne_zero (L := (fderiv ℝ (H y) z : Space →ₗ[ℝ] Space)) hinj hmem
  have hσc : ∀ y, ContinuousOn (σ y) (N y) := fun y => by
    have h : ∀ (i : Fin 4) (v : Space), ContinuousOn (fun z => fderiv ℝ (H y) z v i) (N y) :=
      fun i v => (EuclideanSpace.proj i).continuous.comp_continuousOn
        (((hH y).continuousOn_fderiv_of_isOpen (hN y) (by simp)).clm_apply continuousOn_const)
    exact ((h 0 _).mul (h 1 _)).sub ((h 1 _).mul (h 0 _))
  set Pos : Set Space := ⋃ y, N y ∩ σ y ⁻¹' Ioi 0
  set Neg : Set Space := ⋃ y, N y ∩ σ y ⁻¹' Iio 0
  have hcover : B ∩ (flatPlane : Set Space) ⊆ Pos ∪ Neg := fun z hz => by
    rcases (hσ ⟨z, hz⟩ z (hxN _) hz.2).lt_or_gt with h | h
    · exact Or.inr (mem_iUnion.2 ⟨⟨z, hz⟩, hxN _, h⟩)
    · exact Or.inl (mem_iUnion.2 ⟨⟨z, hz⟩, hxN _, h⟩)
  -- the two signs exclude each other
  have hexcl : B ∩ (flatPlane : Set Space) ∩ (Pos ∩ Neg) = ∅ := by
    refine eq_empty_of_forall_notMem fun z ⟨hz, hzp, hzn⟩ => ?_
    obtain ⟨y, hy, hyp⟩ := mem_iUnion.1 hzp
    obtain ⟨y', hy', hyn⟩ := mem_iUnion.1 hzn
    have h0 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
    have h1 : EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
    obtain ⟨a, -, b, -, ha, hb, hd⟩ := (key y' z hy' hz.2 _ _).1
      ((key y z hy hz.2 _ _).2 ⟨_, h0, _, h1, rfl, rfl, by simpa [planeDet] using hyp⟩)
    rw [(hΦd z hz.1).1 ha, (hΦd z hz.1).1 hb] at hd
    simp [planeDet] at hd
    exact lt_asymm hd hyn
  have hpos : B ∩ (flatPlane : Set Space) ⊆ Pos := by
    intro z hz
    refine (hcover hz).resolve_right fun hzn => ?_
    have hne := (hBc.inter flatPlane.convex).isPreconnected Pos Neg
      (isOpen_iUnion fun y => (hσc y).isOpen_inter_preimage (hN y) isOpen_Ioi)
      (isOpen_iUnion fun y => (hσc y).isOpen_inter_preimage (hN y) isOpen_Iio) hcover ?_
      ⟨z, hz, hzn⟩
    · rw [hexcl] at hne
      exact not_nonempty_empty hne
    · obtain ⟨a', ha', b', -, ha, hb', hd⟩ := (key ⟨p, hp, hpP⟩ p (hxN _) hpP _ _).1 hq
      rw [(hΦd p hp).1 ha, (hΦd p hp).1 hb'] at hd
      exact ⟨p, ⟨hp, hpP⟩, mem_iUnion.2 ⟨_, hxN _, pos_of_mul_pos_left hd hab.le⟩⟩
  obtain ⟨y, hy, hyp⟩ := mem_iUnion.1 (hpos ⟨hx, hxP⟩)
  rw [key y x hy hxP]
  exact ⟨fun ⟨a, ha, b, hb, h1, h2, h3⟩ => ⟨a, ha, b, hb, h1, h2, pos_of_mul_pos_right h3 hyp.le⟩,
    fun ⟨a, ha, b, hb, h1, h2, h3⟩ => ⟨a, ha, b, hb, h1, h2, mul_pos hyp h3⟩⟩

/-- The field of the surface read in a flattened ball, as a function of the foot. -/
private theorem exists_fieldInBall (hO : IsOpen O) (hOb : ∀ y ∈ O, y ∉ S.boundary) {ρ : ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 ρ)) (hΦd : ∀ x ∈ ball (0 : Space) ρ, Bijective (fderiv ℝ Φ x))
    (hΦO : MapsTo Φ (ball 0 ρ) O)
    (hΦm : ∀ x ∈ ball (0 : Space) ρ, Φ x ∈ S.carrier ↔ x ∈ flatPlane) :
    ∃ n : Space → Space, ContDiffOn ℝ ∞ n (ball 0 ρ) ∧
      ∀ x ∈ ball (0 : Space) ρ, (n x 2 ≠ 0 ∨ n x 3 ≠ 0) ∧
        (⟨Φ (planeFoot x), fderiv ℝ Φ (planeFoot x) (n x)⟩ :
          TangentBundle (𝓡 4) Space) ∈ S.normal := by
  classical
  have hfoot : ∀ x ∈ ball (0 : Space) ρ, planeFoot x ∈ ball (0 : Space) ρ := fun x hx =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_planeFoot_le x) (mem_ball_zero_iff.1 hx))
  have hex : ∀ x ∈ ball (0 : Space) ρ, ∃ a : Space,
      (⟨Φ (planeFoot x), fderiv ℝ Φ (planeFoot x) a⟩ : TangentBundle (𝓡 4) Space) ∈ S.normal :=
    fun x hx => by
      obtain ⟨w, hw⟩ := exists_normal_at ((hΦm _ (hfoot x hx)).2 (planeFoot_mem x))
      obtain ⟨a, rfl⟩ := (hΦd _ (hfoot x hx)).2 w
      exact ⟨a, hw⟩
  choose! n hn using hex
  have hlocal : ∀ x ∈ ball (0 : Space) ρ,
      ContDiffAt ℝ ∞ n x ∧ (n x 2 ≠ 0 ∨ n x 3 ≠ 0) := by
    intro x₀ hx₀
    obtain ⟨Ψ, V, H, N, hΨ, hN, hxN, hNB, hH, hloc⟩ :=
      exists_transition hO hOb isOpen_ball hΦ hΦd hΦO hΦm (hfoot x₀ hx₀) (planeFoot_mem x₀)
    have heq : ∀ x ∈ ball (0 : Space) ρ, planeFoot x ∈ N →
        fderiv ℝ H (planeFoot x) (n x) = planeNormal := by
      intro x hx hxN
      obtain ⟨hV, -, hΨH, hD, -, -, hnor⟩ := hloc _ hxN (planeFoot_mem x)
      refine (hΨ.bijective_fderiv _ hV).1 ?_
      have e : fderiv ℝ Φ (planeFoot x) (n x) = fderiv ℝ Ψ (H (planeFoot x)) planeNormal :=
        eq_of_heq (Bundle.TotalSpace.mk.inj (normal_unique (hn x hx) hnor rfl)).2
      rwa [hD] at e
    obtain ⟨-, -, -, -, hinj, hmem, -⟩ := hloc _ hxN (planeFoot_mem x₀)
    refine ⟨?_, ?_⟩
    · let e₀ : Space ≃L[ℝ] Space := (LinearEquiv.ofBijective
        (fderiv ℝ H (planeFoot x₀) : Space →ₗ[ℝ] Space)
        ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
      have hc : ContDiffAt ℝ ∞ (fun x => fderiv ℝ H (planeFoot x)) x₀ :=
        ((hH.fderiv_of_isOpen hN (m := ∞) (by simp)).contDiffAt (hN.mem_nhds hxN)).comp x₀
          planeProj.contDiff.contDiffAt
      have hi : ContDiffAt ℝ ∞
          (fun x => ContinuousLinearMap.inverse (fderiv ℝ H (planeFoot x)) planeNormal) x₀ :=
        ((contDiffAt_map_inverse e₀).comp x₀ hc).clm_apply contDiffAt_const
      refine hi.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hx₀,
        (hN.preimage planeProj.continuous).mem_nhds hxN] with x hx hxN'
      obtain ⟨-, -, -, -, hinj', -, -⟩ := hloc _ hxN' (planeFoot_mem x)
      let e' : Space ≃L[ℝ] Space := (LinearEquiv.ofBijective
        (fderiv ℝ H (planeFoot x) : Space →ₗ[ℝ] Space)
        ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩).toContinuousLinearEquiv
      have he' : fderiv ℝ H (planeFoot x) = (e' : Space →L[ℝ] Space) := rfl
      rw [he', ContinuousLinearMap.inverse_equiv]
      exact (e'.eq_symm_apply).2 (heq x hx hxN')
    · by_contra hh
      push Not at hh
      have := hmem (n x₀) ⟨hh.1, hh.2⟩
      rw [heq x₀ hx₀ hxN] at this
      simp [mem_flatPlane, planeNormal] at this
  exact ⟨n, fun x hx => (hlocal x hx).1.contDiffWithinAt,
    fun x hx => ⟨(hlocal x hx).2, hn x hx⟩⟩

/-- **Twisting.**  A ball which meets the surface in the flat disc, with the bases and field of
the great circle at the boundary, becomes a sheet chart after a motion which fixes the points of
the surface and the field along the circle. -/
theorem exists_twist (hO : IsOpen O) (hOb : ∀ y ∈ O, y ∉ S.boundary) (hU : IsOpen U)
    (hUb : closedBall (0 : Space) 1 ⊆ U) (hsm : ContDiffOn ℝ ∞ φ U) (hinj : InjOn φ U)
    (hdet : ∀ x ∈ U, 0 < (fderiv ℝ φ x).det) (hφO : φ '' closedBall 0 1 ⊆ O)
    (hmem : ∀ x ∈ closedBall (0 : Space) 1, φ x ∈ S.carrier ↔ x ∈ flatPlane)
    (hfr : ∀ x ∈ sphere (0 : Space) 1, x ∈ flatPlane → ∃ a : Space, 0 < a 0 * x 0 + a 1 * x 1 ∧
      ((⟨φ x, fderiv ℝ φ x a⟩, ⟨φ x, fderiv ℝ φ x !₂[-x 1, x 0, 0, 0]⟩) :
        TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ S.frames)
    (hnor : ∀ x ∈ sphere (0 : Space) 1, x ∈ flatPlane →
      (⟨φ x, fderiv ℝ φ x planeNormal⟩ : TangentBundle (𝓡 4) Space) ∈ S.normal) :
    ∃ (R : ℝ → Space → Space) (Ψ : Space → Space) (W : Set Space),
      Manifold.IsSupportedFamily O R ∧ (∀ t, ∀ y ∈ S.carrier, R t y = y) ∧
      (∀ t, ∀ x ∈ sphere (0 : Space) 1, x ∈ flatPlane →
        fderiv ℝ (R t) (φ x) (fderiv ℝ φ x planeNormal) = fderiv ℝ φ x planeNormal) ∧
      IsSheetChart S O Ψ W ∧ closedBall (0 : Space) 1 ⊆ W ∧
      EqOn (fun x => R 1 (φ x)) Ψ (closedBall 0 1) := by
  obtain ⟨Φ, ρ, hρ, hΦφ, hΦ, hΦinj, hΦd, hΦdet, hΦO, hΦm⟩ :=
    exists_flattened hO hOb hU hUb hsm hinj hdet hφO hmem
  have h1ρ : closedBall (0 : Space) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ
  have hΦd' : ∀ x ∈ ball (0 : Space) ρ, DifferentiableAt ℝ Φ x := fun x hx =>
    (hΦ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hD : ∀ x ∈ closedBall (0 : Space) 1, fderiv ℝ Φ x = fderiv ℝ φ x := fun x hx =>
    fderiv_eq_of_eqOn_closedBall hx (hΦd' x (h1ρ hx))
      ((hsm.contDiffAt (hU.mem_nhds (hUb hx))).differentiableAt (by simp)) hΦφ
  have hcirc := circlePoint_mem 0
  have hc1 := sphere_subset_closedBall hcirc.1
  obtain ⟨a₀, ha₀, hq₀⟩ := hfr _ hcirc.1 hcirc.2
  rw [← hD _ hc1, ← hΦφ hc1] at hq₀
  have hframes : ∀ x ∈ ball (0 : Space) ρ, x ∈ flatPlane → ∀ v w : Space,
      ((⟨Φ x, v⟩, ⟨Φ x, w⟩) : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ S.frames ↔
        ∃ a ∈ flatPlane, ∃ b ∈ flatPlane,
          fderiv ℝ Φ x a = v ∧ fderiv ℝ Φ x b = w ∧ 0 < planeDet a b := fun x hx hxP =>
    frames_iff_of_flattened hO hOb isOpen_ball (convex_ball _ _) hΦ hΦd hΦO hΦm (h1ρ hc1) hcirc.2
      (by
        simp [planeDet, circlePoint] at ha₀ ⊢
        exact ha₀) hq₀ hx hxP
  obtain ⟨n, hn, hnormal⟩ := exists_fieldInBall hO hOb hΦ hΦd hΦO hΦm
  let z : Space → ℂ := fun x => (n x 2 : ℂ) + (n x 3 : ℂ) * Complex.I
  have hz : ContDiffOn ℝ ∞ z (ball 0 ρ) := by
    have h : ∀ i, ContDiffOn ℝ ∞ (fun x => (n x i : ℂ)) (ball 0 ρ) := fun i =>
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff.comp_contDiffOn hn
    exact (h 2).add ((h 3).mul contDiffOn_const)
  have hz0 : ∀ x ∈ ball (0 : Space) ρ, z x ≠ 0 := fun x hx e => by
    have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    simp [z] at er ei
    rcases (hnormal x hx).1 with h | h
    · exact h er
    · exact h ei
  have hncirc : ∀ x ∈ sphere (0 : Space) 1, x ∈ flatPlane → n x = planeNormal := fun x hx hxP => by
    have hxc := sphere_subset_closedBall hx
    have h1 := (hnormal x (h1ρ hxc)).2
    rw [planeFoot_eq_self hxP] at h1
    have h2 := hnor x hx hxP
    rw [← hD x hxc, ← hΦφ hxc] at h2
    exact (hΦd x (h1ρ hxc)).1 (eq_of_heq (Bundle.TotalSpace.mk.inj (normal_unique h1 h2 rfl)).2)
  obtain ⟨r, hr1, hrρ⟩ := exists_between hρ
  obtain ⟨θ, hθ, hθc, hθz⟩ := exists_angle hz hz0
    (fun x hx hxP => by simp [z, hncirc x hx hxP, planeNormal]) hr1 hrρ
  obtain ⟨α, hα, hfam, hαθ⟩ := exists_normalTurn_family hθ (zero_le_one.trans hr1.le : (0 : ℝ) ≤ r)
      hrρ
  have hαP : ∀ x ∈ closedBall (0 : Space) r, x ∈ flatPlane → α x = θ x := fun x hx hxP => by
    rw [hαθ x hx, planeFoot_eq_self hxP]
  obtain ⟨R, hR, hRΦ⟩ := hfam.exists_conj isOpen_ball hΦ hΦinj hΦd
  set T : Space → Space := normalTurn α 1
  have hTd : ∀ t x, DifferentiableAt ℝ (normalTurn α t) x := fun t x =>
    ((hfam.contDiff t).differentiable (by simp)).differentiableAt
  have hTP : ∀ t x, normalTurn α t x ∈ flatPlane → x ∈ flatPlane := fun t x h => by
    obtain ⟨Θ', -, hinv⟩ := hfam.2.2.1
    rwa [(hfam.bijective t).1 (normalTurn_of_mem α t h)] at h
  have hrb : ball (0 : Space) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  have hΨd : ∀ x ∈ ball (0 : Space) r, fderiv ℝ (Φ ∘ T) x =
      (fderiv ℝ Φ (T x)).comp (fderiv ℝ T x) := fun x hx =>
    fderiv_comp x (hΦd' _ (hfam.mapsTo 1 (hrb hx))) (hTd 1 x)
  have hTfix : ∀ x ∈ flatPlane, T x = x := fun x hx => normalTurn_of_mem α 1 hx
  have hTa : ∀ x ∈ flatPlane, ∀ a ∈ flatPlane, fderiv ℝ T x a = a := fun x hx a ha => by
    rw [fderiv_normalTurn hα 1 hx]
    ext i
    fin_cases i <;> simp [ha.1, ha.2]
  refine ⟨R, Φ ∘ T, ball 0 r, hR.mono hΦO.image_subset, fun t y hy => ?_, fun t x hx hxP => ?_,
    ⟨isOpen_ball, hΦ.comp (hfam.contDiff 1).contDiffOn fun x hx => hfam.mapsTo 1 (hrb hx),
      fun a ha b hb e => (hfam.bijective 1).1
        (hΦinj (hfam.mapsTo 1 (hrb ha)) (hfam.mapsTo 1 (hrb hb)) e),
      fun x hx => ?_, fun x hx => ?_, fun x hx => hΦO (hfam.mapsTo 1 (hrb hx)),
      fun x hx => ?_, fun x hx hxP v w => ?_, fun x hx hxP => ?_⟩,
    closedBall_subset_ball hr1, fun x hx => ?_⟩
  · obtain ⟨-, -, -, C, -, hCΦ, hfix⟩ := id hR
    by_cases hy' : y ∈ C
    · obtain ⟨x, hx, rfl⟩ := hCΦ hy'
      rw [hRΦ t x hx, normalTurn_of_mem α t ((hΦm x hx).1 hy)]
    · exact hfix t y hy'
  · have hxc := sphere_subset_closedBall hx
    have hxρ := h1ρ hxc
    have hd : fderiv ℝ (R t ∘ Φ) x = fderiv ℝ (Φ ∘ normalTurn α t) x := by
      refine EventuallyEq.fderiv_eq ?_
      filter_upwards [isOpen_ball.mem_nhds hxρ] with y hy using hRΦ t y hy
    rw [fderiv_comp x ((hR.contDiff t).differentiable (by simp) _) (hΦd' x hxρ),
      fderiv_comp x (hΦd' _ (hfam.mapsTo t hxρ)) (hTd t x), normalTurn_of_mem α t hxP] at hd
    have hd' := congrArg (fun L : Space →L[ℝ] Space => L planeNormal) hd
    rw [← hD x hxc, ← hΦφ hxc]
    refine hd'.trans (congrArg (fderiv ℝ Φ x) ?_)
    refine (fderiv_normalTurn hα t hxP planeNormal).trans ?_
    rw [hαP x (closedBall_subset_closedBall hr1.le hxc) hxP, hθc x hx hxP]
    ext i
    fin_cases i <;> simp [planeNormal]
  · rw [hΨd x hx]
    exact (hΦd _ (hfam.mapsTo 1 (hrb hx))).comp (hfam.bijective_fderiv 1 x)
  · rw [hΨd x hx]
    show 0 < LinearMap.det _
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hΦdet _ (hfam.mapsTo 1 (hrb hx))) (hfam.det_fderiv_pos 1 x)
  · rw [Function.comp_apply, hΦm _ (hfam.mapsTo 1 (hrb hx))]
    exact ⟨hTP 1 x, fun h => show T x ∈ flatPlane by rw [hTfix x h]; exact h⟩
  · rw [Function.comp_apply, hΨd x hx, hTfix x hxP, hframes x (hrb hx) hxP]
    refine exists_congr fun a => and_congr_right fun ha => exists_congr fun b =>
      and_congr_right fun hb => ?_
    simp only [ContinuousLinearMap.comp_apply, hTa x hxP a ha, hTa x hxP b hb]
  · obtain ⟨s, hs, hre, him⟩ := hθz x (ball_subset_closedBall hx)
    simp [z] at hre him
    refine ⟨!₂[n x 0, n x 1, s, 0], by simp, by simpa using hs, ?_⟩
    have e : fderiv ℝ T x !₂[n x 0, n x 1, s, 0] = n x := by
      rw [fderiv_normalTurn hα 1 hxP, hαP x (ball_subset_closedBall hx) hxP]
      ext i
      fin_cases i <;> simp [hre, him] <;> exact mul_comm _ _
    have h := (hnormal x (hrb hx)).2
    rw [planeFoot_eq_self hxP] at h
    rw [Function.comp_apply, hΨd x hx, ContinuousLinearMap.comp_apply, hTfix x hxP, e]
    exact h
  · show R 1 (φ x) = Φ (T x)
    rw [← hΦφ hx, hRΦ 1 x (h1ρ hx)]

end Lasagna.DotSlide

end
