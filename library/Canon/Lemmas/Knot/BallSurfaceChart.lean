/-
Charts of the four-ball adapted to the surface of a cobordism from a knot to the empty link.
-/
import Canon.Knot.BallSurface
import Canon.Lemmas.Knot.AdaptedSliceChart
import Canon.Lemmas.Knot.SliceCoords
import Canon.Lemmas.Knot.Cobordism.TimeCritical
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The surface in the ball of a cobordism to the empty link is properly embedded

A link cobordism `C` from a knot of `ℝ³` to the empty link gives the set `C.ballSurface` of the
closed unit ball of `ℝ⁴`.  This file shows that this set has, at each of its points, a chart of
`ℝ⁴` that carries the ball to a half-space and the set to a half-plane, so that it is a properly
embedded surface; the genus is then a matter of the topology of `C.surface` alone.

## Main statements

* `Knot.injOn_slabToBall`, `Knot.injective_fderiv_slabToBall`: the passage from `ℝ³ × ℝ` to the
  ball is injective and immersive below the time `2`.
* `Knot.LinkCobordism.exists_chart_ballSurface`: the adapted charts.
* `Knot.LinkCobordism.ballSurfaceHomeomorph`: the surface of the cobordism and its surface in the
  ball are homeomorphic.
* `Knot.LinkCobordism.isProperBallSurface_ballSurface`: the surface in the ball of a cobordism of
  genus `g` from a knot to the empty link is a surface of genus `g` bounded by the knot.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Knot

/-- Two points below the time `2` with the same image in the ball are equal. -/
theorem injOn_slabToBall : InjOn slabToBall {p | p.2 < 2} := by
  intro p hp q hq h
  have hp' : p.2 < 2 := hp
  have hq' : q.2 < 2 := hq
  have hn := congrArg norm h
  simp only [slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at hn
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - p.2 / 2),
    abs_of_pos (by linarith : (0 : ℝ) < 1 - q.2 / 2)] at hn
  have ht : p.2 = q.2 := by linarith
  simp only [slabToBall, ht] at h
  exact Prod.ext (stereoInv_injective (Subtype.ext
    (smul_right_injective _ (by linarith : (1 : ℝ) - q.2 / 2 ≠ 0) h))) ht

/-- The passage from `ℝ³ × ℝ` to the ball is smooth. -/
theorem contDiff_slabToBall : ContDiff ℝ ∞ slabToBall :=
  (contDiff_const.sub (contDiff_snd.div_const 2)).smul (contDiff_coe_stereoInv.comp contDiff_fst)

/-- The passage from `ℝ³ × ℝ` to the ball is an immersion below the time `2`. -/
theorem injective_fderiv_slabToBall {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.2 < 2) :
    Function.Injective (fderiv ℝ slabToBall p) := by
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun y => (stereoProj (‖y‖⁻¹ • y), 2 * (1 - ‖y‖))
  have hn : ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, z.2 < 2 → ‖slabToBall z‖ = 1 - z.2 / 2 :=
    fun z hz => by
      rw [slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
  have hu : ∀ z : EuclideanSpace ℝ (Fin 3) × ℝ, z.2 < 2 →
      ‖slabToBall z‖⁻¹ • slabToBall z = (stereoInv z.1 : EuclideanSpace ℝ (Fin 4)) :=
    fun z hz => by
      rw [hn z hz, slabToBall, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  have hne : slabToBall p ≠ 0 := norm_ne_zero_iff.1 (by rw [hn p hp]; linarith)
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) (slabToBall p) :=
    ((differentiableAt_id.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul differentiableAt_id
  have h2 : DifferentiableAt ℝ stereoProj (‖slabToBall p‖⁻¹ • slabToBall p) := by
    rw [hu p hp]
    exact differentiableAt_stereoProj (stereoInv_apply_three_ne_one _)
  have hf : DifferentiableAt ℝ f (slabToBall p) :=
    (DifferentiableAt.comp (g := stereoProj) (f := fun y => ‖y‖⁻¹ • y) _ h2 h1).prodMk
      (((differentiableAt_const _).sub (differentiableAt_id.norm ℝ hne)).const_mul _)
  have hid : f ∘ slabToBall =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with z hz
    refine Prod.ext ?_ ?_
    · show stereoProj (‖slabToBall z‖⁻¹ • slabToBall z) = z.1
      rw [hu z hz, stereoProj_stereoInv]
    · show 2 * (1 - ‖slabToBall z‖) = z.2
      rw [hn z hz]
      ring
  have h := (fderiv_comp p hf (contDiff_slabToBall.differentiable (by simp) p)).symm.trans
    (hid.fderiv_eq.trans fderiv_id)
  intro v w hvw
  exact (DFunLike.congr_fun h v).symm.trans ((congrArg _ hvw).trans (DFunLike.congr_fun h w))

namespace LinkCobordism

variable {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
  (C : LinkCobordism L E)

/-- A cobordism to the empty link has no point at the time `1`. -/
theorem snd_lt_one_of_mem_surface {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ C.surface) :
    p.2 < 1 := by
  obtain ⟨hc, -, h1⟩ := hp
  obtain ⟨ε, hε, ht⟩ := C.top'
  refine lt_of_le_of_ne h1 fun h => ?_
  obtain ⟨i, -⟩ := mem_iUnion.1 (((ht p.2 (by linarith)).1 p.1).1 hc)
  exact i.elim0

/-- The surface in the ball lies in the closed unit ball. -/
theorem ballSurface_subset : C.ballSurface ⊆ closedBall 0 1 := by
  rintro _ ⟨p, ⟨-, h0, h1⟩, rfl⟩
  rw [mem_closedBall_zero_iff, slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-- Off a neighbourhood of a point of the surface, its image misses a neighbourhood of the image
of the point. -/
theorem exists_nhds_ballSurface {U : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hU : IsOpen U)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ C.surface) (hpU : p ∈ U) :
    ∃ W ∈ 𝓝 (slabToBall p), ∀ x ∈ C.ballSurface ∩ W, ∃ z ∈ C.surface ∩ U, slabToBall z = x := by
  have hK : IsCompact (C.surface \ U) := C.isCompact'.diff hU
  refine ⟨(slabToBall '' (C.surface \ U))ᶜ,
    (hK.image contDiff_slabToBall.continuous).isClosed.isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨z, ⟨hz, hzU⟩, he⟩
    refine hzU ?_
    rwa [injOn_slabToBall (lt_of_le_of_lt hz.2.2 one_lt_two)
      (lt_of_le_of_lt hp.2.2 one_lt_two) he]
  · rintro _ ⟨⟨z, hz, rfl⟩, hW⟩
    exact ⟨z, ⟨hz, by_contra fun h => hW ⟨z, ⟨hz, h⟩, rfl⟩⟩, rfl⟩

/-- An adapted chart at a point inside the ball. -/
theorem exists_chart_ballSurface_interior {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ C.surface)
    (h0 : 0 < p.2) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      slabToBall p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ C.ballSurface) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨V, χ, hχ, q₀, hq₀, rfl⟩ := C.exists_chart' p hp.1
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hχ.isOpen.mem_nhds hq₀)
  -- the parameters, retracted into the domain of the parametrisation
  let b : ContDiffBump q₀ := ⟨r / 2, r, by linarith, by linarith⟩
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q => q₀ + b q • (q - q₀)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have hψV : ∀ q, ψ q ∈ V := fun q => hrV <| by
    rw [mem_closedBall, dist_eq_norm, show ψ q - q₀ = b q • (q - q₀) from add_sub_cancel_left _ _,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    rcases lt_or_ge ‖q - q₀‖ r with h | h
    · exact le_trans (mul_le_of_le_one_left (norm_nonneg _) b.le_one) h.le
    · rw [b.zero_of_le_dist (show r ≤ dist q q₀ by rwa [dist_eq_norm]), zero_mul]
      exact hr.le
  have hψid : ∀ q ∈ ball q₀ (r / 2), ψ q = q := fun q hq => by
    show q₀ + b q • (q - q₀) = q
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hq), one_smul, add_sub_cancel]
  let s : ℝ × ℝ := (0, q₀.2 - 1)
  let p₀ : ℝ × ℝ := (q₀.1, 1)
  have hp₀ : p₀ + s = q₀ := Prod.ext (add_zero q₀.1) (add_sub_cancel 1 q₀.2)
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => slabToBall (χ (ψ (q + s)))
  have hG : ContDiff ℝ ∞ G := contDiff_slabToBall.comp
    (hχ.contDiffOn.comp_contDiff (hψ.comp (contDiff_id.add contDiff_const)) fun q => hψV _)
  have hGp : G p₀ = slabToBall (χ q₀) := by
    simp only [G, hp₀]
    rw [hψid _ (mem_ball_self (by linarith))]
  have hball : ∀ᶠ q in 𝓝 p₀, q + s ∈ ball q₀ (r / 2) :=
    (show Continuous fun q : ℝ × ℝ => q + s from
        continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by rw [hp₀]; exact mem_ball_self (by linarith)))
  have hGeq : G =ᶠ[𝓝 p₀] fun q => slabToBall (χ (q + s)) := by
    filter_upwards [hball] with q hq
    simp only [G]
    rw [hψid _ hq]
  have hlt : (χ q₀).2 < 1 := C.snd_lt_one_of_mem_surface hp
  have hinj : Function.Injective (fderiv ℝ G p₀) := by
    rw [hGeq.fderiv_eq,
      show (fun q => slabToBall (χ (q + s))) = fun q => (slabToBall ∘ χ) (q + s) from rfl,
      fderiv_comp_add_right]
    rw [hp₀, fderiv_comp q₀ (contDiff_slabToBall.differentiable (by simp) _)
      (hχ.differentiableAt hq₀)]
    exact (injective_fderiv_slabToBall (by linarith)).comp (hχ.injective_fderiv hq₀)
  obtain ⟨Γ, A, hΓ, hA, hΓG⟩ := exists_normalCoords hG p₀ hinj
  rw [← hGp]
  refine Capping.exists_chart_of_param isOpen_univ (mem_univ _) hΓ.contDiffOn hA
    C.ballSurface_subset (Filter.Eventually.of_forall hΓG) ?_ ?_ ?_
  · have hy : Γ !₂[p₀.2, p₀.1, 0, 0] = G p₀ := hΓG _ rfl rfl
    have hlt' : ‖G p₀‖ < 1 := by
      rw [hGp, slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have e1 : ∀ᶠ y in 𝓝 (!₂[p₀.2, p₀.1, 0, 0] : EuclideanSpace ℝ (Fin 4)), ‖Γ y‖ < 1 :=
      hΓ.continuous.norm.continuousAt.eventually (gt_mem_nhds (by
        show ‖Γ !₂[p₀.2, p₀.1, 0, 0]‖ < 1
        rwa [hy]))
    have e2 : ∀ᶠ y in 𝓝 (!₂[p₀.2, p₀.1, 0, 0] : EuclideanSpace ℝ (Fin 4)), 0 < y 0 := by
      have hc : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0 := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos))
    filter_upwards [e1, e2] with y hy1 hy2
    exact ⟨fun _ => hy2.le, fun _ => mem_closedBall_zero_iff.2 hy1.le⟩
  · let F : ℝ × ℝ → ℝ := fun q => (χ (ψ (q + s))).2
    have hF : Continuous F := continuous_snd.comp
      (hχ.contDiffOn.continuousOn.comp_continuous
        (hψ.continuous.comp (continuous_id.add continuous_const)) fun q => hψV _)
    have hF0 : F p₀ = (χ q₀).2 := by
      simp only [F, hp₀]
      rw [hψid _ (mem_ball_self (by linarith))]
    filter_upwards [hF.continuousAt.eventually
      (Ioo_mem_nhds (hF0.symm ▸ h0) (hF0.symm ▸ hlt))] with q hq _
    exact ⟨_, ⟨hχ.mapsTo (hψV _), hq.1.le, hq.2.le⟩, rfl⟩
  · intro V' hV'
    obtain ⟨O, hOV, hO, hpO⟩ := _root_.mem_nhds_iff.1 hV'
    let V₁ : Set (ℝ × ℝ) := ((fun q => q - s) ⁻¹' O) ∩ (ball q₀ (r / 2) ∩ V)
    have hV₁ : IsOpen V₁ :=
      (hO.preimage (continuous_id.sub continuous_const)).inter (isOpen_ball.inter hχ.isOpen)
    have hq₁ : q₀ ∈ V₁ :=
      ⟨by show q₀ - s ∈ O; rwa [← hp₀, add_sub_cancel_right], mem_ball_self (by linarith), hq₀⟩
    obtain ⟨U, hU, hUe⟩ := hχ.exists_isOpen_image (fun q hq => hq.2.2) hV₁
    have hpU : χ q₀ ∈ U := (hUe.subset ⟨q₀, hq₁, rfl⟩).2
    obtain ⟨W, hW, hWS⟩ := C.exists_nhds_ballSurface hU hp hpU
    refine ⟨W, hGp.symm ▸ hW, fun x hx => ?_⟩
    obtain ⟨z, ⟨hz, hzU⟩, rfl⟩ := hWS x hx
    obtain ⟨q, hq, rfl⟩ := hUe.symm.subset ⟨hz.1, hzU⟩
    refine ⟨q - s, hOV hq.1, ?_⟩
    simp only [G, sub_add_cancel, hψid q hq.2.1]

/-- An adapted chart at a point of the knot. -/
theorem exists_chart_ballSurface_boundary {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ C.surface)
    (h0 : p.2 = 0) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      slabToBall p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ C.ballSurface) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  obtain ⟨x, t⟩ := p
  obtain rfl : t = 0 := h0
  obtain ⟨i, θ₀, rfl⟩ := mem_iUnion.1 (((hb 0 hε).1 x).1 hp.1)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hγ : ContDiff ℝ ∞ (L 0) := contMDiff_iff_contDiff.1 (L.contMDiff 0)
  let k : ℝ → EuclideanSpace ℝ (Fin 4) := fun θ => stereoInv (L 0 θ)
  have hk : ContDiff ℝ ∞ k := contDiff_coe_stereoInv.comp hγ
  have hd : deriv k θ₀ ≠ 0 := by
    intro h
    apply L.mfderiv_ne_zero 0 θ₀
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring (fderiv_coe_stereoInv_injective (L 0 θ₀) ?_)
    have h2 := fderiv_comp_deriv θ₀
      (contDiff_coe_stereoInv.differentiable (by simp) (L 0 θ₀))
      (hγ.differentiable (by simp) θ₀)
    rw [fderiv_apply_one_eq_deriv]
    exact h2.symm.trans (h.trans (map_zero _).symm)
  obtain ⟨Γ, V, A, hV, hyV, hΓ, hA, hnorm, hΓk⟩ :=
    exists_radialCoords hk (fun θ => norm_eq_of_mem_sphere _) θ₀ hd
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => slabToBall (L 0 q.1, q.2)
  have hmem : ∀ {q : ℝ × ℝ}, 0 ≤ q.2 → q.2 < ε → q.2 ≤ 1 → (L 0 q.1, q.2) ∈ C.surface :=
    fun {q} h0 hq h1 =>
      ⟨((hb _ hq).1 _).2 (mem_iUnion.2 ⟨0, q.1, rfl⟩), h0, h1⟩
  show ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
    G (θ₀, 0) ∈ φ.source ∧ _
  refine Capping.exists_chart_of_param (p₀ := (θ₀, 0)) hV hyV hΓ hA C.ballSurface_subset ?_ ?_ ?_ ?_
  · filter_upwards [hV.mem_nhds hyV] with y hy h2 h3
    exact hΓk y hy h2 h3
  · have hc : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0 := by fun_prop
    have e2 : ∀ᶠ y in 𝓝 (!₂[0, θ₀, 0, 0] : EuclideanSpace ℝ (Fin 4)), y 0 < 1 :=
      hc.continuousAt.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from one_pos))
    filter_upwards [hV.mem_nhds hyV, e2] with y hy1 hy2
    rw [mem_closedBall_zero_iff, hnorm y hy1, abs_of_pos (by linarith)]
    constructor <;> intro _ <;> linarith
  · filter_upwards [continuous_snd.continuousAt.eventually
      (gt_mem_nhds (show ((θ₀, 0) : ℝ × ℝ).2 < min ε 1 from lt_min hε one_pos))] with q hq h0
    exact ⟨_, hmem h0 (hq.trans_le (min_le_left _ _)) (hq.trans_le (min_le_right _ _)).le, rfl⟩
  · intro V' hV'
    obtain ⟨I, hI, J, hJ, hIJ⟩ := mem_nhds_prod_iff.1 hV'
    obtain ⟨δ, hδ, hδI⟩ := Metric.mem_nhds_iff.1 hI
    obtain ⟨η, hη, hηJ⟩ := Metric.mem_nhds_iff.1 hJ
    -- the part of the knot away from the point
    let d := min δ Real.pi
    have hd0 : 0 < d := lt_min hδ Real.pi_pos
    let K := L 0 '' Icc (θ₀ + d) (θ₀ + 2 * Real.pi - d)
    have hK : IsCompact K := isCompact_Icc.image hγ.continuous
    have hxK : L 0 θ₀ ∉ K := by
      rintro ⟨θ, ⟨h1, h2⟩, he⟩
      obtain ⟨-, m, hm⟩ := L.injective he
      have hm1 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
      have hm2 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
      norm_cast at hm1 hm2
      omega
    let U : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := Kᶜ ×ˢ Iio (min ε η)
    obtain ⟨W, hW, hWS⟩ := C.exists_nhds_ballSurface
      (hK.isClosed.isOpen_compl.prod isOpen_Iio) hp
      (show (L 0 θ₀, (0 : ℝ)) ∈ U from ⟨hxK, lt_min hε hη⟩)
    refine ⟨W, hW, fun y hy => ?_⟩
    obtain ⟨⟨z, u⟩, ⟨⟨hc, hu0, -⟩, hzK, hu⟩, rfl⟩ := hWS y hy
    have hu' : u < min ε η := hu
    obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 (((hb u (hu'.trans_le (min_le_left _ _))).1 z).1 hc)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨θ', ⟨h1, h2⟩, he⟩ : ∃ θ' ∈ Ico (θ₀ - d) (θ₀ - d + 2 * Real.pi), L 0 θ = L 0 θ' :=
      (L.periodic 0).exists_mem_Ico Real.two_pi_pos θ _
    have hu'' : u < η := hu'.trans_le (min_le_right _ _)
    have hθ : θ' < θ₀ + d := lt_of_not_ge fun h =>
      hzK (show L 0 θ ∈ K from he ▸ ⟨θ', ⟨h, by linarith⟩, rfl⟩)
    have hθu : (θ', u) ∈ I ×ˢ J ∨ θ' = θ₀ - d := by
      rcases eq_or_lt_of_le h1 with h | h
      · exact Or.inr h.symm
      · refine Or.inl ⟨hδI ?_, hηJ ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : d ≤ δ := min_le_left _ _
          constructor <;> linarith
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ u from hu0)]
          exact hu''
    rcases hθu with h | h
    · exact ⟨(θ', u), hIJ h, by show slabToBall (L 0 θ', u) = _; rw [← he]⟩
    · exfalso
      refine hzK (show L 0 θ ∈ K from ⟨θ' + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩)
      · have : d ≤ Real.pi := min_le_right _ _
        linarith
      · linarith
      · rw [L.periodic 0, he]

/-- Every point of the surface in the ball has a chart of `ℝ⁴` adapted to the ball and to it. -/
theorem exists_chart_ballSurface {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ C.ballSurface) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      x ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ C.ballSurface) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨p, hp, rfl⟩ := hx
  rcases eq_or_lt_of_le hp.2.1 with h | h
  · exact C.exists_chart_ballSurface_boundary hp h.symm
  · exact C.exists_chart_ballSurface_interior hp h

/-- The surface of a cobordism is homeomorphic to its surface in the ball. -/
def ballSurfaceHomeomorph : C.surface ≃ₜ C.ballSurface :=
  haveI : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact'
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn slabToBall C.surface
      (injOn_slabToBall.mono fun _ hp => lt_of_le_of_lt hp.2.2 one_lt_two))
    ((contDiff_slabToBall.continuous.comp continuous_subtype_val).subtype_mk _)

/-- The surface in the ball of a cobordism of genus `g` from a knot to the empty link is a surface
of genus `g` in the ball bounded by the knot. -/
theorem isProperBallSurface_ballSurface {g : ℕ} (hg : Surface.IsOfType C.surface g 1 0) :
    IsProperBallSurface L.toSphere C.ballSurface g := by
  refine ⟨fun x hx => C.exists_chart_ballSurface hx, ?_,
    hg.of_homeomorph C.ballSurfaceHomeomorph⟩
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  ext x
  constructor
  · rintro ⟨⟨⟨y, t⟩, ⟨hc, h0, h1⟩, rfl⟩, hn⟩
    rw [mem_sphere_zero_iff_norm, slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hn
    obtain rfl : t = 0 := by linarith
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 (((hb 0 hε).1 y).1 hc)
    exact ⟨L.toSphere i θ, mem_iUnion.2 ⟨i, θ, rfl⟩, by simp [slabToBall]⟩
  · rintro ⟨_, hq, rfl⟩
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hq
    exact ⟨⟨(L i θ, 0), ⟨((hb 0 hε).1 _).2 (mem_iUnion.2 ⟨i, θ, rfl⟩), le_rfl, zero_le_one⟩,
      by simp [slabToBall]⟩, (L.toSphere i θ).2⟩

end LinkCobordism

end Knot

end
