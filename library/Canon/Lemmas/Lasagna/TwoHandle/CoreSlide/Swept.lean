/-
Fillings by cores swept along a geometric braid.
-/
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.Cylinders
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.ShellTwist
import Canon.Lemmas.Lasagna.TwoHandle.Cores
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.Manifold.PlaneBraidMotion

/-!
# Cores swept along a braid

The motion of a plane braid, run in the second coordinates of the handle charts as the radius in
the 0-handle shrinks from `5 r / 6` to `2 r / 3`, moves the cores of radius `r / 2` to a standard
filling of radius `r`, whose diagram is the braid drawn with this schedule.

## Main results

* `Lasagna.CableBraid.exists_motion`: the motion of the discs.
* `Lasagna.HandleChart.IsCores.exists_swept`: the moved filling and its diagram.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Lasagna

/-- The time of a braid at the relative radius `ρ`: `0` up to `2 / 3`, `1` from `5 / 6` on. -/
def sweepTime (ρ : ℝ) : ℝ :=
  Real.smoothTransition (6 * ρ - 4)

theorem contDiff_sweepTime : ContDiff ℝ ∞ sweepTime :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem sweepTime_eq_zero {ρ : ℝ} (h : ρ ≤ 2 / 3) : sweepTime ρ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem sweepTime_eq_one {ρ : ℝ} (h : 5 / 6 ≤ ρ) : sweepTime ρ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem sweepTime_mem_Icc (ρ : ℝ) : sweepTime ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- A map which near a point is a translation along a line has this direction as the value of its
differential. -/
theorem fderiv_apply_eq_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}
    {q p v : E} (hf : DifferentiableAt ℝ f q)
    (he : ∀ᶠ s : ℝ in 𝓝 0, f (q + s • v) = p + s • v) : fderiv ℝ f q v = v := by
  have hline : ∀ x : E, HasDerivAt (fun s : ℝ => x + s • v) v 0 := fun x => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline q) (by simp)).unique
    ((hline p).congr_of_eventuallyEq he)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The image of a strand has its direction. -/
theorem CablePerm.direction_onStrands (σ : CablePerm k) (a : Strand k) :
    (σ.onStrands a).direction = a.direction := by
  rcases a with ⟨i, x | x⟩ <;> rfl

/-- A path of a braid stays in the open disc over the schedule. -/
theorem CableBraid.norm_path_lt (b : CableBraid k) (a : Strand k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖b.path a ((1 + s) / 2)‖ < 1 :=
  b.isBraidPath.2.2.1 a _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **The motion of the discs of a braid.**  On each component a family supported in the open disc
translates a neighbourhood of the point of every strand along its path. -/
theorem CableBraid.exists_motion (b : CableBraid k) :
    ∃ Φ : Fin m → ℝ → ℂ → ℂ, (∀ i, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (Φ i)) ∧
      ∀ a : Strand k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 a.point,
        Φ a.1 s z = z + (b.path a ((1 + s) / 2) - a.point) := by
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, (1 + s) / 2 ∈ Icc (1 / 2 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  choose Φ δ hδ hΦ hgerm using fun i => Manifold.exists_isSupportedFamily_braid
    (γ := fun (a : {a : Strand k // a.1 = i}) s => b.path a.1 ((1 + s) / 2))
    (isOpen_ball (x := (0 : ℂ)) (ε := 1))
    (fun a => (b.isBraidPath.1 a.1).comp ((contDiff_const.add contDiff_id).div_const 2))
    (fun a s hs' => mem_ball_zero_iff.2 (b.norm_path_lt a.1 hs'))
    fun s hs' a a' e => Subtype.ext
      (b.isBraidPath.2.2.2 a.1 a'.1 _ (hs s hs') (a.2.trans a'.2.symm) e)
  refine ⟨Φ, hΦ, fun a s hs' => ?_⟩
  have h0 : b.path a ((1 + 0) / 2) = a.point := by
    rw [add_zero]; exact (b.isBraidPath.2.1 a).1
  filter_upwards [ball_mem_nhds a.point (hδ a.1)] with z hz
  have e := hgerm a.1 ⟨a, rfl⟩ s hs' z (by
    show ‖z - b.path a ((1 + 0) / 2)‖ < δ a.1
    rw [h0, ← dist_eq_norm]; exact hz)
  rwa [h0] at e

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}

/-- **Cores swept along a braid.**  A standard filling of radius `r` isotopic to the cores of
radius `r / 2`, whose diagram is the braid with the schedule `sweepTime`. -/
theorem HandleChart.IsCores.exists_swept (h : IsHandleMaps o T g η) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1)
    {C' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC' : H.IsCores (r / 2) C') (b : CableBraid k) {Φ : Fin m → ℝ → ℂ → ℂ}
    (hΦ : ∀ i, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (Φ i))
    (hΦb : ∀ a : Strand k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 a.point,
      Φ a.1 s z = z + (b.path a ((1 + s) / 2) - a.point)) :
    ∃ (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k)
      (D : Diagram (fun _ : Fin 1 => cable T k) (cable T k)),
      H.IsStandard r D G ∧ (∃ ψ, C'.IsIsotopyTo ψ G) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D.ball 0).toFun p = (1 / 2 : ℝ) • p) ∧
      D.surface.carrier = {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
        x = ρ • (T a.1 (t, b.path a ((1 + sweepTime ρ) / 2)) : EuclideanSpace ℝ (Fin 4))} ∧
      D.surface.normal = {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc (1 / 2 : ℝ) 1,
        x = radialField ρ
          (T.parallelField (b.path a ((1 + sweepTime ρ) / 2)) Complex.I a.1 t)} := by
  obtain ⟨-, hCb, hCc, hCf, hCn⟩ := hC'
  let β : ℂ → ℝ := fun w => sweepTime ((2 - ‖w‖) / r)
  have hβ : ContDiff ℝ ∞ β := by
    have e : ContDiff ℝ ∞ fun w : ℂ => (fun ρ => sweepTime (ρ / r) - 1) (2 - ‖w‖) :=
      contDiff_comp_two_sub_norm
        (φ := fun ρ => sweepTime (ρ / r) - 1)
        ((contDiff_sweepTime.comp (contDiff_id.div_const r)).sub contDiff_const) fun ρ hρ => by
        show sweepTime (ρ / r) - 1 = 0
        rw [sweepTime_eq_one (by rw [le_div_iff₀ hr.1]; nlinarith [hr.2]), sub_self]
    simpa [β] using e.add (contDiff_const (c := (1 : ℝ)))
  have hβ0 : ∀ w ∉ closedBall (0 : ℂ) (2 - 2 * r / 3), β w = 0 := fun w hw => by
    rw [mem_closedBall_zero_iff, not_le] at hw
    exact sweepTime_eq_zero ((div_le_iff₀ hr.1).2 (by linarith))
  let Θ : Fin m → ℝ → ℂ × ℂ → ℂ × ℂ := fun i u q => (q.1, Φ i (u * β q.1) q.2)
  have hΘ : ∀ i, Manifold.IsSupportedFamily (handleDomain) (Θ i) := fun i =>
    (hΦ i).fibre_snd hβ (isCompact_closedBall _ _)
      (closedBall_subset_ball (by linarith [hr.1])) hβ0
  obtain ⟨ψ, h1, h2, h3, h4, -, h5, h6⟩ := H.exists_isotopy_charts (fun _ => subset_rfl) hΘ
  obtain ⟨G, hG, hGb, -⟩ := C'.exists_isIsotopyTo h1 h2 h3
  obtain ⟨-, -, -, -, hGc, hGf, hGn⟩ := id hG
  rw [hCc] at hGc
  rw [hCf] at hGf
  rw [hCn] at hGn
  set c : Strand k → ℝ → ℂ := fun a ρ => b.path a ((1 + sweepTime (ρ / r)) / 2)
  have hc : ∀ a ρ, ‖c a ρ‖ < 1 := fun a ρ => b.norm_path_lt a (sweepTime_mem_Icc _)
  -- the motion on the discs
  have hdom : ∀ (a : Strand k) {w : ℂ}, ‖w‖ ≤ 2 - r / 2 → (w, a.point) ∈ handleDomain :=
    fun a w hw => ⟨mem_ball_zero_iff.2 (by linarith [hr.1]), mem_ball_zero_iff.2 a.norm_point_lt⟩
  have hpt : ∀ (a : Strand k) (w : ℂ), Θ a.1 1 (w, a.point) = (w, c a (2 - ‖w‖)) := fun a w => by
    show ((w, Φ a.1 (1 * β w) a.point) : ℂ × ℂ) = _
    rw [one_mul, (hΦb a (β w) (sweepTime_mem_Icc _)).self_of_nhds, add_sub_cancel]
  have hnor : ∀ (a : Strand k) (w : ℂ),
      fderiv ℝ (Θ a.1 1) (w, a.point) (0, Complex.I) = (0, Complex.I) := fun a w => by
    refine fderiv_apply_eq_of_line (p := (w, c a (2 - ‖w‖)))
      (((hΘ a.1).contDiff 1).differentiable (by simp) _) ?_
    have ht : Tendsto (fun s : ℝ => a.point + s • Complex.I) (𝓝 0) (𝓝 a.point) := by
      have : Continuous fun s : ℝ => a.point + s • Complex.I := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [ht.eventually (hΦb a (β w) (sweepTime_mem_Icc _))] with s hs
    show ((w + s • (0 : ℂ), Φ a.1 (1 * β (w + s • (0 : ℂ))) (a.point + s • Complex.I)) : ℂ × ℂ) =
      (w + s • (0 : ℂ), c a (2 - ‖w‖) + s • Complex.I)
    simp only [smul_zero, add_zero, one_mul, hs]
    refine Prod.ext rfl ?_
    show a.point + s • Complex.I + (c a (2 - ‖w‖) - a.point) = _
    abel_nf
  have hout : ∀ (a : Strand k) {w : ℂ}, ‖w‖ ≤ 2 - r → c a (2 - ‖w‖) = (b.perm.onStrands a).point :=
    fun a w hw => by
      show b.path a ((1 + sweepTime ((2 - ‖w‖) / r)) / 2) = _
      rw [sweepTime_eq_one (by rw [le_div_iff₀ hr.1]; linarith [hr.1]),
        show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
      exact (b.isBraidPath.2.1 a).2
  have hflat : ∀ (a : Strand k) {w : ℂ}, ‖w‖ ≤ 2 - r → ∀ u : ℂ,
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) (H.push a.1 (w, a.point) (u, 0)) =
        H.push a.1 (w, (b.perm.onStrands a).point) (u, 0) := fun a w hw u => by
    rw [h6 1 a.1 _ (hdom a (by linarith [hr.1])) (u, 0), hpt, hout a hw,
      fderiv_apply_eq_of_line (p := (w, (b.perm.onStrands a).point))
        (((hΘ a.1).contDiff 1).differentiable (by simp) _) ?_]
    have ht : Tendsto (fun s : ℝ => ‖w + s • u‖) (𝓝 0) (𝓝 ‖w‖) := by
      have : Continuous fun s : ℝ => ‖w + s • u‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [ht.eventually (gt_mem_nhds (show ‖w‖ < 2 - 5 * r / 6 by linarith [hr.1]))]
      with s hs
    show ((w + s • u, Φ a.1 (1 * β (w + s • u)) (a.point + s • (0 : ℂ))) : ℂ × ℂ) =
      (w + s • u, (b.perm.onStrands a).point + s • (0 : ℂ))
    have e : β (w + s • u) = 1 := sweepTime_eq_one (by rw [le_div_iff₀ hr.1]; linarith)
    rw [smul_zero, add_zero, add_zero, e, one_mul,
      (hΦb a 1 (right_mem_Icc.2 zero_le_one)).self_of_nhds, add_sub_cancel,
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num, (b.isBraidPath.2.1 a).2]
  -- the surface
  have hcar : G.surface.carrier =
      {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r / 2 ∧ x = H a.1 (w, c a (2 - ‖w‖))} := by
    rw [← hGc]
    ext x
    constructor
    · rintro ⟨_, ⟨a, w, hw, rfl⟩, rfl⟩
      exact ⟨a, w, hw, by rw [h5 1 a.1 _ (hdom a hw), hpt]⟩
    · rintro ⟨a, w, hw, rfl⟩
      exact ⟨_, ⟨a, w, hw, rfl⟩, by rw [h5 1 a.1 _ (hdom a hw), hpt]⟩
  have hn : G.surface.normal = {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r / 2 ∧
      x = H.push a.1 (w, c a (2 - ‖w‖)) (0, Complex.I)} := by
    rw [← hGn]
    ext x
    constructor
    · rintro ⟨_, ⟨a, w, hw, rfl⟩, rfl⟩
      exact ⟨a, w, hw, by rw [h6 1 a.1 _ (hdom a hw) (0, Complex.I), hnor, hpt]⟩
    · rintro ⟨a, w, hw, rfl⟩
      exact ⟨_, ⟨a, w, hw, rfl⟩, by rw [h6 1 a.1 _ (hdom a hw) (0, Complex.I), hnor, hpt]⟩
  -- inside the ball
  have hin : ∀ (a : Strand k) {w : ℂ}, 2 - r < ‖w‖ → ‖w‖ ≤ 2 - r / 2 →
      H a.1 (w, c a (2 - ‖w‖)) ∈
        (fun x => g (r • x)) '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun a w hw hw' =>
    H.mem_image_ball a.1 hr.1 hr.2 hw (by linarith [hr.1]) (hc _ _)
  have hball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (G.ball 0).toFun p = g ((r / 2) • p) := fun p hp => by
    rw [hGb, hCb p hp]
    have hy : ‖(r / 2) • p‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1])]
      exact mul_le_of_le_one_right (by linarith [hr.1]) (mem_closedBall_zero_iff.1 hp)
    by_cases hex : ∃ i, g ((r / 2) • p) ∈ H i '' handleDomain
    · obtain ⟨i, q, hq, e⟩ := hex
      obtain ⟨-, -, hn'⟩ := H.radialTube_of_eq h i hq (by linarith [hr.2]) e
      have hβq : β q.1 = 0 := sweepTime_eq_zero (by
        rw [div_le_iff₀ hr.1, hn']; linarith [hr.1])
      rw [← e, h5 1 i q hq]
      refine congrArg (H i) (Prod.ext rfl ?_)
      show Φ i (1 * β q.1) q.2 = q.2
      rw [hβq, mul_zero, (hΦ i).2.1]
    · exact h4 1 _ (not_exists.1 hex)
  have hballin : ∀ j, (G.ball j).image ⊆ (fun x => g (r • x)) '' Metric.ball 0 1 := by
    rintro j _ ⟨p, hp, rfl⟩
    refine ⟨(1 / 2 : ℝ) • p, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hp]
    · show g (r • (1 / 2 : ℝ) • p) = _
      rw [Subsingleton.elim j 0, hball p hp, smul_smul, mul_one_div]
  have hle : 2 - r ≤ 2 - r / 2 := by linarith [hr.1]
  obtain ⟨D, hD⟩ := H.exists_isStandard_of_outside h hr (k := k) G hballin
    (fun x hx => by
      rw [hcar]
      constructor
      · rintro ⟨a, w, hw, rfl⟩
        have hw' : ‖w‖ ≤ 2 - r := not_lt.1 fun h' => hx (hin a h' hw)
        exact ⟨b.perm.onStrands a, w, hw', by rw [hout a hw']; rfl⟩
      · rintro ⟨a, w, hw, rfl⟩
        obtain ⟨a, rfl⟩ := b.perm.onStrands.surjective a
        exact ⟨a, w, hw.trans hle, by rw [hout a hw]; rfl⟩)
    (fun q hq => by
      rw [← hGf]
      constructor
      · rintro ⟨_, ⟨a, w, u, v, hw, hpos, rfl⟩, rfl⟩
        have hw' : ‖w‖ ≤ 2 - r := not_lt.1 fun h' => hq (by
          show ψ 1 (H a.1 (w, a.point)) ∈ _
          rw [h5 1 a.1 _ (hdom a hw), hpt]
          exact hin a h' hw)
        exact ⟨b.perm.onStrands a, w, u, v, hw', by rwa [CablePerm.direction_onStrands],
          Prod.ext (hflat a hw' u) (hflat a hw' v)⟩
      · rintro ⟨a, w, u, v, hw, hpos, rfl⟩
        obtain ⟨a, rfl⟩ := b.perm.onStrands.surjective a
        rw [CablePerm.direction_onStrands] at hpos
        exact ⟨_, ⟨a, w, u, v, hw.trans hle, hpos, rfl⟩,
          Prod.ext (hflat a hw u) (hflat a hw v)⟩)
    fun v hv => by
      rw [hn]
      constructor
      · rintro ⟨a, w, hw, rfl⟩
        have hw' : ‖w‖ ≤ 2 - r := not_lt.1 fun h' => hv (hin a h' hw)
        exact ⟨b.perm.onStrands a, w, hw', by rw [hout a hw']; rfl⟩
      · rintro ⟨a, w, hw, rfl⟩
        obtain ⟨a, rfl⟩ := b.perm.onStrands.surjective a
        exact ⟨a, w, hw.trans hle, by rw [hout a hw]; rfl⟩
  refine ⟨G, D, hD, ⟨ψ, hG⟩, fun p hp => ?_, ?_⟩
  · have hs : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        r • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y hy => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hy)).trans hr.2.le
    refine smul_right_injective (EuclideanSpace ℝ (Fin 4)) hr.1.ne' (h.injOn_ball
      (hs _ (ball_subset_closedBall (D.image_subset' 0 (mem_image_of_mem _ hp))))
      (hs _ ?_) ?_)
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hp]
    · show g (r • (D.ball 0).toFun p) = g (r • (1 / 2 : ℝ) • p)
      rw [← hD.2.1 0 p hp, hball p hp, smul_smul, mul_one_div]
  have e := hD.surface_eq_of_swept h (by linarith [hr.1] : 0 < r / 2) hc hcar hn
  simpa only [c, mul_div_cancel_left₀ _ hr.1.ne', show r / 2 / r = 1 / 2 from by
    field_simp [hr.1.ne']] using e

end Lasagna

end
