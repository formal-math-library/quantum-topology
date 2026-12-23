/-
Two 2-handlebodies with smooth corners along one tube are diffeomorphic.
-/
import Canon.Lemmas.Kirby.SmoothTwoHandlebody
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.BallCover
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The 2-handlebody with smooth corners along one tube

Two manifolds that arise from the ball by attaching 2-handles along the same tube, with the corners
rounded smoothly, are diffeomorphic, with their orientations.

## Main results

* `Kirby.IsSmoothTwoHandlebodyData.diffeomorphic`.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace Kirby

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The points of the closed tubes of a link, in `ℝ⁴`. -/
def tubeSet (T : Knot.Tube K) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ i t, ∃ b : ℂ, ‖b‖ ≤ 1 ∧ (T i (t, b) : EuclideanSpace ℝ (Fin 4)) = x}

/-- The points of the closed tubes are limits of points near which the sphere lies in the tubes. -/
theorem tubeSet_subset_closure (T : Knot.Tube K) :
    tubeSet T ⊆ closure {x | ‖x‖ = 1 ∧ ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → z ∈ tubeSet T} := by
  rintro _ ⟨i, t, b, hb, rfl⟩
  have hc : Continuous fun w : ℂ => (T i (t, w) : EuclideanSpace ℝ (Fin 4)) :=
    (T.contDiff_coe i).continuous.comp (Continuous.prodMk_right t)
  rw [← mem_closedBall_zero_iff, ← closure_ball (0 : ℂ) one_ne_zero] at hb
  refine map_mem_closure (f := fun w : ℂ => (T i (t, w) : EuclideanSpace ℝ (Fin 4))) hc hb
    fun w hw => ⟨mem_sphere_zero_iff_norm.1 (T i _).2, ?_⟩
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1
    (T.isOpenMap i _ ((isOpen_univ (X := ℝ)).prod (isOpen_ball (x := (0 : ℂ)) (ε := 1))))
  have hmem : T i (t, w) ∈ Subtype.val ⁻¹' U := by
    rw [hUe]
    exact mem_image_of_mem _ ⟨mem_univ _, hw⟩
  filter_upwards [hU.mem_nhds hmem] with z hz hz1
  have h : (⟨z, mem_sphere_zero_iff_norm.2 hz1⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      Subtype.val ⁻¹' U := hz
  rw [hUe] at h
  obtain ⟨⟨s, v⟩, ⟨-, hv⟩, e⟩ := h
  exact ⟨i, s, v, (mem_ball_zero_iff.1 hv).le, congrArg Subtype.val e⟩

/-- The closed tubes do not cover the sphere. -/
theorem exists_notMem_tubeSet (T : Knot.Tube K) :
    ∃ c : EuclideanSpace ℝ (Fin 4), ‖c‖ = 1 ∧ c ∉ tubeSet T := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨EuclideanSpace.single 0 1, by simp, fun ⟨i, _⟩ => i.elim0⟩
  · refine ⟨T ⟨0, hn⟩ (0, 2), mem_sphere_zero_iff_norm.1 (T _ _).2, ?_⟩
    rintro ⟨i, t, b, hb, e⟩
    rw [(T.injective (Subtype.ext e)).2.1] at hb
    norm_num at hb

variable {T : Knot.Tube K} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {φ : Trace (attachingMap T) ≃ₜ W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {h : Fin n → EuclideanSpace ℝ (Fin 4) → W}

/-- The maps of a 2-handlebody with smooth corners cover it by the ball and by the rounded
handles. -/
theorem IsSmoothTwoHandlebodyData.isBallCover (hd : IsSmoothTwoHandlebodyData o T φ g h) :
    IsBallCover g h (DualHandles.handlePoint '' (closedBall 0 1 ×ˢ closedBall 0 1)) := by
  obtain ⟨⟨hg, hη, -, -, -⟩, hgs, hhs⟩ := hd
  refine ⟨hgs, fun p hp p' hp' e => ?_, ?_, ?_, fun x => ?_⟩
  · rw [hg ⟨p, hp⟩, hg ⟨p', hp'⟩] at e
    exact congrArg Subtype.val (Trace.ball_injective _ (φ.injective e))
  · rintro i _ ⟨q, hq, rfl⟩
    exact hhs i q hq
  · rintro i j _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
    have e1 := hη i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
    have e2 := hη j (⟨q'.1, hq'.1⟩, ⟨q'.2, hq'.2⟩)
    obtain ⟨rfl, h1⟩ := Trace.handle_injective (attachingMap T) (attachingMap_injective T)
      (φ.injective (e1.symm.trans (e.trans e2)))
    rw [show q = q' from Prod.ext (congrArg (fun z => (z.1 : ℂ)) h1)
      (congrArg (fun z => (z.2 : ℂ)) h1)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨y, rfl⟩ := φ.surjective x
    rcases Trace.exists_ball_or_handle _ y with ⟨p, rfl⟩ | ⟨i, q, rfl⟩
    · exact Or.inl ⟨p, p.2, hg p⟩
    · exact Or.inr ⟨i, _, ⟨(q.1, q.2), ⟨q.1.2, q.2.2⟩, rfl⟩, hη i q⟩

/-- The ball and the handle `i` are glued together where they are in the trace. -/
theorem IsSmoothTwoHandlebodyData.ball_eq_handle_iff (hd : IsSmoothTwoHandlebodyData o T φ g h)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {i : Fin n} {q : ℂ × ℂ} (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    g p = h i (DualHandles.handlePoint q) ↔
      ∃ a : Circle, (a : ℂ) = q.1 ∧ p = T i (Complex.arg q.1, q.2) := by
  have e1 := hd.1.1 ⟨p, hp⟩
  have e2 : h i (DualHandles.handlePoint q) = _ := hd.1.2.1 i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
  rw [e1, e2, φ.injective.eq_iff, Trace.ball_eq_handle_iff_exists]
  exact ⟨fun ⟨h, e⟩ => ⟨⟨q.1, mem_sphere_zero_iff_norm.2 h⟩, rfl, e⟩,
    fun ⟨a, ha, e⟩ => ⟨(congrArg norm ha).symm.trans a.norm_coe, e⟩⟩

/-- The ball meets the handles in the tubes. -/
theorem IsSmoothTwoHandlebodyData.mem_tubeSet_iff (hd : IsSmoothTwoHandlebodyData o T φ g h)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p ∈ tubeSet T ↔
      ∃ i, g p ∈ h i '' (DualHandles.handlePoint '' (closedBall 0 1 ×ˢ closedBall 0 1)) := by
  constructor
  · rintro ⟨i, t, b, hb, rfl⟩
    have hq : ((Circle.exp t : ℂ), b) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe _).le, mem_closedBall_zero_iff.2 hb⟩
    exact ⟨i, _, ⟨_, hq, rfl⟩, ((hd.ball_eq_handle_iff hp hq).2 ⟨Circle.exp t, rfl,
      (congrArg Subtype.val (T.apply_arg_exp i t b)).symm⟩).symm⟩
  · rintro ⟨i, _, ⟨q, hq, rfl⟩, e⟩
    obtain ⟨a, -, rfl⟩ := (hd.ball_eq_handle_iff hp hq).1 e.symm
    exact ⟨i, _, q.2, mem_closedBall_zero_iff.1 hq.2, rfl⟩

variable {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] {o' : Manifold.Orientation (𝓡∂ 4) W'}
  {φ' : Trace (attachingMap T) ≃ₜ W'} {g' : EuclideanSpace ℝ (Fin 4) → W'}
  {h' : Fin n → EuclideanSpace ℝ (Fin 4) → W'}

/-- **Two 2-handlebodies with smooth corners along one tube are diffeomorphic**, with
orientations. -/
theorem IsSmoothTwoHandlebodyData.diffeomorphic (hd : IsSmoothTwoHandlebodyData o T φ g h)
    (hd' : IsSmoothTwoHandlebodyData o' T φ' g' h') : o.Diffeomorphic o' := by
  have H := hd.isBallCover
  have H' := hd'.isBallCover
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  have : T2Space W := φ.t2Space
  have : T2Space W' := φ'.t2Space
  set L : Set (EuclideanSpace ℝ (Fin 4)) :=
    DualHandles.handlePoint '' (closedBall 0 1 ×ˢ closedBall 0 1) with hL
  have hLB : L ⊆ closedBall 0 1 := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_closedBall_zero_iff.2 (DualHandles.norm_handlePoint_le
      (mem_closedBall_zero_iff.1 hq.1) (mem_closedBall_zero_iff.1 hq.2))
  have hLc : IsCompact L := ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
    ).image_of_continuousOn DualHandles.continuousOn_handlePoint
  have hCB : tubeSet T ⊆ closedBall 0 1 := by
    rintro _ ⟨i, t, b, -, rfl⟩
    exact sphere_subset_closedBall (T i _).2
  obtain ⟨c, hc, hcC⟩ := exists_notMem_tubeSet T
  obtain ⟨Ψ, Θ, hΘ, hΘs, hΨ⟩ := exists_diffeomorph_of_ballCover H H' hLc hLB (by
      rintro p hp i _ ⟨q, hq, rfl⟩
      rw [hd.ball_eq_handle_iff hp hq, hd'.ball_eq_handle_iff hp hq])
    (fun p hp => hd.mem_tubeSet_iff hp) hCB (tubeSet_subset_closure T) hc hcC
  have : ConnectedSpace W := φ.surjective.connectedSpace φ.continuous
  refine ⟨Ψ, (Manifold.Orientation.preserves_or_neg_of_diffeomorph o o' Ψ).resolve_right
    fun hneg => ?_⟩
  -- at the centre of the ball both maps keep the orientations
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_ball_self one_pos
  have h1 : Θ 1 0 ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_ball_zero_iff, ← sub_pos, ← sign_eq_one_iff, hΘs, sign_eq_one_iff]
    simp
  have hB : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 p := fun p hp =>
    mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have h2 := (hneg (g 0)).comp (hd.1.2.2.2.2 0 h0) (Ψ.contMDiff.mdifferentiable (by simp) _)
    (((H.ball_diffeo 0 (ball_subset_closedBall h0)).1.contMDiffAt (hB 0 h0)).mdifferentiableAt
      (by simp))
  have h3 := (hd'.1.2.2.2.2 (Θ 1 0) h1).comp
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hΘ.det_fderiv_pos 1 0))
    (((H'.ball_diffeo _ (ball_subset_closedBall h1)).1.contMDiffAt (hB _ h1)).mdifferentiableAt
      (by simp)) ((hΘ.contDiff 1).contMDiff.mdifferentiable (by simp) _)
  refine (h3.congr_of_eventuallyEq ?_).not_neg h2
  filter_upwards [hB 0 h0] with p hp using (hΨ p hp).symm

end Kirby
