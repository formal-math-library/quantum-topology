/-
The manifold glued along a collar is a 0-trace with a smooth corner.
-/
import Canon.Lemmas.Kirby.DualHandles.CollarGluing
import Canon.Lemmas.Kirby.SmoothZeroTrace
import Canon.Lemmas.Kirby.ZeroTrace.Gluing
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# A handle glued along a collar gives a 0-trace

Let a collar of the handle carry the attaching region to a tube of a knot whose parallels do not
link the knot.  Then the manifold glued along the collar is the 0-trace of the knot, its corner
rounded smoothly: the ball is included, continued by the inverse of the collar into the near part,
and the near part contains the handle.

## Main definitions

* `Kirby.DualHandles.RingCollar.traceBall`, `Kirby.DualHandles.RingCollar.traceHandle`: the maps
  of ball and handle.

## Main results

* `Kirby.DualHandles.RingCollar.exists_traceGluing`: it is the ball with the handle.
* `Kirby.DualHandles.RingCollar.isSmoothZeroTrace`: it is the 0-trace.
-/

open Set Metric Filter Function Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.DualHandles

/-- The handle lies in the near part. -/
theorem handlePoint_mem_nearPiece {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) : handlePoint q ∈ nearPiece := by
  obtain ⟨ha, hb⟩ := hq
  rw [mem_closedBall_zero_iff] at ha hb
  refine ⟨mem_closedBall_zero_iff.2 (norm_handlePoint_le ha hb), ?_⟩
  show ‖zPart (handlePoint q)‖ < 3 / 5
  linarith [norm_zPart_handlePoint_le ha hb]

namespace RingCollar

variable (J : RingCollar)

open Classical in
/-- The map of the ball. -/
def traceBall (p : EuclideanSpace ℝ (Fin 4)) : J.gluing.Space :=
  if p ∈ J.cut then J.gluing.inl (toNear (J.invFun p)) else J.gluing.inr (J.toFar p)

/-- The map of the near part, which contains the handle. -/
def traceNear (x : EuclideanSpace ℝ (Fin 4)) : J.gluing.Space := J.gluing.inl (toNear x)

/-- The part `r < 3/5` of the ring lies in the near part. -/
theorem nearRing_subset_nearPiece : nearRing ⊆ nearPiece := fun _ hx =>
  ⟨ring_subset_closedBall hx.1, hx.2⟩

/-- On the image of the collar the map of the ball is the inverse of the collar. -/
theorem traceBall_apply {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearRing) :
    J.traceBall (J x) = J.traceNear x := by
  by_cases hc : J x ∈ J.cut
  · rw [traceBall, if_pos hc, J.left_inv x hx, traceNear]
  have hf : J x ∈ J.far := ⟨J.mapsTo hx, hc⟩
  have hV : (⟨J x, hf⟩ : J.far) ∈ J.overlap := ⟨x, hx, rfl⟩
  rw [traceBall, if_neg hc, toFar, dif_pos hf, J.gluing.inr_of_mem hV]
  show J.gluing.inl (toNear (J.invFun (J x))) = _
  rw [J.left_inv x hx, traceNear]

/-- On the image of the collar the map of the ball is the inverse of the collar. -/
theorem traceBall_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ J '' nearRing) :
    J.traceBall p = J.gluing.inl (toNear (J.invFun p)) := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [J.traceBall_apply hx, J.left_inv x hx, traceNear]

/-- Off the removed set the map of the ball is the inclusion. -/
theorem traceBall_eq_inr {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∉ J.cut) :
    J.traceBall p = J.gluing.inr (J.toFar p) := by rw [traceBall, if_neg hp]

/-- The inverse of the collar preserves the orientation. -/
theorem det_fderiv_invFun_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearRing) :
    0 < (fderiv ℝ J.invFun (J x)).det := by
  have hid : fderiv ℝ (J.invFun ∘ J) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    have : (𝓝[{x | ‖zPart x‖ < 3 / 5} ∩ interior solidRing] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1
        (isOpen_near.inter_closure ⟨hx.2, closure_interior_ring.ge hx.1⟩)
    have hc : ContDiffAt ℝ ∞ (J.invFun ∘ J) x := (J.smooth_inv x hx).comp x (J.smooth x hx)
    refine tendsto_nhds_unique (f := fderiv ℝ (J.invFun ∘ J))
      (l := 𝓝[{x | ‖zPart x‖ < 3 / 5} ∩ interior solidRing] x)
      ((hc.continuousAt_fderiv (by simp)).mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_))
    have h : J.invFun ∘ J =ᶠ[𝓝 y] id := by
      filter_upwards [isOpen_near.mem_nhds hy.1, mem_interior_iff_mem_nhds.1 hy.2]
        with z hz hz' using J.left_inv z ⟨hz', hz⟩
    rw [h.fderiv_eq, fderiv_id]
  rw [fderiv_comp x ((J.smooth_inv x hx).differentiableAt (by simp))
    ((J.smooth x hx).differentiableAt (by simp))] at hid
  have h := congrArg ContinuousLinearMap.det hid
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at h
  refine pos_of_mul_pos_left (b := (fderiv ℝ J x).det) ?_ (J.det_pos x hx).le
  exact (h.trans LinearMap.det_id).symm ▸ one_pos

/-- The near part is open in the closed ball. -/
theorem eventually_mem_nearPiece {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearPiece) :
    ∀ᶠ y in 𝓝[closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1] x, y ∈ nearPiece := by
  filter_upwards [nhdsWithin_le_nhds (isOpen_near.mem_nhds hx.2), self_mem_nhdsWithin]
    with y hy hy' using ⟨hy', hy⟩

/-- The map of the near part is a local diffeomorphism. -/
theorem isLocalDiffeomorphWithinAt_traceNear {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearPiece) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) J.traceNear (closedBall 0 1) x := by
  have hud : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) x :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) x hx.1
  refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart_near finrank_euclideanSpace_fin
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inl J.isSmooth_gluing)
    (G := toNear) (F := id) hud (Eventually.of_forall fun _ => rfl) rfl
    ((eventually_mem_nearPiece hx).mono fun y hy => val_toNear hy) (val_toNear hx)
    contDiffAt_id ?_
  rw [fderiv_id]
  exact fun v w e => e

/-- The map of the near part carries neighbourhoods in the closed ball onto neighbourhoods. -/
theorem map_traceNear {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearPiece) :
    map J.traceNear (𝓝[closedBall 0 1] x) = 𝓝 (J.traceNear x) := by
  have h : 𝓝[closedBall 0 1] x = map Subtype.val (𝓝 (⟨x, hx⟩ : nearPiece)) := by
    rw [map_nhds_subtype_val]
    exact (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_near.mem_nhds hx.2))).symm
  have hn : ∀ y : nearPiece, J.traceNear y = J.gluing.inl y := fun y => by
    rw [traceNear, toNear, dif_pos y.2]
  rw [h, Filter.map_map, hn ⟨x, hx⟩, ← J.gluing.isOpenEmbedding_inl.map_nhds_eq]
  exact congrArg (fun f => map f _) (funext hn)

/-- The map of the ball is a local diffeomorphism at every point of the closed ball. -/
theorem isLocalDiffeomorphWithinAt_traceBall {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) J.traceBall (closedBall 0 1) p := by
  have hud : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) p hp
  by_cases hc : p ∈ J.cut
  · obtain ⟨x, hx, rfl⟩ := hc
    have hx' := mem_nearRing hx
    have hev := J.eventually_mem x hx'
    have hval : ∀ y ∈ J '' nearRing,
        (toNear (J.invFun y) : EuclideanSpace ℝ (Fin 4)) = J.invFun y := by
      rintro _ ⟨z, hz, rfl⟩
      rw [J.left_inv z hz]
      exact val_toNear (nearRing_subset_nearPiece hz)
    refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart_near finrank_euclideanSpace_fin
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl J.isSmooth_gluing)
      (G := fun y => toNear (J.invFun y)) (F := J.invFun) hud
      (hev.mono fun y hy => J.traceBall_eq hy) (J.traceBall_eq ⟨x, hx', rfl⟩)
      (hev.mono hval) (hval _ ⟨x, hx', rfl⟩) (J.smooth_inv x hx') ?_
    exact (LinearMap.equivOfDetNeZero (fderiv ℝ J.invFun (J x)).toLinearMap
      (J.det_fderiv_invFun_pos hx').ne').injective
  · have hev : ∀ᶠ x in 𝓝[closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1] p, x ∈ J.far := by
      filter_upwards [nhdsWithin_le_nhds (J.isCompact_cut.isClosed.isOpen_compl.mem_nhds hc),
        self_mem_nhdsWithin] with x hx hx' using ⟨hx', hx⟩
    refine isLocalDiffeomorphWithinAt_of_factor J.exists_domainChart_far
      finrank_euclideanSpace_fin
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr J.isSmooth_gluing)
      (G := J.toFar) (F := id) hud
      (hev.mono fun x hx => J.traceBall_eq_inr hx.2) (J.traceBall_eq_inr hc)
      (hev.mono fun x hx => J.val_toFar hx) (J.val_toFar ⟨hp, hc⟩) contDiffAt_id ?_
    rw [fderiv_id]
    exact fun v w e => e

/-- The map of the handle. -/
def traceHandle (q : ℂ × ℂ) : J.gluing.Space := J.traceNear (handlePoint q)

/-- The map of the ball is continuous on the closed ball. -/
theorem continuousOn_traceBall : ContinuousOn J.traceBall (closedBall 0 1) := fun _ hp =>
  (J.isLocalDiffeomorphWithinAt_traceBall hp).1.continuousWithinAt

/-- The map of the handle is continuous on the bidisc. -/
theorem continuousOn_traceHandle :
    ContinuousOn J.traceHandle (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  refine J.gluing.continuous_inl.comp_continuousOn ?_
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  exact continuousOn_handlePoint.congr fun q hq => val_toNear (handlePoint_mem_nearPiece hq)

/-- The map of the handle is a local diffeomorphism off the torus. -/
theorem isLocalDiffeomorphWithinAt_traceHandle {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) J.traceHandle
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q := by
  obtain ⟨hd, hb⟩ := contDiffAt_and_bijective_handlePoint (mem_closedBall_zero_iff.1 hq.1)
    (mem_closedBall_zero_iff.1 hq.2) h
  refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart_near
    (by rw [finrank_prod, Complex.finrank_real_complex])
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inl J.isSmooth_gluing)
    (G := fun x => toNear (handlePoint x)) (F := handlePoint)
    ((uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _)) ?_) q hq)
    (Eventually.of_forall fun _ => rfl) rfl ?_ (val_toNear (handlePoint_mem_nearPiece hq)) hd hb.1
  · rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.2 one_pos).prod (nonempty_ball.2 one_pos)
  · filter_upwards [self_mem_nhdsWithin] with x hx
      using val_toNear (handlePoint_mem_nearPiece hx)

/-- The map of the near part is injective. -/
theorem injOn_traceNear : InjOn J.traceNear nearPiece := fun x hx y hy e => by
  have h := congrArg Subtype.val (J.gluing.inl_injective e)
  rwa [val_toNear hx, val_toNear hy] at h

/-- A value of the map of the ball is one of the map of the near part only on the collar. -/
theorem traceBall_eq_traceNear_iff {p x : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx : x ∈ nearPiece) :
    J.traceBall p = J.traceNear x ↔ x ∈ nearRing ∧ J x = p := by
  refine ⟨fun e => ?_, fun ⟨hr, e⟩ => e ▸ J.traceBall_apply hr⟩
  by_cases hc : p ∈ J.cut
  · obtain ⟨y, hy, rfl⟩ := hc
    have hy' := mem_nearRing hy
    rw [J.traceBall_apply hy'] at e
    obtain rfl := J.injOn_traceNear (nearRing_subset_nearPiece hy') hx e
    exact ⟨hy', rfl⟩
  · rw [J.traceBall_eq_inr hc, traceNear] at e
    obtain ⟨hU, e'⟩ := J.gluing.inl_eq_inr_iff.1 e.symm
    have hr : x ∈ nearRing := by
      have := mem_nearRing_of_mem_nearOverlap hU
      rwa [val_toNear hx] at this
    refine ⟨hr, ?_⟩
    have e2 := congrArg Subtype.val e'
    rw [J.val_toFar ⟨hp, hc⟩] at e2
    rw [← e2]
    exact ((J.val_toFar_apply hU).trans (congrArg J (val_toNear hx))).symm

/-- The map of the ball is injective on the closed ball. -/
theorem injOn_traceBall : InjOn J.traceBall (closedBall 0 1) := by
  intro p hp p' hp' e
  by_cases hc : p ∈ J.cut
  · obtain ⟨x, hx, rfl⟩ := hc
    rw [J.traceBall_apply (mem_nearRing hx)] at e
    exact ((J.traceBall_eq_traceNear_iff hp'
      (nearRing_subset_nearPiece (mem_nearRing hx))).1 e.symm).2
  by_cases hc' : p' ∈ J.cut
  · obtain ⟨x, hx, rfl⟩ := hc'
    rw [J.traceBall_apply (mem_nearRing hx)] at e
    exact ((J.traceBall_eq_traceNear_iff hp
      (nearRing_subset_nearPiece (mem_nearRing hx))).1 e).2.symm
  · rw [J.traceBall_eq_inr hc, J.traceBall_eq_inr hc'] at e
    have e' := congrArg Subtype.val (J.gluing.inr_injective e)
    rwa [J.val_toFar ⟨hp, hc⟩, J.val_toFar ⟨hp', hc'⟩] at e'

/-- The part of the handle in the ring is the attaching region. -/
theorem handlePoint_mem_nearRing_iff {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    handlePoint q ∈ nearRing ↔ ‖q.1‖ = 1 :=
  (and_iff_left (handlePoint_mem_nearPiece hq).2).trans
    (handlePoint_mem_ring_iff (mem_closedBall_zero_iff.1 hq.1) (mem_closedBall_zero_iff.1 hq.2))

/-- The glued space is covered by the ball and the handle. -/
theorem surjective_trace (z : J.gluing.Space) :
    (∃ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, J.traceBall p = z) ∨
      ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, J.traceHandle q = z := by
  obtain ⟨x | y, rfl⟩ := J.gluing.surjective_proj z
  · obtain ⟨x, hx⟩ := x
    have hx1 := mem_closedBall_zero_iff.1 hx.1
    have hn : J.traceNear x = J.gluing.inl ⟨x, hx⟩ := by rw [traceNear, toNear, dif_pos hx]
    by_cases hr : x ∈ solidRing
    · exact Or.inl ⟨J x, J.mapsTo ⟨hr, hx.2⟩, (J.traceBall_apply ⟨hr, hx.2⟩).trans hn⟩
    · have hr2 : ‖zPart x‖ ≤ 1 / 2 :=
        le_of_not_ge fun h => hr ((mem_ring_iff_of_half_le h).2 hx1)
      have hm : x ∈ handlePoint '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
        rw [image_handlePoint]
        exact ⟨hx1, hr2, fun h => hr (interior_subset h)⟩
      obtain ⟨q, hq, rfl⟩ := hm
      exact Or.inr ⟨q, hq, hn⟩
  · refine Or.inl ⟨y, y.2.1, ?_⟩
    rw [J.traceBall_eq_inr y.2.2, toFar, dif_pos y.2]
    rfl

/-- The map of the ball preserves orientation in the open ball. -/
theorem preservesAt_traceBall {oA : Manifold.Orientation (𝓡∂ 4) nearPiece}
    {oB : Manifold.Orientation (𝓡∂ 4) J.far} {o : Manifold.Orientation (𝓡∂ 4) J.gluing.Space}
    (hA : oA.Preserves (Manifold.Orientation.euclidean 4) Subtype.val)
    (hB : oB.Preserves (Manifold.Orientation.euclidean 4) Subtype.val)
    (hl : oA.Preserves o J.gluing.inl) (hr : oB.Preserves o J.gluing.inr)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Manifold.Orientation.euclidean 4).PreservesAt o J.traceBall p := by
  have hb : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 p :=
    mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  by_cases hc : p ∈ J.cut
  · obtain ⟨x, hx, rfl⟩ := hc
    have hx' := mem_nearRing hx
    have hev := J.eventually_mem x hx'
    rw [nhdsWithin_eq_nhds.2 hb] at hev
    have hs := J.smooth_inv x hx'
    have heq : Subtype.val ∘ (fun y => toNear (J.invFun y)) =ᶠ[𝓝 (J x)] J.invFun := by
      filter_upwards [hev] with y hy
      obtain ⟨z, hz, rfl⟩ := hy
      show (toNear (J.invFun (J z)) : EuclideanSpace ℝ (Fin 4)) = J.invFun (J z)
      rw [J.left_inv z hz]
      exact val_toNear (nearRing_subset_nearPiece hz)
    have hG : MDifferentiableAt (𝓡 4) (𝓡∂ 4) (fun y => toNear (J.invFun y)) (J x) :=
      (Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart_near _ _ _
        (hs.contMDiffAt.congr_of_eventuallyEq heq)).mdifferentiableAt (by simp)
    refine (Manifold.Orientation.PreservesAt.comp (hl _) (preservesAt_of_factor hA
      (Manifold.DomainChart.contMDiff_val exists_domainChart_near)
      (Manifold.Orientation.preservesAt_id _ (J x)) mdifferentiableAt_id hG
      (hs.differentiableAt (by simp)) (J.det_fderiv_invFun_pos hx') heq)
      ((Manifold.OpenGluing.contMDiff_inl J.isSmooth_gluing _).mdifferentiableAt
        (by simp)) hG).congr_of_eventuallyEq ?_
    exact hev.mono fun y hy => (J.traceBall_eq hy).symm
  · have hev : ∀ᶠ x in 𝓝 p, x ∈ J.far := by
      filter_upwards [J.isCompact_cut.isClosed.isOpen_compl.mem_nhds hc, hb]
        with x hx hx' using ⟨hx', hx⟩
    have heq : Subtype.val ∘ J.toFar =ᶠ[𝓝 p] id := hev.mono fun x hx => J.val_toFar hx
    have hG : MDifferentiableAt (𝓡 4) (𝓡∂ 4) J.toFar p :=
      (Manifold.DomainChart.contMDiffAt_of_comp_val J.exists_domainChart_far _ _ _
        (contMDiffAt_id.congr_of_eventuallyEq heq)).mdifferentiableAt (by simp)
    refine (Manifold.Orientation.PreservesAt.comp (hr _) (preservesAt_of_factor hB
      (Manifold.DomainChart.contMDiff_val J.exists_domainChart_far)
      (Manifold.Orientation.preservesAt_id _ p) mdifferentiableAt_id hG
      differentiableAt_id (by simp [ContinuousLinearMap.det]) heq)
      ((Manifold.OpenGluing.contMDiff_inr J.isSmooth_gluing _).mdifferentiableAt
        (by simp)) hG).congr_of_eventuallyEq ?_
    exact hev.mono fun x hx => (J.traceBall_eq_inr hx.2).symm

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The glued manifold is glued from the ball and one handle along a tube that is the image of the
attaching region. -/
theorem exists_traceGluing (T : Knot.Tube K)
    (hT : ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      J (lowPoint ((Circle.exp t : ℂ), p)) = (T 0 (t, p) : EuclideanSpace ℝ (Fin 4))) :
    ∃ G : TraceGluing T J.gluing.Space,
      G.ball = J.traceBall ∧ G.handle = J.traceNear ∘ handlePoint := by
  have hat : ∀ (a : Circle) (b : closedBall (0 : ℂ) 1),
      (attachingMap T 0 (a, b) : EuclideanSpace ℝ (Fin 4)) =
        J (handlePoint ((a : ℂ), (b : ℂ))) := fun a b => by
    rw [attachingMap, ← hT _ _ (mem_closedBall_zero_iff.1 b.2), Circle.exp_arg,
      handlePoint_eq_lowPoint a.norm_coe (mem_closedBall_zero_iff.1 b.2)]
  set t := attachingMap T
  have hmem : ∀ q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
      ((q.1 : ℂ), (q.2 : ℂ)) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun q =>
    ⟨q.1.2, q.2.2⟩
  let pre := Sum.elim (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 => J.traceBall p)
    fun q : Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
      J.traceHandle ((q.2.1 : ℂ), (q.2.2 : ℂ))
  let f : Trace t → J.gluing.Space := Quot.lift pre fun x y hxy => by
    obtain ⟨i, a, b, rfl, rfl⟩ := hxy
    obtain rfl := Subsingleton.elim i 0
    show J.traceBall (t 0 (a, b) : EuclideanSpace ℝ (Fin 4)) = J.traceHandle (↑a, ↑b)
    rw [hat]
    exact J.traceBall_apply ((handlePoint_mem_nearRing_iff
      ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, b.2⟩).2 a.norm_coe)
  have hfc : Continuous f := (Trace.isQuotientMap_mk t).continuous_iff.2 (Continuous.sumElim
    (J.continuousOn_traceBall.comp_continuous continuous_subtype_val fun p => p.2)
    (J.continuousOn_traceHandle.comp_continuous
      ((continuous_subtype_val.comp continuous_snd.fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd)) fun q => hmem q.2))
  have hmix : ∀ p r, f (Trace.ball t p) = f (Trace.handle t 0 r) →
      Trace.ball t p = Trace.handle t 0 r := fun p r e => by
    obtain ⟨h1, h2⟩ :=
      (J.traceBall_eq_traceNear_iff p.2 (handlePoint_mem_nearPiece (hmem r))).1 e
    have h3 := (handlePoint_mem_nearRing_iff (hmem r)).1 h1
    refine (Trace.ball_eq_handle_iff_exists t).2 ⟨h3, ?_⟩
    exact h2.symm.trans (hat ⟨r.1, mem_sphere_zero_iff_norm.2 h3⟩ r.2).symm
  have hfi : Injective f := by
    intro x y e
    rcases Trace.exists_ball_or_handle t x with ⟨p, rfl⟩ | ⟨i, r, rfl⟩ <;>
      rcases Trace.exists_ball_or_handle t y with ⟨p', rfl⟩ | ⟨j, r', rfl⟩
    · exact congrArg _ (Subtype.ext (J.injOn_traceBall p.2 p'.2 e))
    · obtain rfl := Subsingleton.elim j 0
      exact hmix p r' e
    · obtain rfl := Subsingleton.elim i 0
      exact (hmix p' r e.symm).symm
    · obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (injOn_handlePoint (hmem r) (hmem r')
        (J.injOn_traceNear (handlePoint_mem_nearPiece (hmem r))
          (handlePoint_mem_nearPiece (hmem r')) e))
      exact congrArg _ (Prod.ext (Subtype.ext e1) (Subtype.ext e2))
  have hfs : Surjective f := fun z => by
    rcases J.surjective_trace z with ⟨p, hp, e⟩ | ⟨q, hq, e⟩
    · exact ⟨Trace.ball t ⟨p, hp⟩, e⟩
    · exact ⟨Trace.handle t 0 (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), e⟩
  have : CompactSpace (Trace t) := ⟨by
    rw [← (Trace.surjective_mk t).range_eq]
    exact isCompact_range (Trace.continuous_mk _)⟩
  have := J.t2Space_gluing
  exact ⟨⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc,
    J.traceBall, J.traceHandle, fun p => rfl, fun q => rfl,
    fun p hp => J.isLocalDiffeomorphWithinAt_traceBall hp.1,
    fun q hq => J.isLocalDiffeomorphWithinAt_traceHandle hq.1 fun h => hq.2
      ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩⟩, rfl, rfl⟩

/-- **The manifold glued along a collar is the 0-trace** of a knot with a tube that is the image
of the attaching region, the parallels of the tube not linking the knot. -/
theorem isSmoothZeroTrace (T : Knot.Tube K)
    (hT : ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      J (lowPoint ((Circle.exp t : ℂ), p)) = (T 0 (t, p) : EuclideanSpace ℝ (Fin 4)))
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = 0)
    {oA : Manifold.Orientation (𝓡∂ 4) nearPiece} {oB : Manifold.Orientation (𝓡∂ 4) J.far}
    {o : Manifold.Orientation (𝓡∂ 4) J.gluing.Space}
    (hA : oA.Preserves (Manifold.Orientation.euclidean 4) Subtype.val)
    (hB : oB.Preserves (Manifold.Orientation.euclidean 4) Subtype.val)
    (hl : oA.Preserves o J.gluing.inl) (hr : oB.Preserves o J.gluing.inr) :
    IsSmoothZeroTrace K J.gluing.Space o := by
  obtain ⟨⟨φ, _, _, hφ, hφ', hb, hh⟩, rfl, rfl⟩ := J.exists_traceGluing T hT
  exact ⟨J.isManifold_gluing, T, hlk, φ, J.traceBall, J.traceNear,
    ⟨hφ, hφ', hb, hh, fun p hp => J.preservesAt_traceBall hA hB hl hr hp⟩,
    fun p hp => J.isLocalDiffeomorphWithinAt_traceBall hp,
    fun q hq => (eventually_mem_nearPiece (handlePoint_mem_nearPiece hq)).mono fun p hp =>
      ⟨J.isLocalDiffeomorphWithinAt_traceNear hp, J.map_traceNear hp⟩⟩

end RingCollar

end Kirby.DualHandles
