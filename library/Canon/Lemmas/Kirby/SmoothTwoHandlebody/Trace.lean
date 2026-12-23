/-
The manifold glued along collars of several handles is a 2-handlebody with smooth corners.
-/
import Canon.Lemmas.Kirby.DualHandles.CollarTrace
import Canon.Lemmas.Kirby.SmoothTwoHandlebody
import Canon.Lemmas.Kirby.SmoothTwoHandlebody.Gluing

/-!
# Handles glued along collars give a 2-handlebody

Let disjoint collars of the handle carry the attaching regions to the components of a tube of a
link.  Then the manifold glued along the collars is the ball with a handle attached along each
component of the tube, the corners rounded smoothly.

## Main definitions

* `Kirby.DualHandles.handlesBall`, `Kirby.DualHandles.handlesNear`: the maps of the ball and of the
  near parts, which contain the handles.

## Main results

* `Kirby.DualHandles.exists_isSmoothTwoHandlebodyData`.
-/

open Set Metric Filter Function Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ} [NeZero n] {J : Fin n → RingCollar} (hJ : AreDisjoint J)

open Classical in
/-- The map of the ball. -/
def handlesBall (p : EuclideanSpace ℝ (Fin 4)) : (handlesGluing hJ).Space :=
  if p ∈ cuts J then
    (handlesGluing hJ).inl (collarIndex J p, toNear ((J (collarIndex J p)).invFun p))
  else (handlesGluing hJ).inr (toFarRegion hJ p)

/-- The map of the near part of a handle, which contains the handle. -/
def handlesNear (i : Fin n) (x : EuclideanSpace ℝ (Fin 4)) : (handlesGluing hJ).Space :=
  (handlesGluing hJ).inl (i, toNear x)

/-- On the image of a collar the map of the ball is the inverse of the collar. -/
theorem handlesBall_apply (i : Fin n) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearRing) :
    handlesBall hJ (J i x) = handlesNear hJ i x := by
  have hi : collarIndex J (J i x) = i := collarIndex_eq hJ ⟨x, hx, rfl⟩
  by_cases hc : J i x ∈ cuts J
  · rw [handlesBall, if_pos hc, hi, (J i).left_inv x hx, handlesNear]
  have hf : J i x ∈ farRegion J := ⟨(J i).mapsTo hx, hc⟩
  have hV : (⟨J i x, hf⟩ : farRegion J) ∈ ballOverlap J := ⟨i, x, hx, rfl⟩
  rw [handlesBall, if_neg hc, toFarRegion, dif_pos hf, (handlesGluing hJ).inr_of_mem hV]
  show (handlesGluing hJ).inl (collarIndex J (J i x), toNear ((J (collarIndex J (J i x))).invFun _))
    = _
  rw [hi, (J i).left_inv x hx, handlesNear]

/-- On the image of a collar the map of the ball is the inverse of the collar. -/
theorem handlesBall_eq {i : Fin n} {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ J i '' nearRing) :
    handlesBall hJ p = (handlesGluing hJ).inl (i, toNear ((J i).invFun p)) := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [handlesBall_apply hJ i hx, (J i).left_inv x hx, handlesNear]

/-- Off the removed set the map of the ball is the inclusion. -/
theorem handlesBall_eq_inr {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∉ cuts J) :
    handlesBall hJ p = (handlesGluing hJ).inr (toFarRegion hJ p) := by rw [handlesBall, if_neg hp]

/-- The inclusion of a copy of the near part is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inl_handlesGluing (i : Fin n) (x : nearPiece) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun z => (handlesGluing hJ).inl (i, z)) x :=
  (Manifold.isLocalDiffeomorphAt_copy i x).comp (𝓡∂ 4) (handlesGluing hJ).Space
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (isSmooth_handlesGluing hJ) (i, x))

/-- The map of the near part is a local diffeomorphism. -/
theorem isLocalDiffeomorphWithinAt_handlesNear (i : Fin n) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ nearPiece) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (handlesNear hJ i) (closedBall 0 1) x := by
  have hud : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) x :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) x hx.1
  refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart_near finrank_euclideanSpace_fin
    (isLocalDiffeomorphAt_inl_handlesGluing hJ i)
    (G := toNear) (F := id) hud (Eventually.of_forall fun _ => rfl) rfl
    ((RingCollar.eventually_mem_nearPiece hx).mono fun y hy => val_toNear hy) (val_toNear hx)
    contDiffAt_id ?_
  rw [fderiv_id]
  exact fun v w e => e

/-- The map of the near part carries neighbourhoods in the closed ball onto neighbourhoods. -/
theorem map_handlesNear (i : Fin n) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearPiece) :
    map (handlesNear hJ i) (𝓝[closedBall 0 1] x) = 𝓝 (handlesNear hJ i x) := by
  have h : 𝓝[closedBall 0 1] x = map Subtype.val (𝓝 (⟨x, hx⟩ : nearPiece)) := by
    rw [map_nhds_subtype_val]
    exact (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_near.mem_nhds hx.2))).symm
  have hn : ∀ y : nearPiece, handlesNear hJ i y = (handlesGluing hJ).inl (i, y) := fun y => by
    rw [handlesNear, toNear, dif_pos y.2]
  have he := ((handlesGluing hJ).isOpenEmbedding_inl.comp
    (Manifold.isOpenEmbedding_copy i)).map_nhds_eq (⟨x, hx⟩ : nearPiece)
  rw [h, Filter.map_map, hn ⟨x, hx⟩]
  exact (congrArg (fun f => map f _) (funext hn)).trans he

/-- The map of the ball is a local diffeomorphism at every point of the closed ball. -/
theorem isLocalDiffeomorphWithinAt_handlesBall {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (handlesBall hJ) (closedBall 0 1) p := by
  have hud : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) p hp
  by_cases hc : p ∈ cuts J
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hc
    have hx' := RingCollar.mem_nearRing hx
    have hev := (J i).eventually_mem x hx'
    have hval : ∀ y ∈ J i '' nearRing,
        (toNear ((J i).invFun y) : EuclideanSpace ℝ (Fin 4)) = (J i).invFun y := by
      rintro _ ⟨z, hz, rfl⟩
      rw [(J i).left_inv z hz]
      exact val_toNear (RingCollar.nearRing_subset_nearPiece hz)
    refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart_near finrank_euclideanSpace_fin
      (isLocalDiffeomorphAt_inl_handlesGluing hJ i)
      (G := fun y => toNear ((J i).invFun y)) (F := (J i).invFun) hud
      (hev.mono fun y hy => handlesBall_eq hJ hy) (handlesBall_eq hJ ⟨x, hx', rfl⟩)
      (hev.mono hval) (hval _ ⟨x, hx', rfl⟩) ((J i).smooth_inv x hx') ?_
    exact (LinearMap.equivOfDetNeZero (fderiv ℝ (J i).invFun (J i x)).toLinearMap
      ((J i).det_fderiv_invFun_pos hx').ne').injective
  · have hev : ∀ᶠ x in 𝓝[closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1] p, x ∈ farRegion J := by
      filter_upwards [nhdsWithin_le_nhds ((isCompact_cuts J).isClosed.isOpen_compl.mem_nhds hc),
        self_mem_nhdsWithin] with x hx hx' using ⟨hx', hx⟩
    refine isLocalDiffeomorphWithinAt_of_factor (exists_domainChart_farRegion J)
      finrank_euclideanSpace_fin
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr (isSmooth_handlesGluing hJ))
      (G := toFarRegion hJ) (F := id) hud
      (hev.mono fun x hx => handlesBall_eq_inr hJ hx.2) (handlesBall_eq_inr hJ hc)
      (hev.mono fun x hx => val_toFarRegion hJ hx) (val_toFarRegion hJ ⟨hp, hc⟩) contDiffAt_id ?_
    rw [fderiv_id]
    exact fun v w e => e

/-- The map of the ball is continuous on the closed ball. -/
theorem continuousOn_handlesBall : ContinuousOn (handlesBall hJ) (closedBall 0 1) := fun _ hp =>
  (isLocalDiffeomorphWithinAt_handlesBall hJ hp).1.continuousWithinAt

/-- The map of a handle is continuous on the bidisc. -/
theorem continuousOn_handlesNear_handlePoint (i : Fin n) :
    ContinuousOn (handlesNear hJ i ∘ handlePoint)
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  refine ((handlesGluing hJ).continuous_inl.comp
    (Continuous.prodMk_right i)).comp_continuousOn ?_
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  exact continuousOn_handlePoint.congr fun q hq => val_toNear (handlePoint_mem_nearPiece hq)

/-- The map of a handle is a local diffeomorphism off the torus. -/
theorem isLocalDiffeomorphWithinAt_handlesNear_handlePoint (i : Fin n) {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (handlesNear hJ i ∘ handlePoint)
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q := by
  obtain ⟨hd, hb⟩ := contDiffAt_and_bijective_handlePoint (mem_closedBall_zero_iff.1 hq.1)
    (mem_closedBall_zero_iff.1 hq.2) h
  refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart_near
    (by rw [finrank_prod, Complex.finrank_real_complex])
    (isLocalDiffeomorphAt_inl_handlesGluing hJ i)
    (G := fun x => toNear (handlePoint x)) (F := handlePoint)
    ((uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _)) ?_) q hq)
    (Eventually.of_forall fun _ => rfl) rfl ?_ (val_toNear (handlePoint_mem_nearPiece hq)) hd hb.1
  · rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.2 one_pos).prod (nonempty_ball.2 one_pos)
  · filter_upwards [self_mem_nhdsWithin] with x hx
      using val_toNear (handlePoint_mem_nearPiece hx)

/-- The maps of the near parts are injective, with disjoint images. -/
theorem eq_of_handlesNear_eq {i j : Fin n} {x y : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearPiece)
    (hy : y ∈ nearPiece) (e : handlesNear hJ i x = handlesNear hJ j y) : i = j ∧ x = y := by
  have h := (handlesGluing hJ).inl_injective e
  refine ⟨congrArg Prod.fst h, ?_⟩
  have h' := congrArg (fun z => (z.2 : EuclideanSpace ℝ (Fin 4))) h
  rwa [val_toNear hx, val_toNear hy] at h'

/-- A value of the map of the ball is one of the map of a near part only on the collar. -/
theorem handlesBall_eq_handlesNear_iff {i : Fin n} {p x : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx : x ∈ nearPiece) :
    handlesBall hJ p = handlesNear hJ i x ↔ x ∈ nearRing ∧ J i x = p := by
  refine ⟨fun e => ?_, fun ⟨hr, e⟩ => e ▸ handlesBall_apply hJ i hr⟩
  by_cases hc : p ∈ cuts J
  · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hc
    have hy' := RingCollar.mem_nearRing hy
    rw [handlesBall_apply hJ j hy'] at e
    obtain ⟨rfl, rfl⟩ := eq_of_handlesNear_eq hJ (RingCollar.nearRing_subset_nearPiece hy') hx e
    exact ⟨hy', rfl⟩
  · rw [handlesBall_eq_inr hJ hc, handlesNear] at e
    obtain ⟨hU, e'⟩ := (handlesGluing hJ).inl_eq_inr_iff.1 e.symm
    have hr : x ∈ nearRing := by
      have := RingCollar.mem_nearRing_of_mem_nearOverlap hU
      rwa [val_toNear hx] at this
    refine ⟨hr, ?_⟩
    have e2 := congrArg Subtype.val e'
    rw [val_toFarRegion hJ ⟨hp, hc⟩] at e2
    rw [← e2]
    exact ((val_toFarRegion_apply hJ hU).trans (congrArg (J i) (val_toNear hx))).symm

/-- The map of the ball is injective on the closed ball. -/
theorem injOn_handlesBall : InjOn (handlesBall hJ) (closedBall 0 1) := by
  intro p hp p' hp' e
  by_cases hc : p ∈ cuts J
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hc
    rw [handlesBall_apply hJ i (RingCollar.mem_nearRing hx)] at e
    exact ((handlesBall_eq_handlesNear_iff hJ hp'
      (RingCollar.nearRing_subset_nearPiece (RingCollar.mem_nearRing hx))).1 e.symm).2
  by_cases hc' : p' ∈ cuts J
  · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hc'
    rw [handlesBall_apply hJ i (RingCollar.mem_nearRing hx)] at e
    exact ((handlesBall_eq_handlesNear_iff hJ hp
      (RingCollar.nearRing_subset_nearPiece (RingCollar.mem_nearRing hx))).1 e).2.symm
  · rw [handlesBall_eq_inr hJ hc, handlesBall_eq_inr hJ hc'] at e
    have e' := congrArg Subtype.val ((handlesGluing hJ).inr_injective e)
    rwa [val_toFarRegion hJ ⟨hp, hc⟩, val_toFarRegion hJ ⟨hp', hc'⟩] at e'

/-- The glued space is covered by the ball and the handles. -/
theorem surjective_handles (z : (handlesGluing hJ).Space) :
    (∃ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, handlesBall hJ p = z) ∨
      ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        handlesNear hJ i (handlePoint q) = z := by
  obtain ⟨x | y, rfl⟩ := (handlesGluing hJ).surjective_proj z
  · obtain ⟨i, x, hx⟩ := x
    have hx1 := mem_closedBall_zero_iff.1 hx.1
    have hn : handlesNear hJ i x = (handlesGluing hJ).inl (i, ⟨x, hx⟩) := by
      rw [handlesNear, toNear, dif_pos hx]
    by_cases hr : x ∈ solidRing
    · exact Or.inl ⟨J i x, (J i).mapsTo ⟨hr, hx.2⟩, (handlesBall_apply hJ i ⟨hr, hx.2⟩).trans hn⟩
    · have hr2 : ‖zPart x‖ ≤ 1 / 2 :=
        le_of_not_ge fun h => hr ((mem_ring_iff_of_half_le h).2 hx1)
      have hm : x ∈ handlePoint '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
        rw [image_handlePoint]
        exact ⟨hx1, hr2, fun h => hr (interior_subset h)⟩
      obtain ⟨q, hq, rfl⟩ := hm
      exact Or.inr ⟨i, q, hq, hn⟩
  · refine Or.inl ⟨y, y.2.1, ?_⟩
    rw [handlesBall_eq_inr hJ y.2.2, toFarRegion, dif_pos y.2]
    rfl

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The glued manifold is the trace of a tube that is the image of the attaching regions. -/
theorem exists_homeomorph_trace (T : Knot.Tube K)
    (hT : ∀ (i : Fin n) (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      J i (lowPoint ((Circle.exp t : ℂ), p)) = (T i (t, p) : EuclideanSpace ℝ (Fin 4))) :
    ∃ φ : Trace (attachingMap T) ≃ₜ (handlesGluing hJ).Space,
      (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        handlesBall hJ p = φ (Trace.ball (attachingMap T) p)) ∧
      ∀ (i : Fin n) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
        handlesNear hJ i (handlePoint ((q.1 : ℂ), (q.2 : ℂ))) =
          φ (Trace.handle (attachingMap T) i q) := by
  have := t2Space_handlesGluing hJ
  have hD (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :
      ((q.1 : ℂ), (q.2 : ℂ)) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    Set.mk_mem_prod q.1.2 q.2.2
  -- the two maps agree on the attaching regions
  have hglue (i : Fin n) (a : Circle) (b : closedBall (0 : ℂ) 1) :
      handlesBall hJ (T i (Complex.arg (a : ℂ), (b : ℂ)) : EuclideanSpace ℝ (Fin 4)) =
        handlesNear hJ i (handlePoint ((a : ℂ), (b : ℂ))) := by
    have hb := mem_closedBall_zero_iff.1 b.2
    rw [← hT i _ _ hb, Circle.exp_arg, ← handlePoint_eq_lowPoint a.norm_coe hb]
    exact handlesBall_apply hJ i ((RingCollar.handlePoint_mem_nearRing_iff
      ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, b.2⟩).2 a.norm_coe)
  have hsound (i : Fin n) (a : Circle) (b : closedBall (0 : ℂ) 1) :
      Trace.ball (attachingMap T)
        ⟨(T i (Complex.arg (a : ℂ), (b : ℂ)) : EuclideanSpace ℝ (Fin 4)),
          sphere_subset_closedBall (T i _).2⟩ =
        Trace.handle (attachingMap T) i
          (⟨(a : ℂ), mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b) := by
    exact Quot.sound ⟨i, a, b, rfl, rfl⟩
  have hcases (z : Trace (attachingMap T)) :
      (∃ p, Trace.ball (attachingMap T) p = z) ∨
        ∃ i q, Trace.handle (attachingMap T) i q = z := by
    obtain ⟨x, hx⟩ := Quot.exists_rep z
    rcases x with p | ⟨i, q⟩
    · exact Or.inl ⟨p, hx⟩
    · exact Or.inr ⟨i, q, hx⟩
  have hc (i : Fin n) : Continuous fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
      handlesNear hJ i (handlePoint ((q.1 : ℂ), (q.2 : ℂ))) := by
    have hf : Continuous fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
        ((q.1 : ℂ), (q.2 : ℂ)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact (continuousOn_handlesNear_handlePoint hJ i).comp_continuous hf hD
  -- the map of the trace
  obtain ⟨F, hF, hFb, hFh⟩ : ∃ F : Trace (attachingMap T) → (handlesGluing hJ).Space,
      Continuous F ∧
      (∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        F (Trace.ball (attachingMap T) p) = handlesBall hJ p) ∧
      ∀ (i : Fin n) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
        F (Trace.handle (attachingMap T) i q) =
          handlesNear hJ i (handlePoint ((q.1 : ℂ), (q.2 : ℂ))) := by
    refine ⟨Quot.lift (Sum.elim (fun p => handlesBall hJ p.1)
      (fun y => handlesNear hJ y.1 (handlePoint (y.2.1.1, y.2.2.1)))) ?_,
      continuous_quot_lift _ ?_, fun _ => rfl, fun _ _ => rfl⟩
    · intro x y h
      obtain ⟨i, a, b, rfl, rfl⟩ := h
      exact hglue i a b
    · refine continuous_sum_dom.2 ⟨?_, ?_⟩
      · exact continuousOn_iff_continuous_restrict.1 (continuousOn_handlesBall hJ)
      · first
          | exact continuous_prod_of_discrete_left.2 hc
          | exact continuous_sigma hc
  have hmix (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin n)
      (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
      (e : F (Trace.ball (attachingMap T) p) = F (Trace.handle (attachingMap T) i q)) :
      Trace.ball (attachingMap T) p = Trace.handle (attachingMap T) i q := by
    have e' := (hFb p).symm.trans (e.trans (hFh i q))
    have h1 : ‖(q.1 : ℂ)‖ = 1 := (RingCollar.handlePoint_mem_nearRing_iff (hD q)).1
      ((handlesBall_eq_handlesNear_iff hJ p.2 (handlePoint_mem_nearPiece (hD q))).1 e').1
    have hm : (q.1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 h1
    have hg := hglue i ⟨(q.1 : ℂ), hm⟩ q.2
    have hp : (p : EuclideanSpace ℝ (Fin 4)) =
        (T i (Complex.arg (q.1 : ℂ), (q.2 : ℂ)) : EuclideanSpace ℝ (Fin 4)) :=
      injOn_handlesBall hJ p.2 (sphere_subset_closedBall (T i _).2) (e'.trans hg.symm)
    have hp' : p = ⟨(T i (Complex.arg (q.1 : ℂ), (q.2 : ℂ)) : EuclideanSpace ℝ (Fin 4)),
        sphere_subset_closedBall (T i _).2⟩ := Subtype.ext hp
    rw [hp']
    exact hsound i ⟨(q.1 : ℂ), hm⟩ q.2
  have hinj : Injective F := by
    intro z z' e
    obtain ⟨p, rfl⟩ | ⟨i, q, rfl⟩ := hcases z
    · obtain ⟨p', rfl⟩ | ⟨j, q', rfl⟩ := hcases z'
      · have hp : p = p' := Subtype.ext (injOn_handlesBall hJ p.2 p'.2
          ((hFb p).symm.trans (e.trans (hFb p'))))
        rw [hp]
      · exact hmix p j q' e
    · obtain ⟨p', rfl⟩ | ⟨j, q', rfl⟩ := hcases z'
      · exact (hmix p' i q e.symm).symm
      · obtain ⟨h1, h2⟩ := eq_of_handlesNear_eq hJ (handlePoint_mem_nearPiece (hD q))
          (handlePoint_mem_nearPiece (hD q')) ((hFh i q).symm.trans (e.trans (hFh j q')))
        have h3 := injOn_handlePoint (hD q) (hD q') h2
        have h4 : q = q' := Prod.ext (Subtype.ext (congrArg Prod.fst h3))
          (Subtype.ext (congrArg Prod.snd h3))
        rw [h1, h4]
  have hsurj : Surjective F := by
    intro z
    obtain ⟨p, hp, rfl⟩ | ⟨i, q, hq, rfl⟩ := surjective_handles hJ z
    · exact ⟨Trace.ball (attachingMap T) ⟨p, hp⟩, hFb ⟨p, hp⟩⟩
    · exact ⟨Trace.handle (attachingMap T) i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩),
        hFh i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)⟩
  have hcpt : CompactSpace (Trace (attachingMap T)) := by
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    first
      | infer_instance
      | exact Quot.compactSpace
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hF,
    fun p => (hFb p).symm, fun i q => (hFh i q).symm⟩

/-- The glued manifold has an orientation preserved by the map of the ball in the open ball. -/
theorem exists_orientation_handlesBall :
    ∃ o : Manifold.Orientation (𝓡∂ 4) (handlesGluing hJ).Space,
      ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (Manifold.Orientation.euclidean 4).PreservesAt o (handlesBall hJ) p := by
  obtain ⟨o₀⟩ := exists_orientation_handlesGluing hJ
  have hnh : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, closedBall 0 1 ∈ 𝓝 p := fun p hp =>
    mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  have hld := fun p (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
    isLocalDiffeomorphWithinAt_handlesBall hJ (ball_subset_closedBall hp)
  have hsm : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiffAt (𝓡 4) (𝓡∂ 4) 1 (handlesBall hJ) p := fun p hp =>
    ((hld p hp).1.contMDiffAt (hnh p hp)).of_le (by simp)
  have hbij : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Bijective (mfderiv (𝓡 4) (𝓡∂ 4) (handlesBall hJ) p) := fun p hp => by
    obtain ⟨-, A, hA, hb⟩ := hld p hp
    rw [(hA.hasMFDerivAt (hnh p hp)).mfderiv]
    exact hb
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_ball_self one_pos
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4) o₀
    (hbij 0 h0) with h | h <;>
    exact ⟨_, fun p hp => h.of_isPreconnected (convex_ball _ _).isPreconnected hsm hbij h0 hp⟩

/-- **The manifold glued along disjoint collars is the ball with smoothly rounded handles** attached
along a tube whose attaching regions are the images of those of the collars. -/
theorem exists_isSmoothTwoHandlebodyData (T : Knot.Tube K)
    (hT : ∀ (i : Fin n) (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      J i (lowPoint ((Circle.exp t : ℂ), p)) = (T i (t, p) : EuclideanSpace ℝ (Fin 4))) :
    ∃ (o : Manifold.Orientation (𝓡∂ 4) (handlesGluing hJ).Space)
      (φ : Trace (attachingMap T) ≃ₜ (handlesGluing hJ).Space),
      IsSmoothTwoHandlebodyData o T φ (handlesBall hJ) (handlesNear hJ) := by
  obtain ⟨o, ho⟩ := exists_orientation_handlesBall hJ
  obtain ⟨φ, hφ, hφ'⟩ := exists_homeomorph_trace hJ T hT
  exact ⟨o, φ, ⟨hφ, hφ', fun p hp => isLocalDiffeomorphWithinAt_handlesBall hJ hp.1,
      fun i q hq => isLocalDiffeomorphWithinAt_handlesNear_handlePoint hJ i hq.1 fun h => hq.2
        ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩, ho⟩,
    fun p hp => isLocalDiffeomorphWithinAt_handlesBall hJ hp,
    fun i q hq => (RingCollar.eventually_mem_nearPiece (handlePoint_mem_nearPiece hq)).mono
      fun p hp => ⟨isLocalDiffeomorphWithinAt_handlesNear hJ i hp, map_handlesNear hJ i hp⟩⟩

end Kirby.DualHandles
