/-
The glued manifold is the ball with a handle along the knot carried to the middle circle.
-/
import Canon.Lemmas.Kirby.DualHandles.Gluing
import Canon.Lemmas.Kirby.DualHandles.Handle
import Canon.Lemmas.Kirby.ZeroTrace.Gluing
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# The dual handles give a trace

Let a tube `T` of a knot in the sphere be the preimage of the parametrisation of the lower half of
the boundary of the ring under a spreading self-map `Φ`.  Then the manifold glued along `Φ` is made
of the ball and a handle attached along `T`: the ball is included, continued by `Φ` into the near
part, and the handle is the complement of the ring in the near part.

## Main definitions

* `Kirby.DualHandles.traceBall`, `Kirby.DualHandles.traceHandle`: the maps of ball and handle.

## Main results

* `Kirby.DualHandles.exists_traceGluing_ringGluing`.
-/

open Set Metric Filter Function Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.DualHandles

variable (Φ : RingMap) (hΦ : Φ.IsSpread)

/-- The points of the ring carried to `r ≤ 11/20`. -/
private def cutSet : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | p ∈ solidRing ∧ ‖zPart (Φ p)‖ ≤ 11 / 20}

/-- The closed ball without the points carried to `r ≤ 11/20`. -/
private def farPiece : Set (EuclideanSpace ℝ (Fin 4)) := closedBall 0 1 ∩ (cutSet Φ)ᶜ

/-- The removed set is closed. -/
private theorem isClosed_cutSet : IsClosed (cutSet Φ) :=
  ContinuousOn.preimage_isClosed_of_isClosed
    (fun x hx => (contDiff_zPart.continuous.norm.continuousAt.comp
      (Φ.smooth x hx).continuousAt).continuousWithinAt) isClosed_ring isClosed_Iic

/-- Charts of the far part. -/
private theorem exists_domainChart_far (p : farPiece Φ) :
    ∃ c : Manifold.DomainChart (𝓡∂ 4) (farPiece Φ), (p : EuclideanSpace ℝ (Fin 4)) ∈ c.source :=
  exists_domainChart_ballInter (isClosed_cutSet Φ).isOpen_compl p

private instance : ChartedSpace (EuclideanHalfSpace 4) (farPiece Φ) :=
  Manifold.DomainChart.chartedSpace (exists_domainChart_far Φ)

private instance : IsManifold (𝓡∂ 4) ∞ (farPiece Φ) :=
  Manifold.DomainChart.isManifold (exists_domainChart_far Φ)

private instance : IsManifold (𝓡∂ 4) 1 (farPiece Φ) := IsManifold.of_le (n := ∞) (by simp)

/-- The centre lies in the far part. -/
private theorem zero_mem_farPiece : (0 : EuclideanSpace ℝ (Fin 4)) ∈ farPiece Φ :=
  ⟨mem_closedBall_self zero_le_one, fun h => zPart_ne_zero h.1 (by simp [zPart])⟩

open Classical in
/-- A point of the far part, with a default value. -/
private def toFar (x : EuclideanSpace ℝ (Fin 4)) : farPiece Φ :=
  if h : x ∈ farPiece Φ then ⟨x, h⟩ else ⟨0, zero_mem_farPiece Φ⟩

/-- In the far part the point is the given one. -/
private theorem val_toFar {x : EuclideanSpace ℝ (Fin 4)} (h : x ∈ farPiece Φ) :
    (toFar Φ x : EuclideanSpace ℝ (Fin 4)) = x := by
  rw [toFar, dif_pos h]

/-- The overlap on the far side. -/
private def farOverlap : TopologicalSpace.Opens (farPiece Φ) :=
  ⟨{y | 11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖zPart (Φ (y : EuclideanSpace ℝ (Fin 4)))‖ < 3 / 5}, by
    refine ContinuousOn.isOpen_inter_preimage (s := {y : farPiece Φ |
      11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖})
      (f := fun y : farPiece Φ => ‖zPart (Φ (y : EuclideanSpace ℝ (Fin 4)))‖) (fun y hy => ?_)
      (isOpen_lt continuous_const (contDiff_zPart.continuous.comp continuous_subtype_val).norm)
      isOpen_Iio
    have hr : (y : EuclideanSpace ℝ (Fin 4)) ∈ solidRing :=
      (mem_ring_iff_of_half_le (by
        linarith [(show 11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ from hy)])).2
        (mem_closedBall_zero_iff.1 y.2.1)
    have h : ContinuousAt (fun x => ‖zPart (Φ x)‖) (y : EuclideanSpace ℝ (Fin 4)) :=
      contDiff_zPart.continuous.norm.continuousAt.comp (Φ.smooth _ hr).continuousAt
    exact (ContinuousAt.comp (f := Subtype.val) (g := fun x => ‖zPart (Φ x)‖) (x := y) h
      continuous_subtype_val.continuousAt).continuousWithinAt⟩

/-- The overlap on the far side lies in the ring. -/
private theorem mem_ring_of_mem_farOverlap {y : farPiece Φ} (hy : y ∈ farOverlap Φ) :
    (y : EuclideanSpace ℝ (Fin 4)) ∈ solidRing := by
  have h : 11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ ∧
    ‖zPart (Φ (y : EuclideanSpace ℝ (Fin 4)))‖ < 3 / 5 := hy
  exact (mem_ring_iff_of_half_le (by linarith [h.1])).2 (mem_closedBall_zero_iff.1 y.2.1)

/-- The inverse carries the near overlap into the far part. -/
private theorem invFun_mem_farPiece {x : nearPiece} (hx : x ∈ nearOverlap) :
    Φ.invFun (x : EuclideanSpace ℝ (Fin 4)) ∈ farPiece Φ := by
  have hr := mem_ring_of_mem_nearOverlap hx
  have h : 11 / 20 < ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ := hx
  refine ⟨ring_subset_closedBall (Φ.mapsTo_inv hr), fun hc => ?_⟩
  have h2 : ‖zPart (Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4))))‖ ≤ 11 / 20 := hc.2
  rw [Φ.right_inv _ hr] at h2
  linarith

/-- The self-map carries the far overlap into the near part. -/
private theorem apply_mem_nearPiece_of_mem_farOverlap {y : farPiece Φ} (hy : y ∈ farOverlap Φ) :
    Φ (y : EuclideanSpace ℝ (Fin 4)) ∈ nearPiece := by
  have h : 11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ ∧
    ‖zPart (Φ (y : EuclideanSpace ℝ (Fin 4)))‖ < 3 / 5 := hy
  exact ⟨ring_subset_closedBall (Φ.mapsTo (mem_ring_of_mem_farOverlap Φ hy)), h.2⟩

include hΦ in
/-- The inverse carries the near overlap to the far one. -/
private theorem toFar_mem_farOverlap {x : nearPiece} (hx : x ∈ nearOverlap) :
    toFar Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4))) ∈ farOverlap Φ := by
  have hr := mem_ring_of_mem_nearOverlap hx
  have h3 : ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ < 3 / 5 := x.2.2
  have hlt : ‖zPart (Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4))))‖ < 3 / 5 := by
    rw [Φ.right_inv _ hr]
    exact h3
  show 11 / 20 < ‖zPart (toFar Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4))) :
      EuclideanSpace ℝ (Fin 4))‖ ∧
    ‖zPart (Φ (toFar Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4))) :
      EuclideanSpace ℝ (Fin 4)))‖ < 3 / 5
  rw [val_toFar Φ (invFun_mem_farPiece Φ hx)]
  exact ⟨not_le.1 fun h => by linarith [(hΦ _ (Φ.mapsTo_inv hr) h).1], hlt⟩

/-- The self-map carries the far overlap to the near one. -/
private theorem toNear_mem_nearOverlap {y : farPiece Φ} (hy : y ∈ farOverlap Φ) :
    toNear (Φ (y : EuclideanSpace ℝ (Fin 4))) ∈ nearOverlap := by
  show 11 / 20 < ‖zPart (toNear (Φ (y : EuclideanSpace ℝ (Fin 4))) : EuclideanSpace ℝ (Fin 4))‖
  rw [val_toNear (apply_mem_nearPiece_of_mem_farOverlap Φ hy)]
  exact not_le.1 fun h => y.2.2 ⟨mem_ring_of_mem_farOverlap Φ hy, h⟩

private theorem toNear_toFar {x : nearPiece} (hx : x ∈ nearOverlap) :
    toNear (Φ (toFar Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4))) : EuclideanSpace ℝ (Fin 4))) =
      x :=
  Subtype.ext (by rw [val_toFar Φ (invFun_mem_farPiece Φ hx),
    Φ.right_inv _ (mem_ring_of_mem_nearOverlap hx), val_toNear x.2])

private theorem toFar_toNear {y : farPiece Φ} (hy : y ∈ farOverlap Φ) :
    toFar Φ (Φ.invFun (toNear (Φ (y : EuclideanSpace ℝ (Fin 4))) : EuclideanSpace ℝ (Fin 4))) =
      y :=
  Subtype.ext (by rw [val_toNear (apply_mem_nearPiece_of_mem_farOverlap Φ hy),
    Φ.left_inv _ (mem_ring_of_mem_farOverlap Φ hy), val_toFar Φ y.2])

/-- The gluing map is smooth. -/
private theorem contMDiffOn_toFar : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞
    (fun x : nearPiece => toFar Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4)))) nearOverlap := by
  intro x hx
  have hs : ContDiffAt ℝ ∞ Φ.invFun (x : EuclideanSpace ℝ (Fin 4)) :=
    Φ.smooth_inv _ (mem_ring_of_mem_nearOverlap hx)
  have heq : Subtype.val ∘ (fun x : nearPiece =>
      toFar Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4)))) =ᶠ[𝓝 x] Φ.invFun ∘ Subtype.val := by
    filter_upwards [nearOverlap.isOpen.mem_nhds hx] with y hy
      using val_toFar Φ (invFun_mem_farPiece Φ hy)
  exact (Manifold.DomainChart.contMDiffAt_of_comp_val (exists_domainChart_far Φ) _ _ _
    ((ContMDiffAt.comp (f := Subtype.val) (g := Φ.invFun) x hs.contMDiffAt
      (Manifold.DomainChart.contMDiff_val exists_domainChart_near).contMDiffAt
      ).congr_of_eventuallyEq heq)).contMDiffWithinAt

/-- The inverse of the gluing map is smooth. -/
private theorem contMDiffOn_toNear : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞
    (fun y : farPiece Φ => toNear (Φ (y : EuclideanSpace ℝ (Fin 4)))) (farOverlap Φ) := by
  intro y hy
  have hs : ContDiffAt ℝ ∞ Φ (y : EuclideanSpace ℝ (Fin 4)) :=
    Φ.smooth _ (mem_ring_of_mem_farOverlap Φ hy)
  have heq : Subtype.val ∘ (fun y : farPiece Φ =>
      toNear (Φ (y : EuclideanSpace ℝ (Fin 4)))) =ᶠ[𝓝 y] Φ ∘ Subtype.val := by
    filter_upwards [(farOverlap Φ).isOpen.mem_nhds hy] with x hx
      using val_toNear (apply_mem_nearPiece_of_mem_farOverlap Φ hx)
  exact (Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart_near _ _ _
    ((ContMDiffAt.comp (f := Subtype.val) (g := Φ) y hs.contMDiffAt
      (Manifold.DomainChart.contMDiff_val (exists_domainChart_far Φ)).contMDiffAt
      ).congr_of_eventuallyEq heq)).contMDiffWithinAt

set_option maxHeartbeats 1000000 in
-- Comparing the two pieces and their overlaps is slow.
/-- The near part and the far part, glued along the self-map. -/
private def ringGluing : Manifold.OpenGluing nearPiece (farPiece Φ) := by
  apply Manifold.OpenGluing.mk nearOverlap (farOverlap Φ)
    (fun x => toFar Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4))))
    (fun y => toNear (Φ (y : EuclideanSpace ℝ (Fin 4)))) <;>
  first
  | (have h := (contMDiffOn_toFar Φ).continuousOn; with_reducible_and_instances exact h)
  | (have h := (contMDiffOn_toNear Φ).continuousOn; with_reducible_and_instances exact h)
  | (intro _ hx; with_reducible_and_instances exact toFar_mem_farOverlap Φ hΦ hx)
  | (intro _ hy; with_reducible_and_instances exact toNear_mem_nearOverlap Φ hy)
  | (intro _ hx; with_reducible_and_instances exact toNear_toFar Φ hx)
  | (intro _ hy; with_reducible_and_instances exact toFar_toNear Φ hy)

/-- The gluing is smooth. -/
private theorem ringGluing_isSmooth : (ringGluing Φ hΦ).IsSmooth (𝓡∂ 4) ∞ :=
  ⟨fun x hx => by
    have hx' : x ∈ nearOverlap := hx
    have h := (contMDiffOn_toFar Φ).contMDiffAt (nearOverlap.isOpen.mem_nhds hx')
    exact h, fun y hy => by
    have hy' : y ∈ farOverlap Φ := hy
    have h := (contMDiffOn_toNear Φ).contMDiffAt ((farOverlap Φ).isOpen.mem_nhds hy')
    exact h⟩

/-- The glued space is a smooth manifold. -/
private theorem isManifold_ringGluing : IsManifold (𝓡∂ 4) ∞ (ringGluing Φ hΦ).Space :=
  Manifold.OpenGluing.isManifold (ringGluing_isSmooth Φ hΦ)

/-- The glued space is a manifold of class `C^1`. -/
private instance isManifold_one_ringGluing : IsManifold (𝓡∂ 4) 1 (ringGluing Φ hΦ).Space :=
  haveI := isManifold_ringGluing Φ hΦ
  IsManifold.of_le (n := ∞) (by simp)

/-- The glued space is Hausdorff. -/
private theorem t2Space_ringGluing : T2Space (ringGluing Φ hΦ).Space := by
  have hl' : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (ringGluing Φ hΦ).inl := fun x => by
    apply Manifold.OpenGluing.isLocalDiffeomorphAt_inl (ringGluing_isSmooth Φ hΦ)
  have hr' : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (ringGluing Φ hΦ).inr := fun x => by
    apply Manifold.OpenGluing.isLocalDiffeomorphAt_inr (ringGluing_isSmooth Φ hΦ)
  have hl := hl'.isOpenMap
  have hr := hr'.isOpenMap
  have hglue : ∀ x : nearPiece, x ∈ nearOverlap → (ringGluing Φ hΦ).inl x =
      (ringGluing Φ hΦ).inr (toFar Φ (Φ.invFun (x : EuclideanSpace ℝ (Fin 4)))) :=
    fun x hx => (ringGluing Φ hΦ).inl_eq_inr_iff.2 ⟨hx, rfl⟩
  have hA : ∀ x x' : nearPiece, (ringGluing Φ hΦ).inl x ≠ (ringGluing Φ hΦ).inl x' →
      ∃ u v, IsOpen u ∧ IsOpen v ∧ (ringGluing Φ hΦ).inl x ∈ u ∧
        (ringGluing Φ hΦ).inl x' ∈ v ∧ Disjoint u v := fun x x' hne => by
    obtain ⟨u, v, hu, hv, h1, h2, hd⟩ := t2_separation (fun h : x = x' => hne (by rw [h]))
    exact ⟨_, _, hl u hu, hl v hv, mem_image_of_mem _ h1, mem_image_of_mem _ h2,
      (disjoint_image_iff (ringGluing Φ hΦ).inl_injective).2 hd⟩
  have hB : ∀ y y' : farPiece Φ, (ringGluing Φ hΦ).inr y ≠ (ringGluing Φ hΦ).inr y' →
      ∃ u v, IsOpen u ∧ IsOpen v ∧ (ringGluing Φ hΦ).inr y ∈ u ∧
        (ringGluing Φ hΦ).inr y' ∈ v ∧ Disjoint u v := fun y y' hne => by
    obtain ⟨u, v, hu, hv, h1, h2, hd⟩ := t2_separation (fun h : y = y' => hne (by rw [h]))
    exact ⟨_, _, hr u hu, hr v hv, mem_image_of_mem _ h1, mem_image_of_mem _ h2,
      (disjoint_image_iff (ringGluing Φ hΦ).inr_injective).2 hd⟩
  have hmix : ∀ (x : nearPiece) (y : farPiece Φ),
      (ringGluing Φ hΦ).inl x ≠ (ringGluing Φ hΦ).inr y →
      ∃ u v, IsOpen u ∧ IsOpen v ∧ (ringGluing Φ hΦ).inl x ∈ u ∧
        (ringGluing Φ hΦ).inr y ∈ v ∧ Disjoint u v := fun x y hne => by
    by_cases hx : x ∈ nearOverlap
    · rw [hglue x hx] at hne ⊢
      exact hB _ _ hne
    have hx' : ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ ≤ 11 / 20 := not_lt.1 hx
    have hc : ∃ c : ℝ, ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ < c ∧
        ∀ᶠ p in 𝓝 (y : EuclideanSpace ℝ (Fin 4)), p ∈ solidRing → c < ‖zPart (Φ p)‖ := by
      by_cases hy : (y : EuclideanSpace ℝ (Fin 4)) ∈ solidRing
      · have hy' : 11 / 20 < ‖zPart (Φ (y : EuclideanSpace ℝ (Fin 4)))‖ :=
          not_le.1 fun h => y.2.2 ⟨hy, h⟩
        obtain ⟨c, h1, h2⟩ := exists_between (hx'.trans_lt hy')
        have hcont : ContinuousAt (fun p => ‖zPart (Φ p)‖) (y : EuclideanSpace ℝ (Fin 4)) :=
          contDiff_zPart.continuous.norm.continuousAt.comp (Φ.smooth _ hy).continuousAt
        exact ⟨c, h1, (hcont.eventually (Ioi_mem_nhds h2)).mono fun p hp _ => hp⟩
      · refine ⟨_, lt_add_one _, ?_⟩
        filter_upwards [isClosed_ring.isOpen_compl.mem_nhds hy] with p hp hp'
          using absurd hp' hp
    obtain ⟨c, hxc, hev⟩ := hc
    obtain ⟨v, hv, hvo, hyv⟩ := _root_.eventually_nhds_iff.1 hev
    refine ⟨(ringGluing Φ hΦ).inl '' {x' | ‖zPart (x' : EuclideanSpace ℝ (Fin 4))‖ < c},
      (ringGluing Φ hΦ).inr '' (Subtype.val ⁻¹' v),
      hl _ (isOpen_lt (contDiff_zPart.continuous.comp continuous_subtype_val).norm
        continuous_const),
      hr _ (hvo.preimage continuous_subtype_val), mem_image_of_mem _ hxc,
      mem_image_of_mem _ hyv, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨x', hxc', rfl⟩ ⟨y', hyv', e⟩
    have hU : x' ∈ nearOverlap := ((ringGluing Φ hΦ).inl_eq_inr_iff.1 e.symm).1
    have hring := mem_ring_of_mem_nearOverlap hU
    have e1 : (y' : EuclideanSpace ℝ (Fin 4)) = Φ.invFun (x' : EuclideanSpace ℝ (Fin 4)) :=
      (congrArg Subtype.val ((ringGluing Φ hΦ).inr_injective (e.trans (hglue x' hU)))).trans
        (val_toFar Φ (invFun_mem_farPiece Φ hU))
    have h1 := hv (y' : EuclideanSpace ℝ (Fin 4)) hyv' (by rw [e1]; exact Φ.mapsTo_inv hring)
    rw [e1, Φ.right_inv _ hring] at h1
    exact lt_asymm h1 hxc'
  refine ⟨fun z z' hne => ?_⟩
  obtain ⟨x | y, rfl⟩ := (ringGluing Φ hΦ).surjective_proj z <;>
    obtain ⟨x' | y', rfl⟩ := (ringGluing Φ hΦ).surjective_proj z'
  · exact hA x x' hne
  · exact hmix x y' hne
  · obtain ⟨u, v, hu, hv, h1, h2, hd⟩ := hmix x' y hne.symm
    exact ⟨v, u, hv, hu, h2, h1, hd.symm⟩
  · exact hB y y' hne

open Classical in
/-- The map of the ball. -/
def traceBall (p : EuclideanSpace ℝ (Fin 4)) : (ringGluing Φ hΦ).Space :=
  if p ∈ cutSet Φ then (ringGluing Φ hΦ).inl (toNear (Φ p))
  else (ringGluing Φ hΦ).inr (toFar Φ p)

/-- The map of the handle. -/
def traceHandle (q : ℂ × ℂ) : (ringGluing Φ hΦ).Space :=
  (ringGluing Φ hΦ).inl (toNear (handlePoint q))

include hΦ in
/-- The points carried to `r ≤ 11/20` have `3/5 < r`. -/
theorem three_fifths_lt_of_mem_cutSet {p : EuclideanSpace ℝ (Fin 4)} (h : p ∈ cutSet Φ) :
    3 / 5 < ‖zPart p‖ := by
  simpa only [Φ.left_inv _ h.1] using (hΦ _ (Φ.mapsTo h.1) h.2).2

/-- A point of the ring carried to `r < 3/5` is carried into the near part. -/
theorem apply_mem_nearPiece {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ solidRing)
    (h : ‖zPart (Φ p)‖ < 3 / 5) : Φ p ∈ nearPiece :=
  ⟨ring_subset_closedBall (Φ.mapsTo hp), h⟩

/-- The handle lies in the near part. -/
theorem handlePoint_mem_nearPiece {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) : handlePoint q ∈ nearPiece := by
  obtain ⟨ha, hb⟩ := hq
  rw [mem_closedBall_zero_iff] at ha hb
  refine ⟨mem_closedBall_zero_iff.2 (norm_handlePoint_le ha hb), ?_⟩
  show ‖zPart (handlePoint q)‖ < 3 / 5
  linarith [norm_zPart_handlePoint_le ha hb]

/-- Where the ring is carried to `r < 3/5`, the map of the ball is the self-map. -/
theorem traceBall_eq_inl {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ solidRing)
    (h : ‖zPart (Φ p)‖ < 3 / 5) :
    traceBall Φ hΦ p = (ringGluing Φ hΦ).inl (toNear (Φ p)) := by
  by_cases hc : p ∈ cutSet Φ
  · rw [traceBall, if_pos hc]
  have hf : p ∈ farPiece Φ := ⟨ring_subset_closedBall hp, hc⟩
  have hV : (⟨p, hf⟩ : farPiece Φ) ∈ farOverlap Φ :=
    ⟨not_le.1 fun h' => by linarith [(hΦ p hp h').1], h⟩
  rw [traceBall, if_neg hc, toFar, dif_pos hf, (ringGluing Φ hΦ).inr_of_mem hV]
  rfl

/-- Off the removed set the map of the ball is the inclusion. -/
theorem traceBall_eq_inr {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∉ cutSet Φ) :
    traceBall Φ hΦ p = (ringGluing Φ hΦ).inr (toFar Φ p) := by rw [traceBall, if_neg hp]

include hΦ in
/-- Near a removed point the closed ball is the ring and is carried to `r < 3/5`. -/
theorem eventually_mem_ring_of_mem_cutSet {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ cutSet Φ) :
    ∀ᶠ x in 𝓝[closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1] p,
      x ∈ solidRing ∧ ‖zPart (Φ x)‖ < 3 / 5 := by
  have h1 : ∀ᶠ x in 𝓝 p, 1 / 2 < ‖zPart x‖ := contDiff_zPart.continuous.norm.continuousAt.eventually
    (Ioi_mem_nhds (by linarith [three_fifths_lt_of_mem_cutSet Φ hΦ hp]))
  have h2 : ∀ᶠ x in 𝓝 p, ‖zPart (Φ x)‖ < 3 / 5 :=
    ((contDiff_zPart.continuous.norm.continuousAt.comp
      (Φ.smooth p hp.1).continuousAt)).eventually
      (Iio_mem_nhds (show ‖zPart (Φ p)‖ < 3 / 5 by linarith [hp.2]))
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
    with x hx1 hx2 hx3
  exact ⟨(mem_ring_iff_of_half_le hx1.le).2 (mem_closedBall_zero_iff.1 hx3), hx2⟩

/-- The map of the ball is a local diffeomorphism at every point of the closed ball. -/
theorem isLocalDiffeomorphWithinAt_traceBall {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (traceBall Φ hΦ) (closedBall 0 1) p := by
  have hud : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) p hp
  by_cases hc : p ∈ cutSet Φ
  · have hev := eventually_mem_ring_of_mem_cutSet Φ hΦ hc
    have hlt : ‖zPart (Φ p)‖ < 3 / 5 := by linarith [hc.2]
    exact isLocalDiffeomorphWithinAt_of_factor exists_domainChart_near finrank_euclideanSpace_fin
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (ringGluing_isSmooth Φ hΦ))
      (G := fun x => toNear (Φ x)) (F := Φ) hud
      (hev.mono fun x hx => traceBall_eq_inl Φ hΦ hx.1 hx.2) (traceBall_eq_inl Φ hΦ hc.1 hlt)
      (hev.mono fun x hx => val_toNear (apply_mem_nearPiece Φ hx.1 hx.2))
      (val_toNear (apply_mem_nearPiece Φ hc.1 hlt)) (Φ.smooth p hc.1)
      (Φ.bijective_fderiv hc.1).1
  · have hev : ∀ᶠ x in 𝓝[closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1] p, x ∈ farPiece Φ := by
      filter_upwards [nhdsWithin_le_nhds ((isClosed_cutSet Φ).isOpen_compl.mem_nhds hc),
        self_mem_nhdsWithin] with x hx hx' using ⟨hx', hx⟩
    refine isLocalDiffeomorphWithinAt_of_factor (exists_domainChart_far Φ)
      finrank_euclideanSpace_fin
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inr (ringGluing_isSmooth Φ hΦ))
      (G := toFar Φ) (F := id) hud
      (hev.mono fun x hx => traceBall_eq_inr Φ hΦ hx.2) (traceBall_eq_inr Φ hΦ hc)
      (hev.mono fun x hx => val_toFar Φ hx) (val_toFar Φ ⟨hp, hc⟩) contDiffAt_id ?_
    rw [fderiv_id]
    exact fun v w e => e

/-- The map of the ball is continuous on the closed ball. -/
theorem continuousOn_traceBall : ContinuousOn (traceBall Φ hΦ) (closedBall 0 1) := fun _ hp =>
  (isLocalDiffeomorphWithinAt_traceBall Φ hΦ hp).1.continuousWithinAt

/-- The map of the handle is continuous on the bidisc. -/
theorem continuousOn_traceHandle :
    ContinuousOn (traceHandle Φ hΦ) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  refine (ringGluing Φ hΦ).continuous_inl.comp_continuousOn ?_
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  exact continuousOn_handlePoint.congr fun q hq => val_toNear (handlePoint_mem_nearPiece hq)

/-- The map of the handle is a local diffeomorphism off the torus. -/
theorem isLocalDiffeomorphWithinAt_traceHandle {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    IsLocalDiffeomorphWithinAt (𝓡∂ 4) (traceHandle Φ hΦ)
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) q := by
  obtain ⟨hd, hb⟩ := contDiffAt_and_bijective_handlePoint (mem_closedBall_zero_iff.1 hq.1)
    (mem_closedBall_zero_iff.1 hq.2) h
  refine isLocalDiffeomorphWithinAt_of_factor exists_domainChart_near
    (by rw [finrank_prod, Complex.finrank_real_complex])
    (Manifold.OpenGluing.isLocalDiffeomorphAt_inl (ringGluing_isSmooth Φ hΦ))
    (G := fun x => toNear (handlePoint x)) (F := handlePoint)
    ((uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _)) ?_) q hq)
    (Eventually.of_forall fun _ => rfl) rfl ?_ (val_toNear (handlePoint_mem_nearPiece hq)) hd hb.1
  · rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.2 one_pos).prod (nonempty_ball.2 one_pos)
  · filter_upwards [self_mem_nhdsWithin] with x hx
      using val_toNear (handlePoint_mem_nearPiece hx)

/-- The map of the ball is injective on the closed ball. -/
theorem injOn_traceBall : InjOn (traceBall Φ hΦ) (closedBall 0 1) := by
  have hmix : ∀ {p p'}, p ∈ cutSet Φ → p' ∉ cutSet Φ →
      traceBall Φ hΦ p ≠ traceBall Φ hΦ p' := fun {p p'} hc hc' e => by
    rw [traceBall_eq_inl Φ hΦ hc.1 (by linarith [hc.2]), traceBall_eq_inr Φ hΦ hc'] at e
    have hU := ((ringGluing Φ hΦ).inl_eq_inr_iff.1 e).1
    have : 11 / 20 < ‖zPart (toNear (Φ p) : EuclideanSpace ℝ (Fin 4))‖ := hU
    rw [val_toNear (apply_mem_nearPiece Φ hc.1 (by linarith [hc.2]))] at this
    linarith [hc.2]
  intro p hp p' hp' e
  by_cases hc : p ∈ cutSet Φ <;> by_cases hc' : p' ∈ cutSet Φ
  · rw [traceBall, if_pos hc, traceBall, if_pos hc'] at e
    have e' := congrArg Subtype.val ((ringGluing Φ hΦ).inl_injective e)
    rw [val_toNear (apply_mem_nearPiece Φ hc.1 (by linarith [hc.2])),
      val_toNear (apply_mem_nearPiece Φ hc'.1 (by linarith [hc'.2]))] at e'
    rw [← Φ.left_inv p hc.1, e', Φ.left_inv p' hc'.1]
  · exact absurd e (hmix hc hc')
  · exact absurd e.symm (hmix hc' hc)
  · rw [traceBall, if_neg hc, traceBall, if_neg hc'] at e
    have e' := congrArg Subtype.val ((ringGluing Φ hΦ).inr_injective e)
    rwa [val_toFar Φ ⟨hp, hc⟩, val_toFar Φ ⟨hp', hc'⟩] at e'

/-- On the attaching region the maps of ball and handle agree. -/
theorem traceBall_invFun_lowPoint {q : ℂ × ℂ} (ha : ‖q.1‖ = 1) (hb : ‖q.2‖ ≤ 1) :
    traceBall Φ hΦ (Φ.invFun (lowPoint q)) = traceHandle Φ hΦ q := by
  have hm := lowPoint_mem_ring ha
  have h : ‖zPart (lowPoint q)‖ < 3 / 5 := by
    rw [norm_zPart_lowPoint ha]
    linarith [(lowRad_le_half_iff (sq_nonneg ‖q.2‖)).2 (pow_le_one₀ (norm_nonneg _) hb)]
  rw [traceBall_eq_inl Φ hΦ (Φ.mapsTo_inv hm) (by rwa [Φ.right_inv _ hm]), Φ.right_inv _ hm,
    traceHandle, handlePoint_eq_lowPoint ha hb]

/-- A value of the map of the ball is one of the map of the handle only on the attaching
region. -/
theorem eq_of_traceBall_eq_traceHandle {p : EuclideanSpace ℝ (Fin 4)} {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (e : traceBall Φ hΦ p = traceHandle Φ hΦ q) :
    ‖q.1‖ = 1 ∧ p = Φ.invFun (lowPoint q) := by
  have ha := mem_closedBall_zero_iff.1 hq.1
  have hb := mem_closedBall_zero_iff.1 hq.2
  by_cases hc : p ∈ cutSet Φ
  · rw [traceBall, if_pos hc, traceHandle] at e
    have e' := congrArg Subtype.val ((ringGluing Φ hΦ).inl_injective e)
    rw [val_toNear (apply_mem_nearPiece Φ hc.1 (by linarith [hc.2])),
      val_toNear (handlePoint_mem_nearPiece hq)] at e'
    have h1 := (handlePoint_mem_ring_iff ha hb).1 (e' ▸ Φ.mapsTo hc.1)
    rw [handlePoint_eq_lowPoint h1 hb] at e'
    exact ⟨h1, by rw [← e', Φ.left_inv p hc.1]⟩
  · rw [traceBall, if_neg hc, traceHandle] at e
    have hU : 11 / 20 < ‖zPart (toNear (handlePoint q) : EuclideanSpace ℝ (Fin 4))‖ :=
      ((ringGluing Φ hΦ).inl_eq_inr_iff.1 e.symm).1
    rw [val_toNear (handlePoint_mem_nearPiece hq)] at hU
    linarith [norm_zPart_handlePoint_le ha hb]

/-- The glued space is covered by the ball and the handle. -/
theorem surjective_trace (z : (ringGluing Φ hΦ).Space) :
    (∃ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, traceBall Φ hΦ p = z) ∨
      ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, traceHandle Φ hΦ q = z := by
  obtain ⟨x | y, rfl⟩ := (ringGluing Φ hΦ).surjective_proj z
  · obtain ⟨x, hx⟩ := x
    have hx1 := mem_closedBall_zero_iff.1 hx.1
    by_cases hr : x ∈ solidRing
    · refine Or.inl ⟨Φ.invFun x, ring_subset_closedBall (Φ.mapsTo_inv hr), ?_⟩
      rw [traceBall_eq_inl Φ hΦ (Φ.mapsTo_inv hr) (by rw [Φ.right_inv _ hr]; exact hx.2),
        Φ.right_inv _ hr, toNear, dif_pos hx]
      rfl
    · have hr2 : ‖zPart x‖ ≤ 1 / 2 :=
        le_of_not_ge fun h => hr ((mem_ring_iff_of_half_le h).2 hx1)
      have hm : x ∈ handlePoint '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
        rw [image_handlePoint]
        exact ⟨hx1, hr2, fun h => hr (interior_subset h)⟩
      obtain ⟨q, hq, hqx⟩ := hm
      refine Or.inr ⟨q, hq, ?_⟩
      rw [traceHandle, hqx, toNear, dif_pos hx]
      rfl
  · refine Or.inl ⟨y, y.2.1, ?_⟩
    rw [traceBall_eq_inr Φ hΦ y.2.2, toFar, dif_pos y.2]
    rfl

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The glued manifold is glued from the ball and one handle along a tube of a knot that the
self-map carries to the lower half of the boundary of the ring, for any linking number of the
parallels. -/
theorem exists_traceGluing_ringGluing (T : Knot.Tube K)
    (hT : ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      (T 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ.invFun (lowPoint ((Circle.exp t : ℂ), p))) :
    ∃ G : TraceGluing T (ringGluing Φ hΦ).Space,
      G.ball = traceBall Φ hΦ ∧ G.handle = traceHandle Φ hΦ := by
  have hat : ∀ (a : Circle) (b : closedBall (0 : ℂ) 1),
      (attachingMap T 0 (a, b) : EuclideanSpace ℝ (Fin 4)) =
        Φ.invFun (lowPoint ((a : ℂ), (b : ℂ))) := fun a b => by
    rw [attachingMap, hT _ _ (mem_closedBall_zero_iff.1 b.2), Circle.exp_arg]
  set t := attachingMap T
  let pre := Sum.elim (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 => traceBall Φ hΦ p)
    fun q : Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
      traceHandle Φ hΦ ((q.2.1 : ℂ), (q.2.2 : ℂ))
  let f : Trace t → (ringGluing Φ hΦ).Space := Quot.lift pre fun x y hxy => by
    obtain ⟨i, a, b, rfl, rfl⟩ := hxy
    obtain rfl := Subsingleton.elim i 0
    show traceBall Φ hΦ (t 0 (a, b) : EuclideanSpace ℝ (Fin 4)) = traceHandle Φ hΦ (↑a, ↑b)
    rw [hat]
    exact traceBall_invFun_lowPoint Φ hΦ a.norm_coe (mem_closedBall_zero_iff.1 b.2)
  have hfc : Continuous f := (Trace.isQuotientMap_mk t).continuous_iff.2 (Continuous.sumElim
    ((continuousOn_traceBall Φ hΦ).comp_continuous continuous_subtype_val fun p => p.2)
    ((continuousOn_traceHandle Φ hΦ).comp_continuous
      ((continuous_subtype_val.comp continuous_snd.fst).prodMk
        (continuous_subtype_val.comp continuous_snd.snd)) fun q => ⟨q.2.1.2, q.2.2.2⟩))
  have hmix : ∀ p r, f (Trace.ball t p) = f (Trace.handle t 0 r) →
      Trace.ball t p = Trace.handle t 0 r := fun p r e => by
    obtain ⟨h1, h2⟩ := eq_of_traceBall_eq_traceHandle Φ hΦ ⟨r.1.2, r.2.2⟩ e
    refine (Trace.ball_eq_handle_iff_exists t).2 ⟨h1, ?_⟩
    exact h2.trans (hat ⟨r.1, mem_sphere_zero_iff_norm.2 h1⟩ r.2).symm
  have hfi : Injective f := by
    intro x y e
    rcases Trace.exists_ball_or_handle t x with ⟨p, rfl⟩ | ⟨i, r, rfl⟩ <;>
      rcases Trace.exists_ball_or_handle t y with ⟨p', rfl⟩ | ⟨j, r', rfl⟩
    · exact congrArg _ (Subtype.ext (injOn_traceBall Φ hΦ p.2 p'.2 e))
    · obtain rfl := Subsingleton.elim j 0
      exact hmix p r' e
    · obtain rfl := Subsingleton.elim i 0
      exact (hmix p' r e.symm).symm
    · obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      change traceHandle Φ hΦ (↑r.1, ↑r.2) = traceHandle Φ hΦ (↑r'.1, ↑r'.2) at e
      have e' := congrArg Subtype.val ((ringGluing Φ hΦ).inl_injective e)
      rw [val_toNear (handlePoint_mem_nearPiece ⟨r.1.2, r.2.2⟩),
        val_toNear (handlePoint_mem_nearPiece ⟨r'.1.2, r'.2.2⟩)] at e'
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1
        (injOn_handlePoint ⟨r.1.2, r.2.2⟩ ⟨r'.1.2, r'.2.2⟩ e')
      exact congrArg _ (Prod.ext (Subtype.ext e1) (Subtype.ext e2))
  have hfs : Surjective f := fun z => by
    rcases surjective_trace Φ hΦ z with ⟨p, hp, e⟩ | ⟨q, hq, e⟩
    · exact ⟨Trace.ball t ⟨p, hp⟩, e⟩
    · exact ⟨Trace.handle t 0 (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), e⟩
  have : CompactSpace (Trace t) := ⟨by
    rw [← (Trace.surjective_mk t).range_eq]
    exact isCompact_range (Trace.continuous_mk _)⟩
  have := t2Space_ringGluing Φ hΦ
  exact ⟨⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc,
    traceBall Φ hΦ, traceHandle Φ hΦ, fun p => rfl, fun q => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_traceBall Φ hΦ hp.1,
    fun q hq => isLocalDiffeomorphWithinAt_traceHandle Φ hΦ hq.1 fun h => hq.2
      ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩⟩, rfl, rfl⟩

end Kirby.DualHandles

end
