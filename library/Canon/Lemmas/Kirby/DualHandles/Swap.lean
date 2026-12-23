/-
Exchanging the ball and the handle: the glued manifolds of a ring map and of its inverse.
-/
import Canon.Lemmas.Kirby.DualHandles.CollarTrace
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The dual handles exchanged

The inverse of a spreading self-map `Φ` of the ring is a collar of the handle in the ball.  The
manifolds glued along the collars of `Φ` and of `Φ⁻¹` are diffeomorphic with their orientations:
the near part of one goes identically into the far part of the other.  So knots with tubes carried
by `Φ` and by `Φ⁻¹` to the lower half of the boundary of the ring, both with unlinked parallels,
have orientation-preservingly diffeomorphic 0-traces.

## Main definitions

* `Kirby.DualHandles.RingMap.IsSpread.collar`: the collar of a spreading self-map.
* `Kirby.DualHandles.RingMap.IsSpread.swapDiffeomorph`: the exchange.

## Main results

* `Kirby.DualHandles.RingMap.IsSpread.preserves_swap`: the exchange preserves the orientations.
* `Kirby.DualHandles.RingMap.IsSpread.exists_diffeomorphic_zeroTraces`.
-/

open Set Metric Filter Function Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.DualHandles.RingMap.IsSpread

variable {Φ : RingMap} (hΦ : Φ.IsSpread)

/-- The inverse of a spreading self-map of the ring as a collar of the handle. -/
def collar : RingCollar where
  toFun := Φ.invFun
  invFun := Φ
  mapsTo _ hx := ring_subset_closedBall (Φ.mapsTo_inv hx.1)
  left_inv x hx := Φ.right_inv x hx.1
  smooth x hx := Φ.smooth_inv x hx.1
  smooth_inv _ hx := Φ.smooth _ (Φ.mapsTo_inv hx.1)
  det_pos x hx := Φ.symm.det_pos x hx.1
  eventually_mem x hx := by
    have hm := Φ.mapsTo_inv hx.1
    have hr : 1 / 2 < ‖zPart (Φ.invFun x)‖ := by
      by_contra h
      have h' := (hΦ _ hm (by linarith)).1
      rw [Φ.right_inv _ hx.1] at h'
      linarith [(show ‖zPart x‖ < 3 / 5 from hx.2)]
    have h1 : ∀ᶠ y in 𝓝 (Φ.invFun x), 1 / 2 < ‖zPart y‖ :=
      contDiff_zPart.continuous.norm.continuousAt.eventually (Ioi_mem_nhds hr)
    have h2 : ∀ᶠ y in 𝓝 (Φ.invFun x), ‖zPart (Φ y)‖ < 3 / 5 :=
      (contDiff_zPart.continuous.norm.continuousAt.comp (Φ.smooth _ hm).continuousAt).eventually
        (Iio_mem_nhds (by rw [Function.comp_apply, Φ.right_inv _ hx.1]; exact hx.2))
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with y hy1 hy2 hy3
    have hy := (mem_ring_iff_of_half_le hy1.le).2 (mem_closedBall_zero_iff.1 hy3)
    exact ⟨Φ y, ⟨Φ.mapsTo hy, hy2⟩, Φ.left_inv y hy⟩

/-- On the near part: the inclusion into the far part of the other manifold. -/
def swapNear (x : nearPiece) : hΦ.symm.collar.gluing.Space :=
  hΦ.symm.collar.gluing.inr (hΦ.symm.collar.toFar x)

open Classical in
/-- On the far part: the self-map where `11/20 < r`, the inclusion elsewhere. -/
def swapFar (y : hΦ.collar.far) : hΦ.symm.collar.gluing.Space :=
  if 11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ then
    hΦ.symm.collar.gluing.inr (hΦ.symm.collar.toFar (Φ y))
  else hΦ.symm.collar.gluing.inl (toNear y)

/-- The map exchanging the two pieces. -/
def swap : hΦ.collar.gluing.Space → hΦ.symm.collar.gluing.Space :=
  hΦ.collar.gluing.desc hΦ.swapNear hΦ.swapFar

/-- The near part avoids the removed set of the inverse map. -/
theorem mem_far_symm (x : nearPiece) :
    (x : EuclideanSpace ℝ (Fin 4)) ∈ hΦ.symm.collar.far := by
  refine ⟨x.2.1, ?_⟩
  rintro ⟨z, ⟨hz, hz'⟩, e⟩
  have h : 3 / 5 < ‖zPart (Φ z)‖ := (hΦ z hz hz').1
  rw [show Φ z = x from e] at h
  linarith [(show ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ < 3 / 5 from x.2.2)]

/-- Where `11/20 < r` the self-map carries the far part into that of the inverse map. -/
theorem apply_mem_far_symm {y : hΦ.collar.far}
    (h : 11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖) :
    (y : EuclideanSpace ℝ (Fin 4)) ∈ solidRing ∧ Φ y ∈ hΦ.symm.collar.far ∧
      11 / 20 < ‖zPart (Φ y)‖ := by
  have hr : (y : EuclideanSpace ℝ (Fin 4)) ∈ solidRing :=
    (mem_ring_iff_of_half_le (by linarith)).2 (mem_closedBall_zero_iff.1 y.2.1)
  refine ⟨hr, ⟨ring_subset_closedBall (Φ.mapsTo hr), ?_⟩,
    not_le.1 fun h' => y.2.2 ⟨Φ y, ⟨Φ.mapsTo hr, h'⟩, Φ.left_inv _ hr⟩⟩
  rintro ⟨z, ⟨hz, hz'⟩, e⟩
  have e' : z = y := by rw [← Φ.left_inv z hz, ← Φ.left_inv _ hr]; exact congrArg Φ.invFun e
  exact absurd (e' ▸ hz') (not_le.2 h)

/-- Where `r < 3/5` the map of the far part is the inclusion. -/
theorem swapFar_eq_inl {y : hΦ.collar.far}
    (h : ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ < 3 / 5) :
    hΦ.swapFar y = hΦ.symm.collar.gluing.inl (toNear y) := by
  have hy : (y : EuclideanSpace ℝ (Fin 4)) ∈ nearPiece := ⟨y.2.1, h⟩
  rw [swapFar]
  split_ifs with h'
  · have hU : toNear (y : EuclideanSpace ℝ (Fin 4)) ∈ hΦ.symm.collar.gluing.U := by
      show 11 / 20 < ‖zPart (toNear (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4))‖
      rwa [val_toNear hy]
    rw [← hΦ.symm.collar.gluing.inr_σ hU]
    refine congrArg _ ?_
    show hΦ.symm.collar.toFar (Φ y) =
      hΦ.symm.collar.toFar (Φ (toNear (y : EuclideanSpace ℝ (Fin 4))))
    rw [val_toNear hy]
  · rfl

/-- The two maps agree on the overlap. -/
theorem swapNear_eq_swapFar {x : nearPiece} (hx : x ∈ hΦ.collar.gluing.U) :
    hΦ.swapNear x = hΦ.swapFar (hΦ.collar.gluing.σ x) := by
  have hr := mem_ring_of_mem_nearOverlap hx
  have hm := Φ.mapsTo_inv hr
  have hv : (hΦ.collar.gluing.σ x : EuclideanSpace ℝ (Fin 4)) = Φ.invFun x :=
    hΦ.collar.val_toFar_apply hx
  have h : 11 / 20 < ‖zPart (Φ.invFun x)‖ := by
    by_contra h
    have h' := (hΦ _ hm (not_lt.1 h)).1
    rw [Φ.right_inv _ hr] at h'
    linarith [(show ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ < 3 / 5 from x.2.2)]
  rw [swapFar, hv, if_pos h, Φ.right_inv _ hr, swapNear]

/-- The map with restrictions is the exchange on the far part. -/
theorem swap_inr (y : hΦ.collar.far) : hΦ.swap (hΦ.collar.gluing.inr y) = hΦ.swapFar y :=
  hΦ.collar.gluing.desc_inr (fun _ hx => hΦ.swapNear_eq_swapFar hx) y

/-- The exchanges of a map and of its inverse are inverse to each other. -/
theorem swap_leftInverse : LeftInverse hΦ.symm.swap hΦ.swap := by
  intro z
  obtain ⟨x | y, rfl⟩ := hΦ.collar.gluing.surjective_proj z
  · show hΦ.symm.swap (hΦ.swapNear x) = _
    rw [swapNear, swap_inr, swapFar, hΦ.symm.collar.val_toFar (hΦ.mem_far_symm x)]
    split_ifs with h
    · exact hΦ.collar.gluing.inr_σ (x := x) h
    · refine congrArg hΦ.collar.gluing.inl ?_
      rw [toNear, dif_pos x.2]
  · show hΦ.symm.swap (hΦ.swap (hΦ.collar.gluing.inr y)) = _
    rw [swap_inr, swapFar]
    split_ifs with h
    · obtain ⟨hr, hf, h'⟩ := hΦ.apply_mem_far_symm h
      rw [swap_inr, swapFar, hΦ.symm.collar.val_toFar hf, if_pos h']
      refine congrArg hΦ.collar.gluing.inr ?_
      show hΦ.collar.toFar (Φ.invFun (Φ y)) = y
      rw [Φ.left_inv _ hr, RingCollar.toFar, dif_pos y.2]
    · show hΦ.symm.swapNear (toNear y) = _
      rw [swapNear, val_toNear ⟨y.2.1, show ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ < 3 / 5 by
        linarith⟩]
      refine congrArg hΦ.collar.gluing.inr ?_
      show hΦ.collar.toFar (y : EuclideanSpace ℝ (Fin 4)) = y
      rw [RingCollar.toFar, dif_pos y.2]

/-- The map of the near part is smooth. -/
theorem contMDiff_swapNear : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ hΦ.swapNear := fun x =>
  ((Manifold.OpenGluing.contMDiff_inr hΦ.symm.collar.isSmooth_gluing) _).comp x
    (Manifold.DomainChart.contMDiffAt_of_comp_val hΦ.symm.collar.exists_domainChart_far _ _ x
      ((Manifold.DomainChart.contMDiff_val exists_domainChart_near x).congr_of_eventuallyEq
        (Eventually.of_forall fun z => hΦ.symm.collar.val_toFar (hΦ.mem_far_symm z))))

/-- Where `11/20 < r` the map of the far part is, in the other far part, near a point the
self-map. -/
theorem swapFar_near_upper {y : hΦ.collar.far}
    (h : 11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖) :
    (hΦ.swapFar =ᶠ[𝓝 y]
        hΦ.symm.collar.gluing.inr ∘ fun z : hΦ.collar.far => hΦ.symm.collar.toFar (Φ z)) ∧
      (Subtype.val ∘ (fun z : hΦ.collar.far => hΦ.symm.collar.toFar (Φ z)) =ᶠ[𝓝 y]
        Φ ∘ Subtype.val) ∧
      ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞
        (fun z : hΦ.collar.far => hΦ.symm.collar.toFar (Φ z)) y := by
  have hev : ∀ᶠ (z : hΦ.collar.far) in 𝓝 y,
      11 / 20 < ‖zPart (z : EuclideanSpace ℝ (Fin 4))‖ :=
    (contDiff_zPart.continuous.comp continuous_subtype_val).norm.continuousAt.eventually
      (Ioi_mem_nhds h)
  have heq : Subtype.val ∘ (fun z : hΦ.collar.far => hΦ.symm.collar.toFar (Φ z)) =ᶠ[𝓝 y]
      Φ ∘ Subtype.val :=
    hev.mono fun z hz => hΦ.symm.collar.val_toFar (hΦ.apply_mem_far_symm hz).2.1
  refine ⟨hev.mono fun z hz => if_pos hz, heq, ?_⟩
  exact Manifold.DomainChart.contMDiffAt_of_comp_val hΦ.symm.collar.exists_domainChart_far _ _ y
    (((Φ.smooth _ (hΦ.apply_mem_far_symm h).1).contMDiffAt.comp y
      (Manifold.DomainChart.contMDiff_val
        hΦ.collar.exists_domainChart_far y)).congr_of_eventuallyEq heq)

/-- Where `r < 3/5` the map of the far part is, in the other near part, near a point the
inclusion. -/
theorem swapFar_near_lower {y : hΦ.collar.far}
    (h : ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖ < 3 / 5) :
    (hΦ.swapFar =ᶠ[𝓝 y] hΦ.symm.collar.gluing.inl ∘
        fun z : hΦ.collar.far => toNear (z : EuclideanSpace ℝ (Fin 4))) ∧
      (Subtype.val ∘ (fun z : hΦ.collar.far => toNear (z : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 y]
        id ∘ Subtype.val) ∧
      ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞
        (fun z : hΦ.collar.far => toNear (z : EuclideanSpace ℝ (Fin 4))) y := by
  have hev : ∀ᶠ (z : hΦ.collar.far) in 𝓝 y,
      ‖zPart (z : EuclideanSpace ℝ (Fin 4))‖ < 3 / 5 :=
    (contDiff_zPart.continuous.comp continuous_subtype_val).norm.continuousAt.eventually
      (Iio_mem_nhds h)
  have heq : Subtype.val ∘ (fun z : hΦ.collar.far => toNear (z : EuclideanSpace ℝ (Fin 4)))
      =ᶠ[𝓝 y] id ∘ Subtype.val :=
    hev.mono fun z hz => val_toNear ⟨z.2.1, hz⟩
  refine ⟨hev.mono fun z hz => hΦ.swapFar_eq_inl hz, heq, ?_⟩
  exact Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart_near _ _ y
    ((Manifold.DomainChart.contMDiff_val
      hΦ.collar.exists_domainChart_far y).congr_of_eventuallyEq heq)

/-- The map of the far part is smooth. -/
theorem contMDiff_swapFar : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ hΦ.swapFar := by
  have hD := hΦ.symm.collar.isSmooth_gluing
  intro y
  by_cases h : 11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖
  · obtain ⟨he, -, hG⟩ := hΦ.swapFar_near_upper h
    exact (((Manifold.OpenGluing.contMDiff_inr hD) _).comp y hG).congr_of_eventuallyEq he
  · obtain ⟨he, -, hG⟩ := hΦ.swapFar_near_lower (y := y) (by linarith)
    exact (((Manifold.OpenGluing.contMDiff_inl hD) _).comp y hG).congr_of_eventuallyEq he

/-- The exchange is smooth. -/
theorem contMDiff_swap : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ hΦ.swap :=
  Manifold.OpenGluing.contMDiff_desc hΦ.collar.isSmooth_gluing
    (fun _ hx => hΦ.swapNear_eq_swapFar hx) hΦ.contMDiff_swapNear hΦ.contMDiff_swapFar

/-- The exchange as a diffeomorphism. -/
def swapDiffeomorph :
    hΦ.collar.gluing.Space ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ hΦ.symm.collar.gluing.Space where
  toFun := hΦ.swap
  invFun := hΦ.symm.swap
  left_inv := hΦ.swap_leftInverse
  right_inv := hΦ.symm.swap_leftInverse
  contMDiff_toFun := hΦ.contMDiff_swap
  contMDiff_invFun := hΦ.symm.contMDiff_swap

/-- The exchange preserves the orientations that are standard on the pieces. -/
theorem preserves_swap {oA oA' : Manifold.Orientation (𝓡∂ 4) nearPiece}
    {oB : Manifold.Orientation (𝓡∂ 4) hΦ.collar.far}
    {oB' : Manifold.Orientation (𝓡∂ 4) hΦ.symm.collar.far}
    {o : Manifold.Orientation (𝓡∂ 4) hΦ.collar.gluing.Space}
    {o' : Manifold.Orientation (𝓡∂ 4) hΦ.symm.collar.gluing.Space}
    (hA : oA.Preserves (Manifold.Orientation.euclidean 4) Subtype.val)
    (hB : oB.Preserves (Manifold.Orientation.euclidean 4) Subtype.val)
    (hA' : oA'.Preserves (Manifold.Orientation.euclidean 4) Subtype.val)
    (hB' : oB'.Preserves (Manifold.Orientation.euclidean 4) Subtype.val)
    (hl : oA.Preserves o hΦ.collar.gluing.inl) (hr : oB.Preserves o hΦ.collar.gluing.inr)
    (hl' : oA'.Preserves o' hΦ.symm.collar.gluing.inl)
    (hr' : oB'.Preserves o' hΦ.symm.collar.gluing.inr) :
    o.Preserves o' hΦ.swap := by
  have hD := hΦ.collar.isSmooth_gluing
  have hD' := hΦ.symm.collar.isSmooth_gluing
  have hvA := Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) exists_domainChart_near
  have hvB := Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) hΦ.collar.exists_domainChart_far
  have hvB' := Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4)
    hΦ.symm.collar.exists_domainChart_far
  refine Manifold.OpenGluing.preserves_desc
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩ hl hr
    (fun _ hx => hΦ.swapNear_eq_swapFar hx) (hΦ.contMDiff_swapNear.of_le (by simp))
    (hΦ.contMDiff_swapFar.of_le (by simp)) (fun x => ?_) fun y => ?_
  · have hG : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4)
        (fun z : nearPiece => hΦ.symm.collar.toFar z) x :=
      (Manifold.DomainChart.contMDiffAt_of_comp_val hΦ.symm.collar.exists_domainChart_far _ _ x
        ((hvA x).congr_of_eventuallyEq (Eventually.of_forall fun z =>
          hΦ.symm.collar.val_toFar (hΦ.mem_far_symm z)))).mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.comp (hr' _) (preservesAt_of_factor hB' hvB' (hA x)
      ((hvA x).mdifferentiableAt (by simp)) hG (F := id) differentiableAt_id
      (by simp [ContinuousLinearMap.det])
      (Eventually.of_forall fun z => hΦ.symm.collar.val_toFar (hΦ.mem_far_symm z)))
      ((Manifold.OpenGluing.contMDiff_inr hD' _).mdifferentiableAt (by simp)) hG
  by_cases h : 11 / 20 < ‖zPart (y : EuclideanSpace ℝ (Fin 4))‖
  · obtain ⟨he, heq, hG⟩ := hΦ.swapFar_near_upper h
    have hr₀ := (hΦ.apply_mem_far_symm h).1
    exact (Manifold.Orientation.PreservesAt.comp (hr' _) (preservesAt_of_factor hB' hvB' (hB y)
      ((hvB y).mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))
      ((Φ.smooth _ hr₀).differentiableAt (by simp)) (Φ.det_pos _ hr₀) heq)
      ((Manifold.OpenGluing.contMDiff_inr hD' _).mdifferentiableAt (by simp))
      (hG.mdifferentiableAt (by simp))).congr_of_eventuallyEq he.symm
  · obtain ⟨he, heq, hG⟩ := hΦ.swapFar_near_lower (y := y) (by linarith)
    exact (Manifold.Orientation.PreservesAt.comp (hl' _) (preservesAt_of_factor hA' hvA (hB y)
      ((hvB y).mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp)) differentiableAt_id
      (by simp [ContinuousLinearMap.det]) heq)
      ((Manifold.OpenGluing.contMDiff_inl hD' _).mdifferentiableAt (by simp))
      (hG.mdifferentiableAt (by simp))).congr_of_eventuallyEq he.symm

include hΦ in
/-- **Knots carried to the middle circle by a spreading ring map and by its inverse have
diffeomorphic 0-traces**, with orientations, when the tubes carried have unlinked parallels. -/
theorem exists_diffeomorphic_zeroTraces
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) (T' : Knot.Tube K')
    (hT : ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      (T 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ.invFun (lowPoint ((Circle.exp t : ℂ), p)))
    (hT' : ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      (T' 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ (lowPoint ((Circle.exp t : ℂ), p)))
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = 0)
    (hlk' : (T'.corePair 0).sphereLinkingNumber 0 1 = 0) :
    ∃ (W W' : Type) (_ : TopologicalSpace W) (_ : TopologicalSpace W')
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : ChartedSpace (EuclideanHalfSpace 4) W')
      (_ : IsManifold (𝓡∂ 4) ∞ W) (_ : IsManifold (𝓡∂ 4) ∞ W')
      (o : Manifold.Orientation (𝓡∂ 4) W) (o' : Manifold.Orientation (𝓡∂ 4) W'),
      IsSmoothZeroTrace K W o ∧ IsSmoothZeroTrace K' W' o' ∧ o.Diffeomorphic o' := by
  obtain ⟨oA, oB, o, ⟨hA, hB⟩, hl, hr⟩ := hΦ.collar.exists_orientation_gluing
  obtain ⟨oA', oB', o', ⟨hA', hB'⟩, hl', hr'⟩ := hΦ.symm.collar.exists_orientation_gluing
  exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
    hΦ.collar.isManifold_gluing, hΦ.symm.collar.isManifold_gluing, o, o',
    hΦ.collar.isSmoothZeroTrace T (fun t p hp => (hT t p hp).symm) hlk hA hB hl hr,
    hΦ.symm.collar.isSmoothZeroTrace T' (fun t p hp => (hT' t p hp).symm) hlk' hA' hB' hl' hr',
    hΦ.swapDiffeomorph, hΦ.preserves_swap hA hB hA' hB' hl hr hl' hr'⟩

end Kirby.DualHandles.RingMap.IsSpread

end
