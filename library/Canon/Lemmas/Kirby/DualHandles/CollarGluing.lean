/-
The manifold glued from the ball and a handle along a collar of the ring in the ball.
-/
import Canon.Lemmas.Kirby.DualHandles.Gluing

/-!
# A handle glued to the ball along a collar

A collar of the handle is an embedding `J` of the part `r < 3/5` of the ring into the closed
4-ball, with relatively open image.  The manifold `J.gluing.Space` is glued from the part
`r < 3/5` of the closed ball, which is this part of the ring and the handle next to it, and the
closed ball without the image of `r ≤ 11/20`, by `J` on `11/20 < r < 3/5`.

## Main definitions

* `Kirby.DualHandles.RingCollar`: collars of the handle.
* `Kirby.DualHandles.RingCollar.gluing`: the gluing data.

## Main results

* `Kirby.DualHandles.RingCollar.t2Space_gluing`,
  `Kirby.DualHandles.RingCollar.exists_orientation_gluing`.
-/

open Set Metric Filter Function Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.DualHandles

/-- The part `r < 3/5` of the ring. -/
def nearRing : Set (EuclideanSpace ℝ (Fin 4)) := solidRing ∩ {x | ‖zPart x‖ < 3 / 5}

/-- An orientation preserving embedding of the part `r < 3/5` of the ring into the closed ball,
onto a relatively open set, with its inverse. -/
structure RingCollar where
  /-- The embedding. -/
  toFun : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)
  /-- The inverse. -/
  invFun : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)
  /-- The embedding goes to the ball. -/
  mapsTo : MapsTo toFun nearRing (closedBall 0 1)
  /-- The inverse after the embedding is the identity. -/
  left_inv : ∀ x ∈ nearRing, invFun (toFun x) = x
  /-- The embedding is smooth. -/
  smooth : ∀ x ∈ nearRing, ContDiffAt ℝ ∞ toFun x
  /-- The inverse is smooth. -/
  smooth_inv : ∀ x ∈ nearRing, ContDiffAt ℝ ∞ invFun (toFun x)
  /-- The embedding preserves the orientation. -/
  det_pos : ∀ x ∈ nearRing, 0 < (fderiv ℝ toFun x).det
  /-- The image is open in the closed ball. -/
  eventually_mem : ∀ x ∈ nearRing, ∀ᶠ y in 𝓝[closedBall 0 1] (toFun x), y ∈ toFun '' nearRing

namespace RingCollar

instance : CoeFun RingCollar fun _ => EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  ⟨toFun⟩

variable (J : RingCollar)

/-- The image of `r ≤ 11/20`. -/
def cut : Set (EuclideanSpace ℝ (Fin 4)) := J '' (solidRing ∩ {x | ‖zPart x‖ ≤ 11 / 20})

/-- The closed ball without the image of `r ≤ 11/20`. -/
def far : Set (EuclideanSpace ℝ (Fin 4)) := closedBall 0 1 ∩ J.cutᶜ

/-- The part `r ≤ 11/20` of the ring lies in the part `r < 3/5`. -/
theorem mem_nearRing {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ solidRing ∩ {x | ‖zPart x‖ ≤ 11 / 20}) : x ∈ nearRing :=
  ⟨hx.1, lt_of_le_of_lt (show ‖zPart x‖ ≤ 11 / 20 from hx.2) (by norm_num)⟩

/-- The removed set is compact. -/
theorem isCompact_cut : IsCompact J.cut := by
  refine IsCompact.image_of_continuousOn ?_ fun x hx =>
    (J.smooth x (mem_nearRing hx)).continuousAt.continuousWithinAt
  exact isCompact_ring.inter_right (isClosed_le contDiff_zPart.continuous.norm continuous_const)

/-- A point of the image lies in the removed set exactly when its preimage has `r ≤ 11/20`. -/
theorem apply_mem_cut_iff {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ nearRing) :
    J x ∈ J.cut ↔ ‖zPart x‖ ≤ 11 / 20 := by
  refine ⟨fun ⟨x', hx', e⟩ => ?_, fun h => ⟨x, ⟨hx.1, h⟩, rfl⟩⟩
  have h := J.left_inv _ (mem_nearRing hx')
  rw [e, J.left_inv _ hx] at h
  rw [h]
  exact hx'.2

/-- Charts of the far part. -/
theorem exists_domainChart_far (p : J.far) :
    ∃ c : Manifold.DomainChart (𝓡∂ 4) J.far, (p : EuclideanSpace ℝ (Fin 4)) ∈ c.source :=
  exists_domainChart_ballInter J.isCompact_cut.isClosed.isOpen_compl p

instance : ChartedSpace (EuclideanHalfSpace 4) J.far :=
  Manifold.DomainChart.chartedSpace J.exists_domainChart_far

instance : IsManifold (𝓡∂ 4) ∞ J.far :=
  Manifold.DomainChart.isManifold J.exists_domainChart_far

instance : IsManifold (𝓡∂ 4) 1 J.far := IsManifold.of_le (n := ∞) (by simp)

/-- The overlap on the far side is the image of the part `11/20 < r < 3/5`. -/
def overlap : TopologicalSpace.Opens J.far :=
  ⟨{y | (y : EuclideanSpace ℝ (Fin 4)) ∈ J '' nearRing}, isOpen_iff_eventually.2 fun y hy => by
    obtain ⟨x, hx, e⟩ := hy
    have h := J.eventually_mem x hx
    rw [e] at h
    exact (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
      (s := univ) (fun z _ => z.2.1)).eventually h |>.filter_mono (by simp)⟩

/-- A point of the overlap on the far side is `J x` with `11/20 < r < 3/5`. -/
theorem exists_of_mem_overlap {y : J.far} (hy : y ∈ J.overlap) :
    ∃ x ∈ nearRing, J x = y ∧ J.invFun y = x ∧ 11 / 20 < ‖zPart x‖ := by
  obtain ⟨x, hx, e⟩ := hy
  refine ⟨x, hx, e, e ▸ J.left_inv x hx, not_le.1 fun h => y.2.2 ?_⟩
  rw [← e]
  exact (J.apply_mem_cut_iff hx).2 h

/-- The far part is not empty. -/
theorem nonempty_far : J.far.Nonempty := by
  have hz : ‖zPart (toR4 (((7 / 12 : ℝ) : ℂ), 0))‖ = 7 / 12 := by
    rw [zPart_toR4, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hx : toR4 (((7 / 12 : ℝ) : ℂ), 0) ∈ nearRing := by
    refine ⟨(mem_ring_iff_of_half_le (by rw [hz]; norm_num)).2 ?_, ?_⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq, hz, wPart_toR4, norm_zero]
      norm_num
    · show ‖zPart _‖ < 3 / 5
      rw [hz]
      norm_num
  refine ⟨_, J.mapsTo hx, fun h => ?_⟩
  have := (J.apply_mem_cut_iff hx).1 h
  rw [hz] at this
  norm_num at this

open Classical in
/-- A point of the far part, with a default value. -/
def toFar (x : EuclideanSpace ℝ (Fin 4)) : J.far :=
  if h : x ∈ J.far then ⟨x, h⟩ else ⟨_, J.nonempty_far.some_mem⟩

/-- In the far part the point is the given one. -/
theorem val_toFar {x : EuclideanSpace ℝ (Fin 4)} (h : x ∈ J.far) :
    (J.toFar x : EuclideanSpace ℝ (Fin 4)) = x := by
  rw [toFar, dif_pos h]

/-- Points of the overlap on the near side lie in the ring. -/
theorem mem_nearRing_of_mem_nearOverlap {x : nearPiece} (hx : x ∈ nearOverlap) :
    (x : EuclideanSpace ℝ (Fin 4)) ∈ nearRing :=
  ⟨mem_ring_of_mem_nearOverlap hx, x.2.2⟩

/-- The embedding carries the overlap on the near side to that on the far side. -/
theorem apply_mem_overlap {x : nearPiece} (hx : x ∈ nearOverlap) :
    ∃ h : J x ∈ J.far, (⟨_, h⟩ : J.far) ∈ J.overlap := by
  have hr := mem_nearRing_of_mem_nearOverlap hx
  refine ⟨⟨J.mapsTo hr, fun h => ?_⟩, x, hr, rfl⟩
  have h' := (J.apply_mem_cut_iff hr).1 h
  linarith [(show 11 / 20 < ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ from hx)]

/-- The inverse carries the overlap on the far side to that on the near side. -/
theorem invFun_mem_nearOverlap {y : J.far} (hy : y ∈ J.overlap) :
    ∃ h : J.invFun y ∈ nearPiece, (⟨_, h⟩ : nearPiece) ∈ nearOverlap := by
  obtain ⟨x, hx, -, h, h'⟩ := J.exists_of_mem_overlap hy
  rw [h]
  exact ⟨⟨ring_subset_closedBall hx.1, hx.2⟩, h'⟩

/-- On the overlap the gluing map is the embedding. -/
theorem val_toFar_apply {x : nearPiece} (hx : x ∈ nearOverlap) :
    (J.toFar (J x) : EuclideanSpace ℝ (Fin 4)) = J x :=
  J.val_toFar (J.apply_mem_overlap hx).1

/-- On the overlap the inverse gluing map is the inverse of the embedding. -/
theorem val_toNear_invFun {y : J.far} (hy : y ∈ J.overlap) :
    (toNear (J.invFun y) : EuclideanSpace ℝ (Fin 4)) = J.invFun y :=
  val_toNear (J.invFun_mem_nearOverlap hy).1

/-- The gluing map is smooth. -/
theorem contMDiffAt_toFar {x : nearPiece} (hx : x ∈ nearOverlap) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun x : nearPiece => J.toFar (J x)) x := by
  refine Manifold.DomainChart.contMDiffAt_of_comp_val J.exists_domainChart_far _ _ _ ?_
  refine ((J.smooth _ (mem_nearRing_of_mem_nearOverlap hx)).contMDiffAt.comp x
    (Manifold.DomainChart.contMDiff_val exists_domainChart_near x)).congr_of_eventuallyEq ?_
  filter_upwards [nearOverlap.isOpen.mem_nhds hx] with z hz
  exact J.val_toFar_apply hz

/-- The inverse gluing map is smooth. -/
theorem contMDiffAt_toNear {y : J.far} (hy : y ∈ J.overlap) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun y : J.far => toNear (J.invFun y)) y := by
  refine Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart_near _ _ _ ?_
  obtain ⟨x, hx, e, -, -⟩ := J.exists_of_mem_overlap hy
  refine ((e ▸ J.smooth_inv x hx).contMDiffAt.comp y
    (Manifold.DomainChart.contMDiff_val J.exists_domainChart_far y)).congr_of_eventuallyEq ?_
  filter_upwards [J.overlap.isOpen.mem_nhds hy] with z hz
  exact J.val_toNear_invFun hz

/-- The data gluing the near part of the ball to the far part along the collar. -/
def gluing : Manifold.OpenGluing nearPiece J.far where
  U := nearOverlap
  V := J.overlap
  σ x := J.toFar (J x)
  τ y := toNear (J.invFun y)
  σ_mem x hx := by
    obtain ⟨h, h'⟩ := J.apply_mem_overlap hx
    show J.toFar (J x) ∈ J.overlap
    rwa [toFar, dif_pos h]
  τ_mem y hy := by
    obtain ⟨h, h'⟩ := J.invFun_mem_nearOverlap hy
    show toNear (J.invFun y) ∈ nearOverlap
    rwa [toNear, dif_pos h]
  τ_σ x hx := Subtype.ext <| by
    obtain ⟨h, h'⟩ := J.apply_mem_overlap hx
    have hr := mem_nearRing_of_mem_nearOverlap hx
    rw [toFar, dif_pos h, J.val_toNear_invFun h']
    exact J.left_inv _ hr
  σ_τ y hy := Subtype.ext <| by
    obtain ⟨h, h'⟩ := J.invFun_mem_nearOverlap hy
    obtain ⟨x, hx, e, e', -⟩ := J.exists_of_mem_overlap hy
    rw [toNear, dif_pos h, J.val_toFar_apply h']
    show J (J.invFun y) = y
    rw [e', e]
  continuousOn_σ _ hx := (J.contMDiffAt_toFar hx).continuousAt.continuousWithinAt
  continuousOn_τ _ hy := (J.contMDiffAt_toNear hy).continuousAt.continuousWithinAt

/-- The gluing data are smooth. -/
theorem isSmooth_gluing : J.gluing.IsSmooth (𝓡∂ 4) ∞ :=
  ⟨fun _ hx => J.contMDiffAt_toFar hx, fun _ hy => J.contMDiffAt_toNear hy⟩

/-- The glued space is a smooth manifold. -/
instance isManifold_gluing : IsManifold (𝓡∂ 4) ∞ J.gluing.Space :=
  Manifold.OpenGluing.isManifold J.isSmooth_gluing

instance : IsManifold (𝓡∂ 4) 1 J.gluing.Space := IsManifold.of_le (n := ∞) (by simp)

/-- The glued space is Hausdorff. -/
theorem t2Space_gluing : T2Space J.gluing.Space := by
  refine J.gluing.t2Space fun x y hx hy => ?_
  have hle : ‖zPart (x : EuclideanSpace ℝ (Fin 4))‖ ≤ 11 / 20 :=
    not_lt.1 fun h => hx (show x ∈ nearOverlap from h)
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨{z | ‖zPart (z : EuclideanSpace ℝ (Fin 4))‖ < 11 / 20}, univ,
      isOpen_lt (contDiff_zPart.continuous.comp continuous_subtype_val).norm continuous_const,
      isOpen_univ, hlt, mem_univ _, fun z hz hzU => absurd hzU (not_lt.2 (le_of_lt (α := ℝ) hz))⟩
  · have hr : (x : EuclideanSpace ℝ (Fin 4)) ∈ nearRing :=
      ⟨(mem_ring_iff_of_half_le (by linarith)).2 (mem_closedBall_zero_iff.1 x.2.1), x.2.2⟩
    have hne : J x ≠ (y : EuclideanSpace ℝ (Fin 4)) := fun e => y.2.2 (e ▸
      (J.apply_mem_cut_iff hr).2 hle)
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
    obtain ⟨O, hOA, hO, hxO⟩ := _root_.mem_nhds_iff.1
      ((J.smooth _ hr).continuousAt.preimage_mem_nhds (hA.mem_nhds hxA))
    refine ⟨Subtype.val ⁻¹' O, Subtype.val ⁻¹' B, hO.preimage continuous_subtype_val,
      hB.preimage continuous_subtype_val, hxO, hyB, fun z hz hzU hzB => ?_⟩
    refine Set.disjoint_left.1 hAB (hOA hz) ?_
    show J z ∈ B
    rw [← J.val_toFar_apply hzU]
    exact hzB

/-- The glued manifold has an orientation equal to the standard one on both pieces. -/
theorem exists_orientation_gluing :
    ∃ (oA : Manifold.Orientation (𝓡∂ 4) nearPiece) (oB : Manifold.Orientation (𝓡∂ 4) J.far)
      (o : Manifold.Orientation (𝓡∂ 4) J.gluing.Space),
      (oA.Preserves (Manifold.Orientation.euclidean 4) Subtype.val ∧
        oB.Preserves (Manifold.Orientation.euclidean 4) Subtype.val) ∧
      oA.Preserves o J.gluing.inl ∧ oB.Preserves o J.gluing.inr := by
  have hA := Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) exists_domainChart_near
  have hB := Manifold.DomainChart.contMDiff_val J.exists_domainChart_far
  have hAb := Manifold.DomainChart.bijective_mfderiv_val (I := 𝓡∂ 4) exists_domainChart_near rfl
  have hBb := Manifold.DomainChart.bijective_mfderiv_val J.exists_domainChart_far rfl
  obtain ⟨oA, hoA, -⟩ := Manifold.Orientation.existsUnique_preserves
    (Manifold.Orientation.euclidean 4) (hA.of_le (by simp)) hAb
  obtain ⟨oB, hoB, -⟩ := Manifold.Orientation.existsUnique_preserves
    (Manifold.Orientation.euclidean 4) (hB.of_le (by simp)) hBb
  have hD : J.gluing.IsSmooth (𝓡∂ 4) 1 :=
    ⟨fun x hx => (J.isSmooth_gluing.1 x hx).of_le (by simp),
      fun y hy => (J.isSmooth_gluing.2 y hy).of_le (by simp)⟩
  have hσ : ∀ x ∈ J.gluing.U, oA.PreservesAt oB J.gluing.σ x := fun x hx => by
    have hr := mem_nearRing_of_mem_nearOverlap hx
    refine preservesAt_of_factor hoB hB (hoA x) ((hA x).mdifferentiableAt (by simp))
      ((hD.1 x hx).mdifferentiableAt one_ne_zero) ((J.smooth _ hr).differentiableAt (by simp))
      (J.det_pos _ hr) ?_
    filter_upwards [nearOverlap.isOpen.mem_nhds hx] with z hz
    exact J.val_toFar_apply hz
  obtain ⟨oS, h1, h2⟩ := Manifold.OpenGluing.exists_orientation hD oA oB hσ
  exact ⟨oA, oB, oS, ⟨hoA, hoB⟩, h1, h2⟩

end RingCollar

end Kirby.DualHandles
