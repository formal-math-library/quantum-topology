/-
Diffeomorphisms of a slab of a closed 3-manifold, from diffeomorphisms of the plane.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LevelGluing

/-!
# Slabs over regions of the plane

A chart of a slab of a closed 3-manifold `Y` shows a part of the slab `|h| < δ` as the product of a
region of the plane with an interval, such that the function `h` is the second coordinate.  A
diffeomorphism of the plane with compact support in the region acts on the slab.

## Main definitions

* `FurtherProofs.KuperbergHennings.IsSlabChart`: the charts.
* `FurtherProofs.KuperbergHennings.slabTwist`: the action of the diffeomorphisms of the plane.

## Main results

* `FurtherProofs.KuperbergHennings.IsSlabChart.isSlabMap`: they give diffeomorphisms of the slab.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FarFloer.Contact (spaceCoord)

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The product of a region of the plane with the interval from `-δ` to `δ`. -/
def slabBox (Q : Set ℂ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (spaceCoord x).1 ∈ Q ∧ |x 2| < δ}

/-- A map of the plane acts on the first two coordinates. -/
def planeMap (φ : ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  spaceCoord.symm (φ (spaceCoord x).1, x 2)

/-- The map `κ` shows a part of the slab `|h| < δ` of the closed manifold `Y` as the product of the
region `Q` of the plane with an interval. -/
structure IsSlabChart (Y : BordismB.ClosedOrientedManifold 3) (h : Y.carrier → ℝ) (Q : Set ℂ)
    (δ : ℝ) (κ : EuclideanSpace ℝ (Fin 3) → Y.carrier) : Prop where
  /-- The region is open. -/
  isOpen : IsOpen Q
  /-- The function `h` is the last coordinate. -/
  apply_eq : ∀ x ∈ slabBox Q δ, h (κ x) = x 2
  /-- The chart is injective. -/
  injOn : InjOn κ (slabBox Q δ)
  /-- The chart is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ x ∈ slabBox Q δ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ κ x
  /-- The chart preserves the orientation. -/
  preservesAt : ∀ x ∈ slabBox Q δ,
    (Manifold.Orientation.euclidean 3).PreservesAt Y.orientation κ x

/-- The action of a map of the plane on a manifold with a chart of a slab. -/
def slabTwist {X : Type*} (κ : EuclideanSpace ℝ (Fin 3) → X) (Q : Set ℂ) (δ : ℝ) (φ : ℂ → ℂ)
    (y : X) : X :=
  open Classical in if h : ∃ x ∈ slabBox Q δ, κ x = y then κ (planeMap φ h.choose) else y

@[simp] theorem spaceCoord_planeMap (φ : ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceCoord (planeMap φ x) = (φ (spaceCoord x).1, x 2) :=
  spaceCoord.apply_symm_apply _

@[simp] theorem planeMap_two (φ : ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : planeMap φ x 2 = x 2 :=
  rfl

theorem planeMap_of_eq {φ : ℂ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : φ (spaceCoord x).1 = (spaceCoord x).1) : planeMap φ x = x := by
  rw [planeMap, h]
  exact spaceCoord.symm_apply_apply x

theorem contDiff_planeMap {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (planeMap φ) :=
  spaceCoord.symm.contDiff.comp ((hφ.comp (contDiff_fst.comp spaceCoord.contDiff)).prodMk
    (contDiff_snd.comp spaceCoord.contDiff))

theorem hasFDerivAt_planeMap {φ : ℂ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ (spaceCoord x).1) :
    HasFDerivAt (planeMap φ) ((spaceCoord.symm : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (((fderiv ℝ φ (spaceCoord x).1).prodMap (.id ℝ ℝ)).comp
        (spaceCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ))) x :=
  spaceCoord.symm.hasFDerivAt.comp x
    ((hφ.hasFDerivAt.prodMap (spaceCoord x) (hasFDerivAt_id _)).comp x spaceCoord.hasFDerivAt)

theorem preservesAt_planeMap {φ : ℂ → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ (spaceCoord x).1)
    (hdet : 0 < (fderiv ℝ φ (spaceCoord x).1).det) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (planeMap φ) x := by
  have h := LinearMap.det_conj ((fderiv ℝ φ (spaceCoord x).1 : ℂ →ₗ[ℝ] ℂ).prodMap
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) spaceCoord.symm.toLinearEquiv
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, (hasFDerivAt_planeMap hφ).fderiv]
  generalize hL : (spaceCoord.symm : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (((fderiv ℝ φ (spaceCoord x).1).prodMap (.id ℝ ℝ)).comp
        (spaceCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ)) = L
  have h1 : (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (spaceCoord.symm.toLinearEquiv : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        ((fderiv ℝ φ (spaceCoord x).1 : ℂ →ₗ[ℝ] ℂ).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∘ₗ
          (spaceCoord.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ × ℝ) := by
    rw [← hL]
    rfl
  have h2 := Manifold.Orientation.basisFun_det_apply_single
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  rw [h1, h] at h2
  rw [← h1] at h2
  exact lt_of_lt_of_eq hdet h2.symm

section Twist

variable {Y : BordismB.ClosedOrientedManifold 3} {h : Y.carrier → ℝ} {Q K : Set ℂ} {δ : ℝ}
  {κ : EuclideanSpace ℝ (Fin 3) → Y.carrier} {φ φ' : ℂ → ℂ}

/-- A map which is injective and the identity outside a subset of `Q` keeps `Q`. -/
theorem mem_of_eq_off (hK : K ⊆ Q) (hinj : Function.Injective φ) (hoff : ∀ p ∉ K, φ p = p) {p : ℂ}
    (hp : p ∈ Q) : φ p ∈ Q := by
  by_contra hc
  exact hc ((hinj (hoff _ fun h => hc (hK h))).symm ▸ hp)

/-- The action in the chart. -/
theorem IsSlabChart.slabTwist_apply (H : IsSlabChart Y h Q δ κ) (φ : ℂ → ℂ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ slabBox Q δ) :
    slabTwist κ Q δ φ (κ x) = κ (planeMap φ x) := by
  have he : ∃ x' ∈ slabBox Q δ, κ x' = κ x := ⟨x, hx, rfl⟩
  rw [slabTwist, dif_pos he, H.injOn he.choose_spec.1 hx he.choose_spec.2]

/-- Outside the support of the map of the plane the action is the identity. -/
theorem IsSlabChart.slabTwist_of_notMem (H : IsSlabChart Y h Q δ κ) (hoff : ∀ p ∉ K, φ p = p)
    {y : Y.carrier} (hy : y ∉ κ '' slabBox K δ) : slabTwist κ Q δ φ y = y := by
  by_cases he : ∃ x ∈ slabBox Q δ, κ x = y
  · obtain ⟨x, hx, rfl⟩ := he
    rw [H.slabTwist_apply φ hx, planeMap_of_eq (hoff _ fun hK => hy ⟨x, ⟨hK, hx.2⟩, rfl⟩)]
  · rw [slabTwist, dif_neg he]

/-- A compact part of the slab is closed. -/
theorem IsSlabChart.isClosed_image (H : IsSlabChart Y h Q δ κ) (hK : IsCompact K) (hKQ : K ⊆ Q)
    {ε : ℝ} (hε : ε < δ) : IsClosed (κ '' {x | (spaceCoord x).1 ∈ K ∧ |x 2| ≤ ε}) := by
  have h1 : {x | (spaceCoord x).1 ∈ K ∧ |x 2| ≤ ε} = spaceCoord.symm '' (K ×ˢ Icc (-ε) ε) := by
    ext x
    rw [spaceCoord.symm.image_eq_preimage_symm]
    simp only [mem_ofPred_eq, abs_le]
    rfl
  refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_ fun x hx =>
    (H.isLocalDiffeomorphAt x ⟨hKQ hx.1, hx.2.trans_lt hε⟩).contMDiffAt.continuousAt
      |>.continuousWithinAt)
  rw [h1]
  exact (hK.prod isCompact_Icc).image spaceCoord.symm.continuous

theorem isOpen_slabBox (hQ : IsOpen Q) (δ : ℝ) : IsOpen (slabBox Q δ) :=
  (hQ.preimage (continuous_fst.comp spaceCoord.continuous)).inter
    (isOpen_lt (continuous_snd.comp spaceCoord.continuous).abs continuous_const)

/-- Outside the support of the map of the plane the action is the identity near every point of the
slab. -/
theorem IsSlabChart.slabTwist_eventuallyEq (H : IsSlabChart Y h Q δ κ) (hh : Continuous h)
    (hK : IsCompact K) (hKQ : K ⊆ Q) (hoff : ∀ p ∉ K, φ p = p) {y : Y.carrier} (hy : |h y| < δ)
    (hyK : y ∉ κ '' slabBox K δ) : slabTwist κ Q δ φ =ᶠ[𝓝 y] id := by
  obtain ⟨ε, hyε, hε⟩ := exists_between hy
  have hc : y ∉ κ '' {x | (spaceCoord x).1 ∈ K ∧ |x 2| ≤ ε} := by
    rintro ⟨x, hx, rfl⟩
    exact hyK ⟨x, ⟨hx.1, hx.2.trans_lt hε⟩, rfl⟩
  filter_upwards [(H.isClosed_image hK hKQ hε).isOpen_compl.mem_nhds hc,
    (isOpen_lt hh.abs continuous_const).mem_nhds hyε] with z hz hzε
  refine H.slabTwist_of_notMem hoff ?_
  rintro ⟨x, hx, rfl⟩
  have h1 := H.apply_eq x ⟨hKQ hx.1, hx.2⟩
  exact hz ⟨x, ⟨hx.1, by rw [← h1]; exact hzε.le⟩, rfl⟩

/-- The action is smooth and preserves the orientation. -/
theorem IsSlabChart.slabTwist_smooth (H : IsSlabChart Y h Q δ κ) (hh : Continuous h)
    (hK : IsCompact K) (hKQ : K ⊆ Q) (hoff : ∀ p ∉ K, φ p = p) (hφ : ContDiff ℝ ∞ φ)
    (hinj : Function.Injective φ) (hdet : ∀ p, 0 < (fderiv ℝ φ p).det) {y : Y.carrier}
    (hy : |h y| < δ) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (slabTwist κ Q δ φ) y ∧
      Y.orientation.PreservesAt Y.orientation (slabTwist κ Q δ φ) y := by
  by_cases he : y ∈ κ '' slabBox K δ
  · obtain ⟨x, hxK, rfl⟩ := he
    have hx : x ∈ slabBox Q δ := ⟨hKQ hxK.1, hxK.2⟩
    have hx' : planeMap φ x ∈ slabBox Q δ :=
      ⟨by rw [spaceCoord_planeMap]; exact mem_of_eq_off hKQ hinj hoff hx.1, hx.2⟩
    have h1 : slabTwist κ Q δ φ ∘ κ =ᶠ[𝓝 x] κ ∘ planeMap φ := by
      filter_upwards [(isOpen_slabBox H.isOpen δ).mem_nhds hx] with z hz
      exact H.slabTwist_apply φ hz
    have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (planeMap φ) x :=
      (contDiff_planeMap hφ).contMDiff.contMDiffAt
    have hd := H.isLocalDiffeomorphAt x hx
    have hd' := H.isLocalDiffeomorphAt _ hx'
    have h3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (slabTwist κ Q δ φ ∘ κ) x :=
      (hd'.contMDiffAt.comp x h2).congr_of_eventuallyEq h1
    have h4 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (slabTwist κ Q δ φ) (κ x) := by
      have h5 : hd.localInverse (κ x) = x := hd.localInverse_left_inv hd.localInverse_mem_target
      have h6 := ContMDiffAt.comp (κ x) (h5.symm ▸ h3) hd.localInverse_contMDiffAt
      refine h6.congr_of_eventuallyEq ?_
      filter_upwards [hd.localInverse_eventuallyEq_right] with z hz
      exact congrArg (slabTwist κ Q δ φ) hz.symm
    refine ⟨h4, (H.preservesAt x hx).of_comp_right ?_ (h4.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))⟩
    exact ((H.preservesAt _ hx').comp (preservesAt_planeMap ((hφ.differentiable (by simp)) _)
      (hdet _)) (hd'.mdifferentiableAt (by simp))
        (h2.mdifferentiableAt (by simp))).congr_of_eventuallyEq h1.symm
  · have he' := H.slabTwist_eventuallyEq hh hK hKQ hoff hy he
    exact ⟨contMDiffAt_id.congr_of_eventuallyEq he',
      (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq he'.symm⟩

/-- The action of a map followed by that of its inverse is the identity. -/
theorem IsSlabChart.slabTwist_slabTwist (H : IsSlabChart Y h Q δ κ) (hKQ : K ⊆ Q)
    (hoff : ∀ p ∉ K, φ p = p) (hinv : ∀ p, φ' (φ p) = p) (y : Y.carrier) :
    slabTwist κ Q δ φ' (slabTwist κ Q δ φ y) = y := by
  have hinj : Function.Injective φ := Function.LeftInverse.injective hinv
  have hoff' : ∀ p ∉ K, φ' p = p := fun p hp => by
    conv_lhs => rw [← hoff p hp]
    exact hinv p
  by_cases he : y ∈ κ '' slabBox K δ
  · obtain ⟨x, hx, rfl⟩ := he
    have hxQ : x ∈ slabBox Q δ := ⟨hKQ hx.1, hx.2⟩
    have hx' : planeMap φ x ∈ slabBox Q δ :=
      ⟨by rw [spaceCoord_planeMap]; exact mem_of_eq_off hKQ hinj hoff hxQ.1, hx.2⟩
    rw [H.slabTwist_apply φ hxQ, H.slabTwist_apply φ' hx']
    congr 1
    rw [planeMap, spaceCoord_planeMap, planeMap_two, hinv]
    exact spaceCoord.symm_apply_apply x
  · rw [H.slabTwist_of_notMem hoff he, H.slabTwist_of_notMem hoff' he]

/-- The action keeps the function `h`. -/
theorem IsSlabChart.apply_slabTwist (H : IsSlabChart Y h Q δ κ) (hKQ : K ⊆ Q)
    (hinj : Function.Injective φ) (hoff : ∀ p ∉ K, φ p = p) (y : Y.carrier) :
    h (slabTwist κ Q δ φ y) = h y := by
  by_cases he : y ∈ κ '' slabBox K δ
  · obtain ⟨x, hx, rfl⟩ := he
    have hxQ : x ∈ slabBox Q δ := ⟨hKQ hx.1, hx.2⟩
    have hx' : planeMap φ x ∈ slabBox Q δ :=
      ⟨by rw [spaceCoord_planeMap]; exact mem_of_eq_off hKQ hinj hoff hxQ.1, hx.2⟩
    rw [H.slabTwist_apply φ hxQ, H.apply_eq x hxQ, H.apply_eq _ hx', planeMap_two]
  · rw [H.slabTwist_of_notMem hoff he]

/-- **A diffeomorphism of the plane with compact support in the region of a chart of the slab gives
a diffeomorphism of the slab.** -/
theorem IsSlabChart.isSlabMap (H : IsSlabChart Y h Q δ κ) (hh : Continuous h) (hK : IsCompact K)
    (hKQ : K ⊆ Q) (hoff : ∀ p ∉ K, φ p = p) (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ')
    (hinv : ∀ p, φ' (φ p) = p) (hinv' : ∀ p, φ (φ' p) = p)
    (hdet : ∀ p, 0 < (fderiv ℝ φ p).det) (hdet' : ∀ p, 0 < (fderiv ℝ φ' p).det) :
    IsSlabMap Y h δ (slabTwist κ Q δ φ) (slabTwist κ Q δ φ') := by
  have hinj : Function.Injective φ := Function.LeftInverse.injective hinv
  have hinj' : Function.Injective φ' := Function.LeftInverse.injective hinv'
  have hoff' : ∀ p ∉ K, φ' p = p := fun p hp => by
    conv_lhs => rw [← hoff p hp]
    exact hinv p
  exact ⟨fun y _ => H.apply_slabTwist hKQ hinj hoff y,
    fun y _ => H.apply_slabTwist hKQ hinj' hoff' y,
    fun y _ => H.slabTwist_slabTwist hKQ hoff hinv y,
    fun y _ => H.slabTwist_slabTwist hKQ hoff' hinv' y,
    fun y hy => (H.slabTwist_smooth hh hK hKQ hoff hφ hinj hdet hy).1,
    fun y hy => (H.slabTwist_smooth hh hK hKQ hoff' hφ' hinj' hdet' hy).1,
    fun y hy => (H.slabTwist_smooth hh hK hKQ hoff hφ hinj hdet hy).2⟩

end Twist

end FurtherProofs.KuperbergHennings
