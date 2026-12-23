/-
The lens space `L(4, 1)` as a regluing of the two solid tori of the 3-sphere.
-/
import Canon.Lemmas.Manifold3.CliffordRegluing
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.LensSurgery
import Canon.Manifold3.OrientedLensSpace

/-!
# The lens space `L(4, 1)` from the two solid tori of the sphere

The map `(z, w) ↦ [z β, |w| β]`, `β` a fourth root of the phase of `w`, carries the solid torus
`|z| ≤ |w|` of the sphere onto the image of the same torus in `L(4, 1)`, and its conjugate by the
exchange of the coordinates does so for the other torus.  On the Clifford torus the two differ by
`(z, w) ↦ (z⁴ w, z⁻¹)`, so the lens space, oriented by the sphere, is the regluing by this map.

## Main results

* `FurtherTheory.CliffordLens.isOrientedRegluing_lens`: `L(4, 1)` as an oriented regluing.
* `FurtherTheory.CliffordLens.isOrientedLensSpace_quarter`: the orbit space is `L(4, 1)`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.CliffordLens

open Manifold3 Manifold3.LensSurgery Manifold3.CliffordRegluing WRT.Clifford Knot.SphereTube

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The exchange of the two complex coordinates on the sphere. -/
abbrev exchange : CliffordRegluing.S3 ≃ CliffordRegluing.S3 := Manifold.sphereEquiv swapCoords

/-- The first coordinate after the exchange. -/
theorem zCoord_swapCoords (v : EuclideanSpace ℝ (Fin 4)) : zCoord (swapCoords v) = wCoord v :=
  coord₁_swapCoords v

/-- The second coordinate after the exchange. -/
theorem wCoord_swapCoords (v : EuclideanSpace ℝ (Fin 4)) : wCoord (swapCoords v) = zCoord v :=
  coord₂_swapCoords v

/-- The exchange sends `(z, w)` to `(w, z)`. -/
theorem coords_exchange (x : CliffordRegluing.S3) :
    zCoord (exchange x).1 = wCoord x.1 ∧ wCoord (exchange x).1 = zCoord x.1 := by
  simp [zCoord_swapCoords, wCoord_swapCoords]

/-- The exchange is an involution. -/
theorem exchange_exchange (x : CliffordRegluing.S3) : exchange (exchange x) = x :=
  Subtype.ext (ext_coords ((coords_exchange _).1.trans (coords_exchange x).2)
    ((coords_exchange _).2.trans (coords_exchange x).1))

/-- The exchange commutes with the action of the fourth roots of unity, so it descends to the
lens space. -/
theorem sphereCover_exchange {x y : CliffordRegluing.S3}
    (h : sphereCover Quaternion.quarterSubgroup x = sphereCover Quaternion.quarterSubgroup y) :
    sphereCover Quaternion.quarterSubgroup (exchange x) =
      sphereCover Quaternion.quarterSubgroup (exchange y) := by
  refine sphereCover_quarterSubgroup_eq_iff.2 ?_
  rcases sphereCover_quarterSubgroup_eq_iff.1 h with e | e | e | e
  · exact Or.inl (congrArg exchange e)
  · refine Or.inr (Or.inl (Subtype.ext (ext_coords ?_ ?_))) <;>
      simp [zCoord_swapCoords, wCoord_swapCoords, e, coe_sphereMulLeftI, zCoord_coordMulLeftI, wCoord_coordMulLeftI]
  · refine Or.inr (Or.inr (Or.inl (Subtype.ext (ext_coords ?_ ?_)))) <;>
      simp [zCoord_swapCoords, wCoord_swapCoords, e, coe_neg_sphere, zCoord_neg, wCoord_neg]
  · refine Or.inr (Or.inr (Or.inr (Subtype.ext (ext_coords ?_ ?_)))) <;>
      simp [zCoord_swapCoords, wCoord_swapCoords, e, coe_neg_sphere, coe_sphereMulLeftI, zCoord_neg, wCoord_neg,
        zCoord_coordMulLeftI, wCoord_coordMulLeftI]

/-- Points over one point of the lens space have coordinates of the same moduli. -/
theorem norm_coord_eq {x y : CliffordRegluing.S3}
    (h : sphereCover Quaternion.quarterSubgroup x = sphereCover Quaternion.quarterSubgroup y) :
    ‖zCoord y.1‖ = ‖zCoord x.1‖ ∧ ‖wCoord y.1‖ = ‖wCoord x.1‖ := by
  rcases sphereCover_quarterSubgroup_eq_iff.1 h with e | e | e | e <;>
    simp [e, coe_neg_sphere, coe_sphereMulLeftI, zCoord_neg, wCoord_neg, zCoord_coordMulLeftI,
      wCoord_coordMulLeftI]

/-- The moduli of the coordinates of the point `(z β, |w| β)`. -/
theorem norm_coord_rootPt (β : Circle) (x : CliffordRegluing.S3) :
    ‖zCoord (rootPt β x).1‖ = ‖zCoord x.1‖ ∧ ‖wCoord (rootPt β x).1‖ = ‖wCoord x.1‖ := by
  simp [coe_rootPt, zCoord_rootFun, wCoord_rootFun, Circle.norm_coe]

/-- The complement of the upper torus is `|w| ≤ |z|`, that of the lower one `|z| ≤ |w|`. -/
theorem notMem_iff (x : CliffordRegluing.S3) :
    (x ∉ upper ↔ ‖wCoord x.1‖ ≤ ‖zCoord x.1‖) ∧ (x ∉ lower ↔ ‖zCoord x.1‖ ≤ ‖wCoord x.1‖) := by
  have h1 : ‖zCoord x.1‖ ^ 2 = normSq₁ x.1 := norm_coord₁_sq _
  have h2 : ‖wCoord x.1‖ ^ 2 = normSq₂ x.1 := norm_coord₂_sq _
  have h3 := normSq_add x
  constructor
  · rw [mem_upper_iff, not_lt, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    constructor <;> intro <;> linarith
  · rw [mem_lower_iff, not_lt, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    constructor <;> intro <;> linarith

/-- The exchange exchanges the two solid tori. -/
theorem exchange_notMem_lower_iff (x : CliffordRegluing.S3) : exchange x ∉ lower ↔ x ∉ upper := by
  rw [(notMem_iff _).2, (notMem_iff _).1, (coords_exchange x).1, (coords_exchange x).2]

/-- The map of the second solid torus into the lens space: the map `lensMap` conjugated by the
exchange of the coordinates. -/
def sndMap (x : CliffordRegluing.S3) : SphereQuotient Quaternion.quarterSubgroup :=
  sphereCover Quaternion.quarterSubgroup
    (exchange (rootPt (rootBranch 1 (wCoord (exchange x).1)) (exchange x)))

/-- It can be computed with any fourth root of the phase of `z`. -/
theorem sndMap_eq {x : CliffordRegluing.S3} (hx : zCoord x.1 ≠ 0) {β : Circle}
    (hβ : (β : ℂ) ^ 4 = UnknotSurgery.phase (zCoord x.1)) :
    sndMap x = sphereCover Quaternion.quarterSubgroup (exchange (rootPt β (exchange x))) := by
  refine sphereCover_exchange (sphereCover_rootPt_eq ?_ (exchange x))
  rw [(coords_exchange x).2, rootBranch_pow 1 hx, hβ]

/-- The composite with the exchange of the covering is the exchanged projection. -/
theorem sndMap_exchange_coverSelf (x : greatCircle.complement) :
    sndMap (exchange (coverSelf x : CliffordRegluing.S3)) =
      sphereCover Quaternion.quarterSubgroup (exchange (x : CliffordRegluing.S3)) := by
  refine sphereCover_exchange ?_
  rw [exchange_exchange]
  exact lensMap_coverSelf x

/-- The map of the second solid torus is smooth off the circle `z = 0`. -/
theorem contMDiffAt_sndMap {x : CliffordRegluing.S3} (hx : zCoord x.1 ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ sndMap x := by
  have hne : wCoord (exchange x).1 ≠ 0 := by rwa [(coords_exchange x).2]
  set c : Circle := rootBranch 1 (wCoord (exchange x).1) with hc
  have hmem : exchange x ∈ branchOpens c := by
    change wCoord (exchange x).1 * (starRingEnd ℂ) ((c : ℂ) ^ 4) ∈ Complex.slitPlane
    rw [hc, rootBranch_pow 1 hne]
    nth_rewrite 1 [← norm_mul_phase (wCoord (exchange x).1)]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, UnknotSurgery.norm_phase hne]
    simpa [wCoord_swapCoords] using hx
  have hS : ContMDiff (𝓡 3) (𝓡 3) ∞ exchange :=
    (Manifold.contMDiff_sphereEquiv (n := 3) swapCoords).of_le le_top
  have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y : CliffordRegluing.S3 => sphereCover Quaternion.quarterSubgroup
      (exchange (rootPt (rootBranch c (wCoord (exchange y).1)) (exchange y)))) x :=
    (((contMDiff_sphereCover Quaternion.quarterSubgroup).of_le le_top).comp hS).contMDiffAt.comp x
      ((contMDiffAt_rootPt_rootBranch c hmem).comp x (hS x))
  refine h.congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : CliffordRegluing.S3 | zCoord y.1 ≠ 0} :=
    isOpen_ne_fun (contDiff_coord₁.continuous.comp continuous_subtype_val) continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact sndMap_eq hy (by rw [rootBranch_pow c (by rwa [(coords_exchange y).2]),
    (coords_exchange y).2])

/-- The map of the second solid torus keeps orientation off the circle `z = 0`. -/
theorem preservesAt_sndMap {x : CliffordRegluing.S3} (hx : zCoord x.1 ≠ 0) :
    (Manifold.sphereOrientation 3).PreservesAt
      (SphereQuotient.orientation Quaternion.quarterSubgroup) sndMap x := by
  have hm : exchange x ∈ greatCircle.complement :=
    (UnknotSurgery.mem_complement_greatCircle _).2 (by rwa [(coords_exchange x).2])
  obtain ⟨y, hy⟩ := surjective_coverSelf ⟨exchange x, hm⟩
  have hx' : exchange (coverSelf y : CliffordRegluing.S3) = x := by rw [hy, exchange_exchange]
  have hS : ∀ z : CliffordRegluing.S3, MDifferentiableAt (𝓡 3) (𝓡 3) exchange z := fun z =>
    ((Manifold.contMDiff_sphereEquiv (n := 3) swapCoords).of_le le_top).mdifferentiableAt
      (by simp) (n := ∞)
  have hv : ∀ z : greatCircle.complement,
      MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : greatCircle.complement → CliffordRegluing.S3) z := fun z =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hcov : MDifferentiableAt (𝓡 3) (𝓡 3) coverSelf y :=
    contMDiff_coverSelf.mdifferentiableAt (by simp)
  have h1 : ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement).PreservesAt
      (Manifold.sphereOrientation 3) (exchange ∘ Subtype.val ∘ coverSelf) y :=
    (preservesAt_swapCoords _ _).comp
      ((Manifold.Orientation.restrictOpens_preserves _ _ _).comp (preserves_coverSelf _ y) (hv _)
        hcov) (hS _) ((hv _).comp y hcov)
  have h2 : ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement).PreservesAt
      (SphereQuotient.orientation Quaternion.quarterSubgroup)
      (sndMap ∘ exchange ∘ Subtype.val ∘ coverSelf) y := by
    rw [show sndMap ∘ exchange ∘ Subtype.val ∘ coverSelf =
      sphereCover Quaternion.quarterSubgroup ∘ exchange ∘ Subtype.val from
      funext sndMap_exchange_coverSelf]
    exact (preserves_sphereCover Quaternion.quarterSubgroup _).comp
      ((preservesAt_swapCoords _ _).comp
        (Manifold.Orientation.restrictOpens_preserves _ _ y) (hS _) (hv y))
      ((contMDiff_sphereCover Quaternion.quarterSubgroup _).mdifferentiableAt (by simp))
      ((hS _).comp y (hv y))
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (exchange ∘ Subtype.val ∘ coverSelf) y :=
    (hS _).comp y ((hv _).comp y hcov)
  have hψ : MDifferentiableAt (𝓡 3) (𝓡 3) sndMap ((exchange ∘ Subtype.val ∘ coverSelf) y) := by
    rw [Function.comp_apply, Function.comp_apply, hx']
    exact (contMDiffAt_sndMap hx).mdifferentiableAt (by simp)
  have h3 := Manifold.Orientation.PreservesAt.of_comp_right h1 h2 hψ hd
  rwa [Function.comp_apply, Function.comp_apply, hx'] at h3

/-- The map of the first solid torus keeps orientation off the great circle. -/
theorem preservesAt_lensMap {x : CliffordRegluing.S3} (hx : wCoord x.1 ≠ 0) :
    (Manifold.sphereOrientation 3).PreservesAt
      (SphereQuotient.orientation Quaternion.quarterSubgroup) lensMap x :=
  Manifold.Orientation.PreservesAt.of_comp_right
    (Manifold.Orientation.restrictOpens_preserves _ _
      (⟨x, (UnknotSurgery.mem_complement_greatCircle x).2 hx⟩ : greatCircle.complement))
    (preserves_lensMap _) ((contMDiffAt_lensMap hx).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

/-- **The lens space `L(4, 1)`, with the orientation from the sphere, is the regluing of the two
solid tori by `(z, w) ↦ (z⁴ w, z⁻¹)`**, the torus `|z₂| ≥ |z₁|` being the first piece. -/
theorem isOrientedRegluing_lens (hs : IsTwoSidedSplitting (lower : Set CliffordRegluing.S3)ᶜ (↑upper)ᶜ)
    (ψ : ↥((lower : Set CliffordRegluing.S3)ᶜ ∩ (↑upper)ᶜ) ≃ₜ ↥((lower : Set CliffordRegluing.S3)ᶜ ∩ (↑upper)ᶜ))
    (hψ : ∀ (y : ↥((lower : Set CliffordRegluing.S3)ᶜ ∩ (↑upper)ᶜ)) (z w : Circle),
      (y : CliffordRegluing.S3) = bicollar ((z, w), 0) → (ψ y : CliffordRegluing.S3) = bicollar ((z ^ 4 * w, z⁻¹), 0)) :
    IsOrientedRegluing (Manifold.sphereOrientation 3) (lower : Set CliffordRegluing.S3)ᶜ (↑upper)ᶜ ψ
      (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have hw : ∀ x : CliffordRegluing.S3, x ∉ lower → wCoord x.1 ≠ 0 := fun x h => coord₂_ne_zero_of_notMem_lower h
  have hz : ∀ x : CliffordRegluing.S3, x ∉ upper → zCoord x.1 ≠ 0 := fun x h => coord₁_ne_zero_of_notMem_upper h
  have hglue : ∀ x : ↥((lower : Set CliffordRegluing.S3)ᶜ ∩ (↑upper)ᶜ), lensMap x = sndMap (ψ x) := by
    intro x
    have hy : (x : CliffordRegluing.S3) ∈ bicollar '' (univ ×ˢ {0}) := by
      rw [image_bicollar_zero]
      exact fun h => h.elim x.2.1 x.2.2
    obtain ⟨⟨⟨a, b⟩, t⟩, ⟨-, ht⟩, hab⟩ := hy
    obtain rfl : t = 0 := ht
    have hr : 0 < √(weight 0) := Real.sqrt_pos.2 (weight_pos 0)
    have hzc : ∀ u v : Circle, zCoord (bicollar ((u, v), 0)).1 = (√(weight 0) : ℂ) * u := fun u v => by
      rw [show zCoord _ = coord₁ (bicollar ((u, v), 0)).1 from rfl, coord₁_bicollar,
        weight_zero_symm]
    have hwc : ∀ u v : Circle, wCoord (bicollar ((u, v), 0)).1 = (√(weight 0) : ℂ) * v := fun u v => by
      rw [show wCoord _ = coord₂ (bicollar ((u, v), 0)).1 from rfl, coord₂_bicollar]
    have hph : ∀ u : Circle, UnknotSurgery.phase ((√(weight 0) : ℂ) * u) = u := fun u => by
      rw [UnknotSurgery.phase_real_mul hr, phase_of_norm_eq_one u.norm_coe]
    set β : Circle := rootBranch 1 (wCoord (x : CliffordRegluing.S3).1) with hβ'
    have hβ : (β : ℂ) ^ 4 = b := by
      rw [hβ', rootBranch_pow 1 (hw _ x.2.1), ← hab, hwc, hph]
    rw [sndMap_eq (hz _ (ψ x).2.2) (β := a * β) (by
      rw [hψ x a b hab.symm, hzc, hph, Circle.coe_mul, mul_pow, hβ]
      simp), lensMap]
    refine congrArg _ (Subtype.ext (ext_coords ?_ ?_))
    · rw [(coords_exchange _).1, coe_rootPt, coe_rootPt, zCoord_rootFun, wCoord_rootFun,
        (coords_exchange _).2, hψ x a b hab.symm, ← hβ', ← hab, hzc, hzc, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, Circle.coe_mul]
      push_cast
      ring
    · rw [(coords_exchange _).2, coe_rootPt, coe_rootPt, zCoord_rootFun, wCoord_rootFun,
        (coords_exchange _).1, hψ x a b hab.symm, ← hβ', ← hab, hwc, hwc, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, Circle.coe_mul, Circle.coe_inv]
      have ha := a.coe_ne_zero
      field_simp
  refine ⟨hs, ψ.isHomeomorph, lensMap, sndMap, ?_, ?_, ?_, ?_, hglue,
    fun x hx => ⟨contMDiffAt_sndMap (hz _ (interior_subset (s := (upper : Set CliffordRegluing.S3)ᶜ) hx)),
      preservesAt_sndMap (hz _ (interior_subset (s := (upper : Set CliffordRegluing.S3)ᶜ) hx))⟩,
    fun x hx => ⟨contMDiffAt_lensMap (hw _ (interior_subset (s := (lower : Set CliffordRegluing.S3)ᶜ) hx)),
      preservesAt_lensMap (hw _ (interior_subset (s := (lower : Set CliffordRegluing.S3)ᶜ) hx))⟩⟩
  · have : CompactSpace ↥((lower : Set CliffordRegluing.S3)ᶜ) :=
      isCompact_iff_compactSpace.1 lower.2.isClosed_compl.isCompact
    refine (continuous_iff_continuousAt.2 fun x : ↥((lower : Set CliffordRegluing.S3)ᶜ) =>
      (contMDiffAt_lensMap (hw _ x.2)).continuousAt.comp
        continuous_subtype_val.continuousAt).isClosedEmbedding fun x y h => ?_
    have h' := injective_lensMap (a₁ := ⟨x, (UnknotSurgery.mem_complement_greatCircle _).2 (hw _ x.2)⟩)
      (a₂ := ⟨y, (UnknotSurgery.mem_complement_greatCircle _).2 (hw _ y.2)⟩) h
    exact Subtype.ext (congrArg (fun u : greatCircle.complement => (u : CliffordRegluing.S3)) h')
  · have : CompactSpace ↥((upper : Set CliffordRegluing.S3)ᶜ) :=
      isCompact_iff_compactSpace.1 upper.2.isClosed_compl.isCompact
    refine (continuous_iff_continuousAt.2 fun x : ↥((upper : Set CliffordRegluing.S3)ᶜ) =>
      (contMDiffAt_sndMap (hz _ x.2)).continuousAt.comp
        continuous_subtype_val.continuousAt).isClosedEmbedding fun x y h => ?_
    have h' : lensMap (exchange x) = lensMap (exchange y) := by
      have := sphereCover_exchange h
      rwa [exchange_exchange, exchange_exchange] at this
    have hm : ∀ u : ↥((upper : Set CliffordRegluing.S3)ᶜ), exchange u ∈ greatCircle.complement := fun u =>
      (UnknotSurgery.mem_complement_greatCircle _).2 (by
        rw [(coords_exchange _).2]; exact hz _ u.2)
    exact Subtype.ext (exchange.injective (congrArg Subtype.val
      (injective_lensMap (a₁ := ⟨_, hm x⟩) (a₂ := ⟨_, hm y⟩) h')))
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := surjective_sphereCover q
    have hcov : ∀ y : greatCircle.complement, (y : CliffordRegluing.S3) ∉ lower → (coverSelf y : CliffordRegluing.S3) ∉ lower := by
      intro y hy
      rw [(notMem_iff _).2] at hy ⊢
      rwa [zCoord_coverSelf, wCoord_coverSelf, norm_mul, norm_mul, norm_inv, norm_pow,
        UnknotSurgery.norm_phase (UnknotSurgery.wCoord_ne_zero y), inv_one, one_pow, mul_one,
        mul_one]
    by_cases hx : x ∈ lower
    · have hxu : exchange x ∉ lower :=
        (exchange_notMem_lower_iff x).2 fun h => disjoint_lower_upper.le_bot ⟨hx, h⟩
      let y : greatCircle.complement :=
        ⟨exchange x, (UnknotSurgery.mem_complement_greatCircle _).2 (hw _ hxu)⟩
      refine Or.inr ⟨exchange (coverSelf y : CliffordRegluing.S3), ?_, ?_⟩
      · refine (exchange_notMem_lower_iff _).1 ?_
        rw [exchange_exchange]
        exact hcov y hxu
      · rw [sndMap_exchange_coverSelf]
        simp [y, exchange_exchange]
    · let y : greatCircle.complement := ⟨x, (UnknotSurgery.mem_complement_greatCircle _).2 (hw _ hx)⟩
      exact Or.inl ⟨_, hcov y hx, lensMap_coverSelf y⟩
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
      refine ⟨a, ⟨ha, (notMem_iff a).1.2 ?_⟩, rfl⟩
      obtain ⟨e1, e2⟩ := norm_coord_eq hab
      rw [(norm_coord_rootPt _ _).1, (coords_exchange _).1, (norm_coord_rootPt _ _).2,
        (coords_exchange _).2] at e1
      rw [(norm_coord_rootPt _ _).2, (coords_exchange _).2, (norm_coord_rootPt _ _).1,
        (coords_exchange _).1] at e2
      linarith [(notMem_iff b).1.1 hb]
    · obtain ⟨a, ha, rfl⟩ := hq
      exact ⟨⟨a, ha.1, rfl⟩, ψ ⟨a, ha⟩, (ψ ⟨a, ha⟩).2.2, (hglue ⟨a, ha⟩).symm⟩

/-- The projection of the sphere of `ℂ²` to the quotient by the fourth roots of unity. -/
theorem mk_lens_eq_iff (x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphereCover Quaternion.quarterSubgroup (complexCoordinates x) =
        sphereCover Quaternion.quarterSubgroup (complexCoordinates y) ↔
      LensSpace.mk 4 1 x = LensSpace.mk 4 1 y := by
  have hI : ((Circle.exp (2 * Real.pi / (4 : ℕ)) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    rw [show 2 * (Real.pi : ℂ) / 4 * Complex.I = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hz : ∀ u, zCoord (complexCoordinates u).1 = (u : EuclideanSpace ℂ (Fin 2)) 0 := fun u => by
    apply Complex.ext <;> simp [zCoord, complexCoordinates]
  have hw : ∀ u, wCoord (complexCoordinates u).1 = (u : EuclideanSpace ℂ (Fin 2)) 1 := fun u => by
    apply Complex.ext <;> simp [wCoord, complexCoordinates]
  rw [LensSpace.mk_eq_mk_iff]
  generalize Circle.exp (2 * Real.pi / (4 : ℕ)) = ζ at hI ⊢
  constructor
  · intro h
    rcases sphereCover_quarterSubgroup_eq_iff.1 h with e | e | e | e
    · refine ⟨0, ?_, ?_⟩ <;> simp [← hz, ← hw, e]
    · refine ⟨1, ?_, ?_⟩ <;>
        simp [← hz, ← hw, e, hI, coe_sphereMulLeftI, zCoord_coordMulLeftI, wCoord_coordMulLeftI]
    · refine ⟨2, ?_, ?_⟩ <;>
        simp [← hz, ← hw, e, hI, coe_neg_sphere, zCoord_neg, wCoord_neg, zpow_ofNat, pow_two]
    · refine ⟨3, ?_, ?_⟩ <;>
        simp [← hz, ← hw, e, hI, coe_neg_sphere, coe_sphereMulLeftI, zCoord_neg, wCoord_neg,
          zCoord_coordMulLeftI, wCoord_coordMulLeftI, zpow_ofNat, pow_succ]
  · rintro ⟨k, h0, h1⟩
    rw [one_mul] at h1
    have h4 : ∀ u : Circle, (u : ℂ) = Complex.I → u ^ k = u ^ (k % 4) := fun u hu => by
      have : u ^ (4 : ℤ) = 1 := Circle.ext (by simp [zpow_ofNat, hu, Complex.I_pow_four])
      conv_lhs => rw [← Int.mul_ediv_add_emod k 4, zpow_add, zpow_mul, this, one_zpow, one_mul]
    rw [h4 _ hI, ← hz, ← hz] at h0
    rw [h4 _ hI, ← hw, ← hw] at h1
    refine sphereCover_quarterSubgroup_eq_iff.2 ?_
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk with e | e | e | e <;> rw [e] at h0 h1
    · exact Or.inl (Subtype.ext (ext_coords (by simpa using h0) (by simpa using h1)))
    · refine Or.inr (Or.inl (Subtype.ext (ext_coords ?_ ?_))) <;>
        simp [coe_sphereMulLeftI, zCoord_coordMulLeftI, wCoord_coordMulLeftI, h0, h1, hI]
    · refine Or.inr (Or.inr (Or.inl (Subtype.ext (ext_coords ?_ ?_)))) <;>
        simp [coe_neg_sphere, zCoord_neg, wCoord_neg, h0, h1, hI, zpow_ofNat, pow_two]
    · refine Or.inr (Or.inr (Or.inr (Subtype.ext (ext_coords ?_ ?_)))) <;>
        simp [coe_neg_sphere, coe_sphereMulLeftI, zCoord_neg, wCoord_neg, zCoord_coordMulLeftI,
          wCoord_coordMulLeftI, h0, h1, hI, zpow_ofNat, pow_succ]

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Manifold3.finrank_real_complexPlane_eq_three_add_one

/-- The orbit space of the fourth roots of unity, oriented by the sphere, is the oriented lens
space `L(4, 1)`. -/
theorem isOrientedLensSpace_quarter :
    IsOrientedLensSpace 4 1 (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  refine ⟨by norm_num, sphereCover Quaternion.quarterSubgroup, ⟨?_, ?_, fun x y => mk_lens_eq_iff x y⟩,
    preserves_sphereCover Quaternion.quarterSubgroup⟩
  · rw [show (complexCoordinates : _ → CliffordRegluing.S3) = coordSphere from funext fun _ => Subtype.ext rfl]
    intro u
    exact IsLocalDiffeomorphAt.comp (𝓡 3) _ (coordSphere.isLocalDiffeomorph u)
      (IsLocalDiffeomorphAt.comp (𝓡 3) _
        (unitSphereDiffeomorph.symm.isLocalDiffeomorph _)
        (IsLocalDiffeomorph.of_le (SphereQuotient.isLocalDiffeomorph_mk Quaternion.quarterSubgroup)
          le_top _))
  · rw [show (complexCoordinates : _ → CliffordRegluing.S3) = coordSphere from funext fun _ => Subtype.ext rfl]
    exact surjective_sphereCover.comp coordSphere.surjective

end FurtherTheory.CliffordLens

end
