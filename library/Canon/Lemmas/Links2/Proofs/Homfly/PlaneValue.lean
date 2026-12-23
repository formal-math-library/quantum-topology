import Canon.Homfly.FramedPolynomial
import Canon.Lemmas.Homfly.PlaneValue.Equiv
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.Satellite.AnnulusTubeUnique

/-!
# The value of a framed link in the plane is the framed Homfly polynomial

`Homfly.planeValue x v hz` is a linear form on the skein of every region of the plane.  On the skein
of the whole plane it is the one form that is the framed Homfly polynomial
`Homfly.IsFramedHomflyPolynomial`.  On the skein of a region it is this polynomial of the same link,
seen in three-space.

## Main results

* `Published2.Links.Homfly.isFramedHomflyPolynomial_iff`: the agreement on the plane.
* `Published2.Links.Homfly.planeValue_eq_apply_pushMap`: the agreement on every region.
-/

open Set Homfly

namespace Published2.Links.Homfly

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R} (hz : IsUnit z)

/-- **The value of framed links in the plane is the framed Homfly polynomial.**  For units `x`, `v`
and an invertible `z` of a commutative ring it is the only linear form on the skein of three-space
that is the framed Homfly polynomial. -/
theorem isFramedHomflyPolynomial_iff {X : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R} :
    IsFramedHomflyPolynomial x v z X ↔ X = planeValue x v hz := by
  constructor
  · rintro ⟨-, h⟩
    refine LinearMap.ext fun a => ?_
    conv_rhs => rw [← h a, map_smul, planeValue_empty, smul_eq_mul, mul_one]
  · rintro rfl
    obtain ⟨z', hz'⟩ := hz.exists_left_inv
    obtain ⟨H, hH, -⟩ := exists_planeEquiv_of_linearMap x v hz hz' (planeValue x v hz)
      (planeValue_mk x v hz)
    have h : ∀ a, H a = planeValue x v hz a := fun a => by
      induction a using ClosedSkein.induction_mk with
      | zero => rw [map_zero, map_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | smul r L => rw [map_smul, map_smul, hH, planeValue_mk]
    refine ⟨planeValue_empty x v hz, fun a => H.injective ?_⟩
    rw [map_smul, h, h, planeValue_empty, smul_eq_mul, mul_one]

/-- The inclusion of the region over a subset of the plane into three-space is an embedding. -/
theorem isEmbeddingFamily_inclusion (F : Set ℂ) :
    IsEmbeddingFamily (fun _ => F) univ fun _ : Fin 1 => id :=
  ⟨fun _ => contDiffOn_id, fun _ p _ => preservesAt_euclidean_of_det_pos (by
    simp [fderiv_id, ContinuousLinearMap.det]),
    fun i j _ _ _ _ e => ⟨Subsingleton.elim i j, e⟩, fun _ _ _ => by simp [thickening]⟩

/-- **The value on the skein of a region is the framed Homfly polynomial of the same links, seen in
three-space**, for every subset of the plane. -/
theorem planeValue_eq_apply_pushMap {X : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R}
    (hX : IsFramedHomflyPolynomial x v z X) {F : Set ℂ} (a : ClosedSkein F x v z) :
    planeValue x v hz a =
      X (ClosedSkein.pushMap (isEmbeddingFamily_inclusion F) x v z fun _ => a) := by
  obtain rfl := (isFramedHomflyPolynomial_iff x v hz).1 hX
  let P := (MultilinearMap.ofSubsingleton R (ClosedSkein F x v z) _ (0 : Fin 1)).symm
    (ClosedSkein.pushMap (isEmbeddingFamily_inclusion F) x v z)
  show _ = planeValue x v hz (P a)
  induction a using ClosedSkein.induction_mk with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r L =>
    simp only [map_smul]
    refine congrArg (r • ·) ?_
    show _ = planeValue x v hz (ClosedSkein.pushMap _ x v z fun _ => ClosedSkein.mk x v z L)
    have hL : IsSurfaceTangle univ ∅ ∅ L.1 := by
      obtain ⟨h1, h2, h3, h4, h5, -, -, h⟩ := L.2
      exact ⟨h1, h2, h3, h4, h5, fun i t _ => by simp [thickening],
        fun j t => by simp [thickening], h⟩
    rw [ClosedSkein.pushMap_mk, planeValue_mk, planeValue_mk]
    refine Eq.trans (b := planeInvariant x v hz ⟨L.1, hL⟩) rfl
      (planeInvariant_eq_of_isotopic x v hz (AnnulusLoop.isotopic_of_points_eq _ _ ?_))
    refine Eq.trans ?_ ((isEmbeddingFamily_inclusion F).points_pushUnion fun _ => L.2).symm
    have hid : pushPoints (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = id := by
      funext q
      simp [pushPoints]
    rw [iUnion_const, hid, image_id]

end Published2.Links.Homfly
