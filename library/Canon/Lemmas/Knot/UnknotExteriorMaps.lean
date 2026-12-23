/-
Maps from the exterior of the unknot to the circle.
-/
import Canon.Lemmas.Kirby.UnknotSurgeryGroup
import Canon.Lemmas.Knot.EssentialDiscLongitude
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.CircleDegree

/-!
# Maps from the exterior of the unknot to the circle

Let `T` be a tube of the great circle of the 3-sphere.  Its exterior is a deformation retract of
the complement of the great circle, which deforms onto a circle by the angle of the last two
coordinates.  Hence the classes of maps from the exterior to the circle, modulo the maps with a
continuous logarithm, are the integer multiples of the class of that angle.

For a zero-framed tube the angle does not wind along the longitude of the boundary torus and
winds once, in one of the two directions, along the meridian.  So a map from the exterior to the
circle is detected by its degree along any curve of the boundary torus that winds around the
meridian.

## Main definitions and results

* `Bruschlinsky.cls_eq_degree_zsmul_cls`: on a space that deforms onto a circle, the class of
  a map to the circle is a multiple of the class of the projection to that circle.
* `Knot.SphereTube.exteriorTorus`: the angular coordinates of the boundary torus of a tube of the
  great circle, as a map into the exterior.
* `Knot.SphereTube.exteriorHomotopyEquivCircle`: the exterior of a tube of the great circle is
  homotopy equivalent to the circle, by the angle of the last two coordinates.
* `Knot.SphereTube.exists_map_degree_ne_zero`: for a zero-framed tube there is a map from the
  exterior to the circle of non-zero degree along every curve of the boundary torus that winds
  around the meridian.
* `Knot.SphereTube.exists_lift_of_degree_eq_zero`: for a zero-framed tube, a map from the
  exterior to the circle of degree zero along one such curve has a continuous logarithm.
-/

open scoped Manifold ContDiff
open Set Metric Topology

namespace Bruschlinsky

variable {Y : Type*} [TopologicalSpace Y]

/-- The class of a self-map of the circle is its degree times the class of the identity. -/
theorem cls_eq_degree_zsmul_cls_id (u : C(Circle, Circle)) :
    cls u = Circle.degree u • cls (ContinuousMap.id Circle) := by
  apply degree_id_injective
  rw [map_zsmul, degree_cls, degree_cls, ContinuousMap.comp_id, ContinuousMap.comp_id,
    Circle.degree_id, smul_eq_mul, mul_one]

/-- Let a space deform onto a circle: there are maps `p` to the circle and `s` from the circle
such that `s ∘ p` is homotopic to the identity.  Then the class of every map `u` to the circle is
the class of `p` multiplied by the degree of `u ∘ s`. -/
theorem cls_eq_degree_zsmul_cls {p : C(Y, Circle)} {s : C(Circle, Y)}
    (h : (s.comp p).Homotopic (ContinuousMap.id Y)) (u : C(Y, Circle)) :
    cls u = Circle.degree (u.comp s) • cls p := by
  have h1 : cls u = pullback p (pullback s (cls u)) := by
    rw [← pullback_comp, pullback_eq_of_homotopic h, pullback_id]
  rw [h1, pullback_cls, cls_eq_degree_zsmul_cls_id, map_zsmul, pullback_cls,
    ContinuousMap.id_comp]

end Bruschlinsky

namespace Knot.SphereTube

/-- The angular coordinates of the boundary torus, as a map into the exterior. -/
noncomputable def exteriorTorus (T : Tube greatCircle) : C(Circle × Circle, ↥T.exterior) :=
  (⟨Subtype.val, continuous_subtype_val⟩ :
    C(↥(TopManifold.boundary 3 ↥T.exterior), ↥T.exterior)).comp T.boundaryCoord

/-- The exterior of a tube of the great circle is homotopy equivalent to the circle: the
complement of the great circle retracts by a deformation onto the exterior, and deforms onto a
circle by the angle of the last two coordinates. -/
noncomputable def exteriorHomotopyEquivCircle (T : Tube greatCircle) :
    ContinuousMap.HomotopyEquiv ↥T.exterior Circle :=
  (T.exteriorHomotopyEquiv.trans
    (Sphere3.complHomeomorph carrier_greatCircle).toHomotopyEquiv).trans
      Sphere3.greatCircleComplHomotopyEquiv

/-- For a zero-framed tube of the great circle, the angle of the last two coordinates has
non-zero degree along every curve of the boundary torus that winds around the meridian. -/
theorem degree_exteriorHomotopyEquivCircle_ne_zero (T : Tube greatCircle) (hT : T.IsZeroFramed)
    (γ : C(Circle, Circle × Circle)) (hγ : Circle.degree (ContinuousMap.snd.comp γ) ≠ 0) :
    Circle.degree
      (((exteriorHomotopyEquivCircle T).toFun.comp (exteriorTorus T)).comp γ) ≠ 0 := by
  obtain ⟨ψ, q, hq, h⟩ := exists_torus_lift_linking T
  rw [(isZeroFramed_iff_sphereLinkingNumber_eq_zero T).1 hT] at h
  let E : C(Circle, Circle) := Circle.exp.comp (ψ.comp γ)
  have hE : Circle.degree E = 0 :=
    Bruschlinsky.isNull_iff_degree_eq_zero.1 ⟨ψ.comp γ, fun _ => rfl⟩
  have heq : ((exteriorHomotopyEquivCircle T).toFun.comp (exteriorTorus T)).comp γ =
      ⟨fun z => (ContinuousMap.snd.comp γ) z ^ q * E z ^ (1 : ℤ),
        ((continuous_zpow q).comp (ContinuousMap.snd.comp γ).continuous).mul
          ((continuous_zpow 1).comp E.continuous)⟩ := by
    ext z : 1
    have h1 := h (γ z).1 (γ z).2
    rw [zpow_zero, one_mul] at h1
    change _ = (γ z).2 ^ q * Circle.exp (ψ (γ z)) ^ (1 : ℤ)
    rw [zpow_one]
    exact h1.symm
  rw [heq, Circle.degree_zpow_mul_zpow, hE, mul_zero, add_zero]
  rcases hq with rfl | rfl
  · simpa using hγ
  · simpa using hγ

/-- For a zero-framed tube of the great circle there is a map from the exterior to the circle
whose degree along every curve of the boundary torus that winds around the meridian is not
zero. -/
theorem exists_map_degree_ne_zero (T : Tube greatCircle) (hT : T.IsZeroFramed) :
    ∃ g : C(↥T.exterior, Circle), ∀ γ : C(Circle, Circle × Circle),
      Circle.degree (ContinuousMap.snd.comp γ) ≠ 0 →
        Circle.degree ((g.comp (exteriorTorus T)).comp γ) ≠ 0 :=
  ⟨(exteriorHomotopyEquivCircle T).toFun, degree_exteriorHomotopyEquivCircle_ne_zero T hT⟩

/-- For a zero-framed tube of the great circle, a map from the exterior to the circle whose
degree along some curve of the boundary torus that winds around the meridian is zero has a
continuous logarithm. -/
theorem exists_lift_of_degree_eq_zero (T : Tube greatCircle) (hT : T.IsZeroFramed)
    (f : C(↥T.exterior, Circle)) (γ : C(Circle, Circle × Circle))
    (hγ : Circle.degree (ContinuousMap.snd.comp γ) ≠ 0)
    (hf : Circle.degree ((f.comp (exteriorTorus T)).comp γ) = 0) :
    ∃ F : C(↥T.exterior, ℝ), ∀ y, f y = Circle.exp (F y) := by
  have hn := Bruschlinsky.cls_eq_degree_zsmul_cls (exteriorHomotopyEquivCircle T).left_inv f
  have h1 := congrArg (Bruschlinsky.degree ((exteriorTorus T).comp γ)) hn
  rw [map_zsmul, Bruschlinsky.degree_cls, Bruschlinsky.degree_cls, ← ContinuousMap.comp_assoc,
    ← ContinuousMap.comp_assoc, hf, smul_eq_mul] at h1
  have hn0 := (mul_eq_zero.1 h1.symm).resolve_right
    (degree_exteriorHomotopyEquivCircle_ne_zero T hT γ hγ)
  rw [hn0, zero_zsmul] at hn
  exact Bruschlinsky.cls_eq_zero_iff.1 hn

end Knot.SphereTube
