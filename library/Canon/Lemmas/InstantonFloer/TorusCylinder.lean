/-
The cylinder over the flat three-torus and the products of the segment with its circles.
-/
import Canon.Lemmas.InstantonFloer.CylinderSurface
import Canon.Lemmas.InstantonFloer.TorusAxis
import Canon.Lemmas.InstantonFloer.TorusCylinderData
import Canon.Lemmas.Manifold.FlatTorusCentredChart

/-!
# The cylinder over the flat three-torus

* `InstantonFloer.TorusAxis.isSmoothSubmanifold_range_circle_zero`: the coordinate circles in the
  first direction are smooth submanifolds of codimension two.
* `InstantonFloer.TorusAxis.cylinder`: the cylinder `[0, 1] × ℝ³ / ℤ³` as an oriented cobordism
  from the torus to itself, and `InstantonFloer.TorusAxis.cylinderDiffeomorph`, its
  diffeomorphism onto the product manifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusAxis

open InstantonFloer.OrientedCylinder

/-- The points of the flat three-torus whose second and third coordinates are those of `a` form
a smooth submanifold of codimension two: a circle, cut out by two coordinates in suitable
charts. -/
theorem isSmoothSubmanifold_setOf (a : EuclideanSpace ℝ (Fin 3)) :
    IsSmoothSubmanifold (𝓡 3) {q : FlatTorus 3 | q 1 = (a 1 : AddCircle (1 : ℝ)) ∧
      q 2 = (a 2 : AddCircle (1 : ℝ))} := by
  refine ⟨?_, fun q hq => ?_⟩
  · exact (isClosed_eq (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 1)
      continuous_const).inter
      (isClosed_eq (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 2)
        continuous_const)
  · obtain ⟨φ, hφ, hqφ, hφq⟩ := FlatTorus.exists_centredChart q
    refine ⟨φ, hφ, hqφ, fun y hy => ?_⟩
    have h1 := hφq y hy 1
    have h2 := hφq y hy 2
    rw [hq.1] at h1
    rw [hq.2] at h2
    change y 1 = _ ∧ y 2 = _ ↔ _
    rw [h1, h2]
    simp [Fin.forall_fin_succ]

/-- The coordinate circles of the flat three-torus in the first direction are smooth
submanifolds of codimension two. -/
theorem isSmoothSubmanifold_range_circle_zero (a : EuclideanSpace ℝ (Fin 3)) :
    IsSmoothSubmanifold (𝓡 3) (range (circle 0 a)) := by
  rw [range_circle_zero]
  exact isSmoothSubmanifold_setOf a

/-- The cylinder `[0, 1] × ℝ³ / ℤ³`, as an oriented cobordism from the flat three-torus to
itself. -/
def cylinder : OrientedCobordism 3 orientation orientation :=
  orientedCylinder closedManifold orientation

/-- The points of the cylinder over the flat three-torus are the points of
`[0, 1] × ℝ³ / ℤ³`. -/
theorem cylinder_W : cylinder.W = Space 3 (FlatTorus 3) :=
  rfl

/-- The incoming end of the cylinder over the flat three-torus is its slice at the level `0`. -/
theorem cylinder_incl_inl (y : FlatTorus 3) :
    cylinder.incl (Sum.inl y) = (ofProd (⊥, y) : Space 3 (FlatTorus 3)) :=
  InstantonFloer.cylinder_incl_inl closedManifold y

/-- The outgoing end of the cylinder over the flat three-torus is its slice at the
level `1`. -/
theorem cylinder_incl_inr (y : FlatTorus 3) :
    cylinder.incl (Sum.inr y) = (ofProd (⊤, y) : Space 3 (FlatTorus 3)) :=
  InstantonFloer.cylinder_incl_inr closedManifold y

/-- The identity map from the cylinder over the flat three-torus to the product manifold
`ℝ³ / ℤ³ × [0, 1]`, as a diffeomorphism. -/
def cylinderDiffeomorph :
    cylinder.W ≃ₘ⟮𝓡∂ (3 + 1), (𝓡 3).prod (𝓡∂ 1)⟯ FlatTorus 3 × Icc (0 : ℝ) 1 :=
  BordismB.cylinderDiffeomorphSwap closedManifold

/-- The diffeomorphism of the cylinder over the flat three-torus onto the product manifold
sends the point `(t, y)` to `(y, t)`. -/
theorem cylinderDiffeomorph_apply (p : Space 3 (FlatTorus 3)) :
    cylinderDiffeomorph p = ((toProd p).2, (toProd p).1) :=
  rfl

/-- The cylinder over the flat three-torus is a cylinder cobordism. -/
theorem isCylinder_cylinder : Cobordism.IsCylinder cylinder cylinderDiffeomorph :=
  isCylinder_orientedCylinder closedManifold orientation

/-- The product `[0, 1] × K` in the cylinder over the flat three-torus. -/
def cylinderOver (K : Set (FlatTorus 3)) : Set (Space 3 (FlatTorus 3)) :=
  OrientedCylinder.cylinderOver K

/-- A point `(t, y)` of the cylinder over the flat three-torus lies in `[0, 1] × K` exactly
when `y` lies in `K`. -/
theorem mem_cylinderOver {K : Set (FlatTorus 3)} {p : Space 3 (FlatTorus 3)} :
    p ∈ cylinderOver K ↔ (toProd p).2 ∈ K :=
  Iff.rfl

/-- The product of the segment with a smooth submanifold of codimension two of the flat
three-torus is a smooth submanifold of codimension two of the cylinder. -/
theorem isSmoothSubmanifold_cylinderOver {K : Set (FlatTorus 3)}
    (hK : IsSmoothSubmanifold (𝓡 3) K) : IsSmoothSubmanifold (𝓡∂ (3 + 1)) (cylinderOver K) :=
  OrientedCylinder.isSmoothSubmanifold_cylinderOver (by norm_num) hK

/-- The product `[0, 1] × K` meets the two ends of the cylinder over the flat three-torus in
the two copies of `K`. -/
theorem preimage_incl_cylinderOver (K : Set (FlatTorus 3)) :
    cylinder.incl ⁻¹' cylinderOver K = Sum.inl '' K ∪ Sum.inr '' K :=
  InstantonFloer.preimage_incl_cylinderOver closedManifold K

/-- The diffeomorphism of the cylinder over the flat three-torus onto the product manifold
carries the product `[0, 1] × K` onto `K × [0, 1]`. -/
theorem image_cylinderOver (K : Set (FlatTorus 3)) :
    cylinderDiffeomorph '' cylinderOver K = K ×ˢ (univ : Set (Icc (0 : ℝ) 1)) :=
  InstantonFloer.image_cylinderOver closedManifold K

end InstantonFloer.TorusAxis
