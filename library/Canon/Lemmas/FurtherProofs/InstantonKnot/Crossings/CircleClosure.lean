/-
Closed 3-manifolds made of the exterior of a link and a manifold with a free circle action.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# Circle closures of links

The exterior of a link is closed up by `F × S¹`, where `F` is a connected surface with one boundary
circle for each component and the circles `{x} × S¹` over the boundary are meridians.  The product
is recorded by the rotation of its circles, so a band attached to `F` needs no coordinates on `F`.

## Main definitions

* `InstantonKnot.IsFreeCircleAction act P`: a smooth free action of the circle on a part of a
  manifold.
* `InstantonKnot.IsCircleClosure o T A incl act`: the closed manifold `A` is the exterior of a link,
  closed up along the tube `T`, by the inclusion `incl` and the action `act`.
* `InstantonKnot.Marked.Closes A L`: the closed manifold `A` is a circle closure of the link `L` of
  the 3-sphere.
* `InstantonKnot.Marked.IsProduct A`: the circle acts freely on all of `A`.
* `InstantonKnot.Marked.betti A`: the first Betti number.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The circle acts smoothly and freely on the part `P` of a manifold. -/
structure IsFreeCircleAction {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (act : Circle → Y → Y) (P : Set Y) : Prop where
  mapsTo : ∀ c, MapsTo (act c) P P
  one : ∀ y ∈ P, act 1 y = y
  mul : ∀ b c, ∀ y ∈ P, act (b * c) y = act b (act c y)
  free : ∀ c, ∀ y ∈ P, act c y = y → c = 1
  contMDiffOn : ContMDiffOn ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ (fun p : Circle × Y => act p.1 p.2)
    (univ ×ˢ P)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The closed manifold `A` is the exterior of the link `L`, with respect to the tube `T`, closed up
by a manifold on which the circle acts freely, the orbits near `L` being the meridians.  The surface
of `A` is a torus of orbits, which does not separate that manifold, and the grading surface meets
every meridian once. -/
structure IsCircleClosure (o : Manifold.Orientation (𝓡 3) M) (T : Tube L) (A : Marked)
    (incl : M → A.Y) (act : Circle → A.Y → A.Y) : Prop where
  injOn : InjOn incl L.carrierᶜ
  isLocalDiffeomorphAt : ∀ x ∉ L.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ incl x
  preservesAt : ∀ x ∉ L.carrier, o.PreservesAt A.orientation incl x
  isFreeCircleAction : IsFreeCircleAction act (incl '' T.exterior)ᶜ
  isConnected_diff : IsConnected ((incl '' T.exterior)ᶜ \ {y | A.surface y = 1})
  act_incl : ∀ (c : Circle) j t (w : ℂ), w ≠ 0 → ‖w‖ < 1 →
    act c (incl (T j (t, w))) = incl (T j (t, c * w))
  surface_incl : ∀ x ∈ T.exterior, A.surface (incl x) = -1
  surface_act : ∀ c, ∀ y ∈ (incl '' T.exterior)ᶜ, A.surface (act c y) = A.surface y
  isConnected_surface : IsConnected {y | A.surface y = 1}
  genus : A.genus = 1
  grading_incl : ∀ j, SameClassOn univ (fun c : Circle => (c : ℂ))
    fun c => A.grading (incl (T j (0, c / 2)))

/-- The part that closes up the exterior is connected. -/
theorem IsCircleClosure.isConnected {o : Manifold.Orientation (𝓡 3) M} {T : Tube L} {A : Marked}
    {incl : M → A.Y} {act : Circle → A.Y → A.Y} (h : IsCircleClosure o T A incl act) :
    IsConnected (incl '' T.exterior)ᶜ := by
  refine h.isConnected_diff.subset_closure sdiff_subset fun y hy => ?_
  by_cases h1 : A.surface y = 1
  swap
  · exact subset_closure ⟨hy, h1⟩
  refine mem_closure_iff_frequently.2 fun h2 => A.regular_surface y h1 ?_
  have h3 : ∀ᶠ z in 𝓝 y, A.surface z ≠ -1 :=
    A.contMDiff_surface.continuous.continuousAt.eventually_ne (by rw [h1]; norm_num)
  have h4 : A.surface =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [h2, h3] with z hz hz'
    by_contra hne
    refine hz ⟨?_, hne⟩
    rintro ⟨x, hx, rfl⟩
    exact hz' (h.surface_incl x hx)
  ext v
  unfold Manifold.angularForm
  rw [h4.mfderiv_eq, mfderiv_const]
  show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (A.surface y) * (0 : ℂ)).im = 0
  simp

/-- The closed manifold `A` is a circle closure of the link `L` of the 3-sphere. -/
def Marked.Closes (A : Marked)
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (T : Tube L) (incl : _ → A.Y) (act : Circle → A.Y → A.Y),
    T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      IsCircleClosure (Manifold.sphereOrientation 3) T A incl act

/-- The closed manifold `A` is the product of a surface and the circle, recorded by the rotation of
the circles.  The surface of `A` is a torus of circles, and the grading surface meets every circle
once. -/
def Marked.IsProduct (A : Marked) : Prop :=
  ∃ act : Circle → A.Y → A.Y, IsFreeCircleAction act univ ∧ ConnectedSpace A.Y ∧
    (∀ c y, A.surface (act c y) = A.surface y) ∧ IsConnected {y | A.surface y = 1} ∧ A.genus = 1 ∧
    ∀ y, SameClassOn univ (fun c : Circle => A.grading y * c) fun c => A.grading (act c y)

/-- The first Betti number. -/
def Marked.betti (A : Marked) : ℕ := Module.finrank ℤ (integralH1 A.Y)

end FurtherProofs.InstantonKnot
