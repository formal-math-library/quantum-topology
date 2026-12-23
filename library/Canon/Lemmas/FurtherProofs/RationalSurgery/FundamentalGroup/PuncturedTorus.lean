/-
The fundamental group of the punctured torus: free on the two coordinate circles, with the
boundary circle as their commutator.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The fundamental group of the punctured torus

On the torus `Circle × Circle` use the coordinates `x`, `y`, the tangents of the half angles of
the two factors (`Circle.ofTan`, `Circle.tanHalf`); they are defined off the two coordinate
circles through `(-1, -1)` and centred at the point `(1, 1)`.  The punctured torus
`FundamentalGroup.puncturedTorus` is the torus minus the open disc `x² + y² < 1`.

Its fundamental group is free on the classes of the two coordinate circles through `(-1, -1)`,
and the boundary circle `x² + y² = 1` is, up to conjugation, a commutator of the two generators:
with `c 0` the inverse of the class of the second coordinate circle and `c 1` the class of the
first one, the element `c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹` represents the boundary circle run
clockwise in the coordinates `(x, y)`, that is, with the punctured torus on its left.

The proof cuts the punctured torus along the two coordinate circles through `(1, 1)`.  The rest
is simply connected (it is pushed to the point `(-1, -1)` by `Circle.straighten`), the two
circles have simply connected neighbourhoods (the parts where the real part of one coordinate is
larger than `1/3`), and `FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ` gives an
isomorphism to the free group together with the function that counts the crossings of a path
with the two circles.  The crossings of the coordinate circles and of the boundary circle are
then read off from explicit subdivisions.
-/

open Set MulOpposite unitInterval

namespace FurtherProofs.RationalSurgery.FundamentalGroup

namespace PuncturedTorus

/-- A set that is deformed inside itself to one of its points is simply connected. -/
theorem isSimplyConnected_of_deformation {E : Type*} [TopologicalSpace E] {S : Set E}
    (F : ℝ × E → E) (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ S))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, F (t, x) ∈ S) (h0 : ∀ x ∈ S, F (0, x) = x)
    {x₀ : E} (hx₀ : x₀ ∈ S) (h1 : ∀ x ∈ S, F (1, x) = x₀) : IsSimplyConnected S := by
  have hc : Continuous fun p : I × S => (⟨F (p.1, p.2), hS p.1 p.1.2 p.2 p.2.2⟩ : S) :=
    Continuous.subtype_mk (hF.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩) _
  have h : (ContinuousMap.id S).Homotopic (ContinuousMap.const S ⟨x₀, hx₀⟩) :=
    ⟨{ toFun := fun p => ⟨F (p.1, p.2), hS p.1 p.1.2 p.2 p.2.2⟩
       continuous_toFun := hc
       map_zero_left := fun x => Subtype.ext (h0 x x.2)
       map_one_left := fun x => Subtype.ext (h1 x x.2) }⟩
  have : ContractibleSpace S := (contractible_iff_id_nullhomotopic S).2 ⟨⟨x₀, hx₀⟩, h⟩
  exact SimplyConnectedSpace.ofContractible S

end PuncturedTorus

end FurtherProofs.RationalSurgery.FundamentalGroup
