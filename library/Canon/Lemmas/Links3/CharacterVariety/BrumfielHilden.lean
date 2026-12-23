import Canon.Skein.CharacterVariety.TraceRing

/-!
# The algebra of Brumfiel and Hilden

In the quotient `Skein.BrumfielHilden R G` of the group algebra `R[G]` the elements `h + h⁻¹` are
central, and their products are sums of two such elements.
-/

namespace Skein.BrumfielHilden

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- The elements `h + h⁻¹` commute with the elements of the group. -/
theorem of_mul_add_inv (g h : G) :
    of R G g * (of R G h + of R G h⁻¹) = (of R G h + of R G h⁻¹) * of R G g := by
  have key := RingQuot.mkAlgHom_rel R (s := brumfielHildenRel R G) ⟨g, h, rfl, rfl⟩
  rw [map_mul, map_mul, map_add] at key
  exact key

/-- The neutral element gives the number two. -/
theorem one_add_inv : of R G 1 + of R G 1⁻¹ = 2 := by
  rw [inv_one, map_one, one_add_one_eq_two]

/-- The elements `g + g⁻¹` commute with each other. -/
theorem add_inv_mul_comm (g h : G) : (of R G g + of R G g⁻¹) * (of R G h + of R G h⁻¹) =
    (of R G h + of R G h⁻¹) * (of R G g + of R G g⁻¹) := by
  rw [add_mul, of_mul_add_inv, of_mul_add_inv, ← mul_add]

/-- The product of `g + g⁻¹` and `h + h⁻¹`. -/
theorem add_inv_mul_add_inv (g h : G) :
    (of R G g + of R G g⁻¹) * (of R G h + of R G h⁻¹) =
      of R G (g * h) + of R G (g * h)⁻¹ + (of R G (g * h⁻¹) + of R G (g * h⁻¹)⁻¹) := by
  rw [add_mul, of_mul_add_inv R g⁻¹ h, mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
  abel

end Skein.BrumfielHilden
