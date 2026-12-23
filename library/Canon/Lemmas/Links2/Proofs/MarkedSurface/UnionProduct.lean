/-
The product of classes of diagrams given by unions is the product of the skein algebra.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.StateSum

/-!
# Products of classes of diagrams

The proofs multiply the isotopy classes of two irreducible diagrams on a marked surface by taking
the state sum of a union in general position.  Officially the classes of diagrams are multiplied in
the skein algebra.

## Main results

* `Published2.Links.MarkedSurface.classValue_classUnion`: the products of two classes agree.
* `Published2.Links.MarkedSurface.classValue_unionProduct`: so do the products of combinations.
-/

open Canon.MarkedSurface (ClassModule ClassicalSkeinAlgebra CurveDiagram classUnion unionProduct)
open MarkedSurface (SkeinAlgebra)

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface}

/-- **The products of classes agree**: for any two irreducible diagrams `A` and `B` on a marked
surface, the combination of diagrams that the proofs take as the product of their isotopy classes
has the product of the official classes of `A` and `B` as its class. -/
theorem classValue_classUnion {A B : CurveDiagram S} (hA : A.IsIrreducible)
    (hB : B.IsIrreducible) :
    classValue S (classUnion (Quot.mk _ A) (Quot.mk _ B)) =
      SkeinAlgebra.mk _ A.image * SkeinAlgebra.mk _ B.image := by
  obtain ⟨B', hBB, -, h⟩ := CurveDiagram.exists_isotopic_isInGeneralPosition A hB.1
  rw [Quot.sound hBB, Canon.MarkedSurface.classUnion_mk hA (hB.of_isIsotopic hBB) h,
    classValue_value, ← skeinHom_mk, ← skeinHom_mk, ← skeinHom_mk,
    ClassicalSkeinAlgebra.mk_eq_of_isIsotopic hBB, ← map_mul,
    ClassicalSkeinAlgebra.mk_mul_mk_of_isUnion h.isUnion]

/-- **The products of combinations agree**: the product by unions of two combinations of irreducible
diagrams on a marked surface has the product of their official classes as its class. -/
theorem classValue_unionProduct {x y : ClassModule S} (hx : x ∈ irreducibleSpan S)
    (hy : y ∈ irreducibleSpan S) :
    classValue S (unionProduct x y) = classValue S x * classValue S y := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨A, hA, rfl⟩ := hx
    obtain ⟨B, hB, rfl⟩ := hy
    rw [Canon.MarkedSurface.unionProduct_single, classValue_classUnion hA hB, classValue_single,
      classValue_single, one_smul, one_smul]
  | zero_left y hy => simp
  | zero_right x hx => simp
  | add_left x y z hx hy hz h h' =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, h, h', add_mul]
  | add_right x y z hx hy hz h h' => rw [map_add, map_add, map_add, h, h', mul_add]
  | smul_left r x y hx hy h =>
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, h, smul_mul_assoc]
  | smul_right r x y hx hy h => rw [map_smul, map_smul, map_smul, h, mul_smul_comm]

end Published2.Links.MarkedSurface
