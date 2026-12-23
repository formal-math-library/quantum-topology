import Canon.Lemmas.Jacobi.FullOpenAlgebra
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Jacobi.Algebra

/-!
# Open diagrams with a leg on every component among all open diagrams

The space `Jacobi.OpenSpace` of the open Jacobi diagrams in which every connected component has
a leg maps to the space `Jacobi.FullOpenSpace` of all open Jacobi diagrams: a diagram goes to
the class of its graph. The map respects the product, the disjoint union, and the degree.

## Main definitions

* `Jacobi.FullOpenSpace.ofOpen k`: the linear map `Jacobi.OpenSpace k → Jacobi.FullOpenSpace k`.
* `Jacobi.FullOpenSpace.ofOpenAlgHom k`: the same map as a homomorphism of algebras.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open TangleSpace

variable (k : Type*) [CommRing k]

/-- The map from the space of the open diagrams with a leg on every component to the space of
all open diagrams: the class of a diagram goes to the class of its graph. -/
def ofOpen : OpenSpace k →ₗ[k] FullOpenSpace k :=
  TangleSpace.lift (fun D => cls k D.graph)
    (fun D E h => by
      obtain ⟨f, g, hg, -⟩ := h
      rw [hg, cls_map])
    (fun D v i j hij => cls_swap_slots D.graph v hij)
    (fun D v w hD hvw => cls_ihx D.graph hvw hD)
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp))
    (fun _ _ _ hs _ => absurd hs (by simp))

variable {k}

@[simp]
theorem ofOpen_of (D : TangleDiagram Unit) :
    ofOpen k (TangleSpace.of k _ D) = cls k D.graph :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- A diagram of degree `d` goes to a combination of graphs of degree `d`. -/
theorem ofOpen_mem_degreePart {d : ℕ} {x : OpenSpace k}
    (hx : x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    ofOpen k x ∈ degreePart k d := by
  refine Submodule.span_induction (p := fun x _ => ofOpen k x ∈ degreePart k d) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    rw [ofOpen_of]
    refine cls_mem_degreePart ?_ _
    obtain ⟨r, hr⟩ := D.even_card_halfEdge
    unfold TangleDiagram.degree at hD
    omega
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

variable [Invertible (2 : k)]

/-- The empty diagram goes to the empty graph. -/
theorem ofOpen_one : ofOpen k 1 = 1 := by
  have hV : IsEmpty (TangleDiagram.empty Unit).V := inferInstanceAs (IsEmpty Empty)
  have hL : IsEmpty (TangleDiagram.empty Unit).L := inferInstanceAs (IsEmpty Empty)
  rw [OpenSpace.one_def, ofOpen_of,
    cls_eq_of _ (Equiv.equivOfIsEmpty (TangleDiagram.empty Unit).V (Fin 0))
      (Equiv.equivOfIsEmpty (TangleDiagram.empty Unit).L (Fin 0)), one_def]
  exact congrArg _ (Diagram.eq_of_isEmpty _ _)

/-- The disjoint union of two diagrams goes to the disjoint union of their graphs. -/
theorem ofOpen_mul (x y : OpenSpace k) : ofOpen k (x * y) = ofOpen k x * ofOpen k y := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, hy, mul_smul_comm]
    | hof E =>
      rw [OpenSpace.of_mul_of, ofOpen_of, ofOpen_of, ofOpen_of, cls_mul_cls]
      rfl

variable (k)

/-- The map from the algebra of the open diagrams with a leg on every component to the algebra of
all open diagrams, as a homomorphism of algebras. -/
def ofOpenAlgHom : OpenSpace k →ₐ[k] FullOpenSpace k :=
  AlgHom.ofLinearMap (ofOpen k) ofOpen_one ofOpen_mul

@[simp]
theorem ofOpenAlgHom_apply (x : OpenSpace k) : ofOpenAlgHom k x = ofOpen k x :=
  rfl

end FullOpenSpace

end Jacobi

end
