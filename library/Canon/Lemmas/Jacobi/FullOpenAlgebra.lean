import Canon.Jacobi.FullOpenAlgebra
import Canon.Lemmas.Jacobi.FullOpenExamples
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Diagrams in the completed algebra of open Jacobi diagrams

A graph with `2 * d` vertices is an element `Jacobi.FullOpenSpace.Completed.diagram` of degree
`d` of the completed algebra; the product of two such elements is the element of the disjoint
union, and the unit is the element of the empty graph. Multiplying by a strut adds one to the
number of struts, so no power of the strut vanishes.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

variable {R : Type*} [CommRing R]

theorem of_mul_of (n a n' b : ℕ) (D : Diagram (Fin n) (Fin a)) (E : Diagram (Fin n') (Fin b)) :
    of R n a D * of R n' b E = cls R (D.sum E) :=
  mulHom_of_of n a n' b D E

theorem of_mem_degreePart {n m d : ℕ} (h : n + m = 2 * d) (D : Diagram (Fin n) (Fin m)) :
    of R n m D ∈ degreePart R d :=
  Submodule.subset_span ⟨n, m, D, h, rfl⟩

theorem cls_mem_degreePart {V L : Type*} [Fintype V] [Fintype L] {d : ℕ}
    (h : Fintype.card V + Fintype.card L = 2 * d) (D : Diagram V L) :
    cls R D ∈ degreePart R d :=
  of_mem_degreePart h _

/-- Multiplying by a strut adds one strut. -/
theorem strutCoeff_mul_strut (j : ℕ) (x : FullOpenSpace R) :
    strutCoeff R (j + 1) (x * of R 0 2 OpenGraph.strut) = strutCoeff R j x := by
  induction x using induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [add_mul, map_add, hx, hy]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, hx]
  | hof n m D =>
    rw [of_mul_of, cls, strutCoeff_of, strutCoeff_of]
    simp only [Fintype.card_sum, Fintype.card_fin]
    refine if_congr ?_ rfl rfl
    omega

/-- The `j`-th power of the strut is made of `j` struts. -/
theorem strutCoeff_strut_pow (j : ℕ) : strutCoeff R j (of R 0 2 OpenGraph.strut ^ j) = 1 := by
  induction j with
  | zero => rw [pow_zero, one_def, strutCoeff_of, if_pos ⟨rfl, rfl⟩]
  | succ j ih => rw [pow_succ, strutCoeff_mul_strut, ih]

theorem strut_pow_mem_degreePart (d : ℕ) : of R 0 2 OpenGraph.strut ^ d ∈ degreePart R d := by
  have h := SetLike.pow_mem_graded d (of_mem_degreePart (R := R) (d := 1) rfl OpenGraph.strut)
  rwa [smul_eq_mul, mul_one] at h

namespace Completed

variable {V W L M : Type*} [Fintype V] [Fintype W] [Fintype L] [Fintype M]

variable (R) in
/-- A graph with `2 * d` vertices, as an element of the completed algebra of open diagrams: its
class, in degree `d`. -/
def diagram (D : Diagram V L) (d : ℕ) (h : Fintype.card V + Fintype.card L = 2 * d) :
    Completed R :=
  GradedCompletion.ofHomogeneous (degreePart R) d ⟨cls R D, cls_mem_degreePart h D⟩

theorem coe_diagram (D : Diagram V L) (d : ℕ) (h : Fintype.card V + Fintype.card L = 2 * d) :
    (diagram R D d h : PowerSeries (FullOpenSpace R)) = PowerSeries.monomial d (cls R D) :=
  rfl

/-- The product of two diagrams in the completed algebra is their disjoint union. -/
theorem diagram_mul_diagram (D : Diagram V L) (E : Diagram W M) (d e : ℕ)
    (h : Fintype.card V + Fintype.card L = 2 * d) (h' : Fintype.card W + Fintype.card M = 2 * e) :
    diagram R D d h * diagram R E e h' =
      diagram R (D.sum E) (d + e) (by rw [Fintype.card_sum, Fintype.card_sum]; omega) := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, coe_diagram, coe_diagram, coe_diagram, PowerSeries.monomial_mul_monomial,
    cls_mul_cls]

/-- The unit of the completed algebra is the empty diagram. -/
theorem one_eq_diagram :
    (1 : Completed R) = diagram R (Diagram.nil (Fin 0) (Fin 0)) 0 (by simp) := by
  refine Subtype.ext ?_
  rw [coe_diagram, cls_fin, ← one_def, PowerSeries.monomial_zero_eq_C_apply, map_one]
  rfl

end Completed

end FullOpenSpace

end Jacobi

end
