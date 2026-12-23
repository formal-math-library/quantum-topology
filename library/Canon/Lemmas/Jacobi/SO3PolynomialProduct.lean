/-
The polynomial of a product of coloured open diagrams.
-/
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.SO3Gaussian
import Canon.Lemmas.Jacobi.StateSumValues

/-!
# The weight system of the cross product on products of open diagrams

The polynomial of a disjoint union of coloured open diagrams is the product of the polynomials,
that of a strut is the scalar product of the vectors of its two colours, and a diagram of degree
`d` has a polynomial of degree at most `2 d`.

## Main results

* `Jacobi.so3Polynomial_mul`
* `Jacobi.so3Polynomial_colouredStrut`
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial TangleDiagram SmallDiagram

variable {K : Type*} [Field K] {p : ℕ}

/-- The site of a leg of the first diagram in a disjoint union. -/
theorem site_stack_inl (D E : TangleDiagram (Colour p)) (l : D.L) :
    (D.stack E).site (Sum.inl l) = D.site l :=
  (D.stack E).site_eq_of_mem
    (List.mem_append_left _ (List.mem_map.2 ⟨l, D.mem_legs_site l, rfl⟩))

/-- The site of a leg of the second diagram in a disjoint union. -/
theorem site_stack_inr (D E : TangleDiagram (Colour p)) (l : E.L) :
    (D.stack E).site (Sum.inr l) = E.site l :=
  (D.stack E).site_eq_of_mem
    (List.mem_append_right _ (List.mem_map.2 ⟨l, E.mem_legs_site l, rfl⟩))

/-- The polynomial of a product is the product of the polynomials. -/
theorem so3Polynomial_mul (a b : TangleSpace K (colourKinds p)) :
    so3Polynomial K p (a * b) = so3Polynomial K p a * so3Polynomial K p b := by
  classical
  induction a using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd a a' ha ha' => rw [add_mul, map_add, map_add, add_mul, ha, ha']
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ha]
  | hof D =>
    induction b using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hadd b b' hb hb' => rw [mul_add, map_add, map_add, mul_add, hb, hb']
    | hsmul r b hb => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hb]
    | hof E =>
      rw [colouredOpenAlgebra.of_mul_of, so3Polynomial_of, so3Polynomial_of, so3Polynomial_of,
        sum_mul_sum, ← sum_product']
      refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow D.L E.L (Fin 3)) _ _ fun c => ?_
      have h : (D.stack E).graph.stateSum (epsilon K) c =
          D.graph.stateSum (epsilon K) (c ∘ Sum.inl) *
            E.graph.stateSum (epsilon K) (c ∘ Sum.inr) := by
        rw [← Diagram.stateSum_sum, Sum.elim_comp_inl_inr]
        rfl
      rw [h, smul_mul_smul_comm]
      refine congrArg _ ((Fintype.prod_sum_type
        (fun l : D.L ⊕ E.L => (X ((D.stack E).site l, c l) :
          MvPolynomial (Colour p × Fin 3) K))).trans
          ?_)
      simp only [site_stack_inl, site_stack_inr]
      rfl

/-- The polynomial of a strut is the scalar product of the vectors of its colours. -/
theorem so3Polynomial_colouredStrut (x y : Colour p) :
    so3Polynomial K p (colouredStrut K x y) = ∑ a, X (x, a) * X (y, a) := by
  classical
  have h0 : (strandChord x y).site (0 : Fin 2) = x := (strandChord x y).site_eq_of_mem
    (List.mem_append_left _ (by rw [if_pos rfl]; exact List.mem_cons_self))
  have h1 : (strandChord x y).site (1 : Fin 2) = y := (strandChord x y).site_eq_of_mem
    (List.mem_append_right _ (by rw [if_pos rfl]; exact List.mem_cons_self))
  have hs : ∀ c : Fin 2 → Fin 3,
      chordGraph.stateSum (epsilon K) c = if c 0 = c 1 then 1 else 0 := fun c => by
    rw [Diagram.stateSum_eq_sum_comp (epsilon K) chordGraph c (fun _ => (0 : Fin 1))
      (by decide) (by decide)]
    simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun, Fin.sum_univ_three]
    simp [Fin.forall_fin_two, Diagram.vertexProd]
    generalize c 0 = u, c 1 = v
    fin_cases u <;> fin_cases v <;> simp
  rw [colouredStrut, so3Polynomial_of]
  refine (Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 3) _ (fun q : Fin 3 × Fin 3 =>
    if q.1 = q.2 then X (x, q.1) * X (y, q.2) else 0) fun c => ?_).trans ?_
  · show chordGraph.stateSum (epsilon K) c • ∏ l : Fin 2, X ((strandChord x y).site l, c l) = _
    rw [hs, Fin.prod_univ_two, h0, h1]
    simp
  · simp [Fintype.sum_prod_type]

/-- The polynomial of the unit. -/
theorem so3Polynomial_one :
    so3Polynomial K p (1 : TangleSpace K (colourKinds p)) = 1 := by
  classical
  rw [colouredOpenAlgebra.one_def, so3Polynomial_of]
  have hL : IsEmpty (TangleDiagram.empty (Colour p)).L := inferInstanceAs (IsEmpty Empty)
  have hV : IsEmpty (TangleDiagram.empty (Colour p)).V := inferInstanceAs (IsEmpty Empty)
  rw [Fintype.sum_unique]
  simp only [Diagram.stateSum, Fintype.sum_unique, Diagram.vertexProd]
  rw [if_pos ⟨fun x => congrArg _ (Subsingleton.elim _ _), fun l => isEmptyElim l⟩,
    Fintype.prod_empty, Fintype.prod_empty, one_smul]

end Jacobi

end
