/-
The polynomial of a product of coloured open diagrams for a structure tensor.
-/
import Canon.Lemmas.Jacobi.SO3PolynomialProduct
import Canon.Lemmas.Jacobi.TensorColours.Polynomial

/-!
# The weight system of a structure tensor on products of open diagrams

The polynomial of a disjoint union of coloured open diagrams is the product of the polynomials
and that of a strut is the scalar product of the vectors of its two colours.

## Main results

* `Jacobi.tensorPolynomial_mul`, `Jacobi.tensorPolynomial_one`
* `Jacobi.tensorPolynomial_colouredStrut`
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial TangleDiagram SmallDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {p : ℕ}
  {f : ι → ι → ι → K} (hf : IsStructureTensor f)

/-- The polynomial of a product is the product of the polynomials. -/
theorem tensorPolynomial_mul (a b : TangleSpace K (colourKinds p)) :
    tensorPolynomial K p hf (a * b) = tensorPolynomial K p hf a * tensorPolynomial K p hf b := by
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
      rw [colouredOpenAlgebra.of_mul_of, tensorPolynomial_of, tensorPolynomial_of,
        tensorPolynomial_of, sum_mul_sum, ← sum_product']
      refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow D.L E.L ι) _ _ fun c => ?_
      have h : (D.stack E).graph.stateSum f c =
          D.graph.stateSum f (c ∘ Sum.inl) * E.graph.stateSum f (c ∘ Sum.inr) := by
        rw [← Diagram.stateSum_sum, Sum.elim_comp_inl_inr]
        rfl
      rw [h, smul_mul_smul_comm]
      refine congrArg _ ((Fintype.prod_sum_type
        (fun l : D.L ⊕ E.L => (X ((D.stack E).site l, c l) :
          MvPolynomial (Colour p × ι) K))).trans ?_)
      simp only [site_stack_inl, site_stack_inr]
      rfl

/-- The polynomial of a strut is the scalar product of the vectors of its colours. -/
theorem tensorPolynomial_colouredStrut (x y : Colour p) :
    tensorPolynomial K p hf (colouredStrut K x y) = ∑ a, X (x, a) * X (y, a) := by
  classical
  have h0 : (strandChord x y).site (0 : Fin 2) = x := (strandChord x y).site_eq_of_mem
    (List.mem_append_left _ (by rw [if_pos rfl]; exact List.mem_cons_self))
  have h1 : (strandChord x y).site (1 : Fin 2) = y := (strandChord x y).site_eq_of_mem
    (List.mem_append_right _ (by rw [if_pos rfl]; exact List.mem_cons_self))
  have hs : ∀ c : Fin 2 → ι, chordGraph.stateSum f c = if c 0 = c 1 then 1 else 0 := fun c => by
    rw [Diagram.stateSum_eq_sum_comp f chordGraph c (fun _ => (0 : Fin 1)) (by decide) (by decide)]
    have hsum : ∀ (F : (Fin 1 → ι) → K), ∑ k, F k = ∑ a, F fun _ => a := fun F =>
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun k =>
        congrArg F (funext fun i => by rw [Subsingleton.elim i default]; rfl)
    rw [hsum]
    simp only [Fin.forall_fin_two, Diagram.vertexProd, Fintype.prod_empty]
    split_ifs with h
    · rw [sum_eq_single (c 0) (fun a _ ha => if_neg fun hh => ha hh.1)
        (by simp), if_pos ⟨rfl, h⟩]
    · exact sum_eq_zero fun a _ => if_neg fun hh => h (hh.1.symm.trans hh.2)
  rw [colouredStrut, tensorPolynomial_of]
  refine (Fintype.sum_equiv (piFinTwoEquiv fun _ => ι) _ (fun q : ι × ι =>
    if q.1 = q.2 then X (x, q.1) * X (y, q.2) else 0) fun c => ?_).trans ?_
  · show chordGraph.stateSum f c • ∏ l : Fin 2, X ((strandChord x y).site l, c l) = _
    rw [hs, Fin.prod_univ_two, h0, h1]
    simp
  · simp [Fintype.sum_prod_type]

/-- The polynomial of the unit. -/
theorem tensorPolynomial_one :
    tensorPolynomial K p hf (1 : TangleSpace K (colourKinds p)) = 1 := by
  classical
  rw [colouredOpenAlgebra.one_def, tensorPolynomial_of]
  have hL : IsEmpty (TangleDiagram.empty (Colour p)).L := inferInstanceAs (IsEmpty Empty)
  have hV : IsEmpty (TangleDiagram.empty (Colour p)).V := inferInstanceAs (IsEmpty Empty)
  rw [Fintype.sum_unique]
  simp only [Diagram.stateSum, Fintype.sum_unique, Diagram.vertexProd]
  rw [if_pos ⟨fun x => congrArg _ (Subsingleton.elim _ _), fun l => isEmptyElim l⟩,
    Fintype.prod_empty, Fintype.prod_empty, one_smul]

/-- The polynomial of a power. -/
theorem tensorPolynomial_pow (z : TangleSpace K (colourKinds p)) (i : ℕ) :
    tensorPolynomial K p hf (z ^ i) = tensorPolynomial K p hf z ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, tensorPolynomial_one]
  | succ i ih => rw [pow_succ, pow_succ, tensorPolynomial_mul, ih]

end Jacobi

end
