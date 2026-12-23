/-
Decorations of one facet multiply.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Composites
import Canon.Lemmas.FoamCategories.FoamCalculus.Congruence
import Canon.Lemmas.FoamCategories.Foam.Layers
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Decorations of one facet multiply

* `FoamCat.facetDecor_monomial`, `FoamCat.facetDecor_add`: a decoration is linear in the
  symmetric function.
* `FoamCat.facetDecor_one_strand_mul`: on a `1`-facet the decorations multiply.
* `FoamCat.facetDecor_mul`: modulo the relations, the decoration by a product is the vertical
  composite of the decorations.
-/

universe u

open PresentedBicategory MvPolynomial

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} (L : List ℕ) (a : ℕ) (R : List ℕ)

/-- The decoration by a multiple of a monomial. -/
theorem facetDecor_monomial (d : Fin a →₀ ℕ) (c : k) :
    facetDecor k L a R (monomial d c) =
      c • ((List.finRange a).map fun j => pieceCell k L (.dot a j) R ^ d j).prod := by
  classical
  rw [facetDecor, Finset.sum_subset (s₂ := {d}) support_monomial_subset (fun e _ he => by
    simp [notMem_support_iff.1 he])]
  simp

/-- The decoration by a sum is the sum of the decorations. -/
theorem facetDecor_add (P Q : MvPolynomial (Fin a) k) :
    facetDecor k L a R (P + Q) = facetDecor k L a R P + facetDecor k L a R Q := by
  classical
  have h : ∀ (S : MvPolynomial (Fin a) k) (s : Finset (Fin a →₀ ℕ)), S.support ⊆ s →
      facetDecor k L a R S = ∑ d ∈ s, S.coeff d •
        ((List.finRange a).map fun j => pieceCell k L (.dot a j) R ^ d j).prod := fun S s hs =>
    Finset.sum_subset hs fun e _ he => by simp [notMem_support_iff.1 he]
  rw [h P (P.support ∪ Q.support) Finset.subset_union_left,
    h Q (P.support ∪ Q.support) Finset.subset_union_right,
    h (P + Q) (P.support ∪ Q.support) support_add, ← Finset.sum_add_distrib]
  simp [add_smul]

/-- On a `1`-facet the decorations are the polynomials in the dot. -/
theorem facetDecor_one_strand_monomial (d : Fin 1 →₀ ℕ) (c : k) :
    facetDecor k L 1 R (monomial d c) = c • pieceCell k L (.dot 1 0) R ^ d 0 := by
  simp [facetDecor_monomial, List.finRange_succ]

/-- On a `1`-facet the decorations multiply before any relation is imposed. -/
theorem facetDecor_one_strand_mul (P Q : MvPolynomial (Fin 1) k) :
    facetDecor k L 1 R (P * Q) = facetDecor k L 1 R P * facetDecor k L 1 R Q := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial e c' =>
      rw [monomial_mul, facetDecor_one_strand_monomial, facetDecor_one_strand_monomial,
        facetDecor_one_strand_monomial, smul_mul_assoc, mul_smul_comm, smul_smul,
        Finsupp.add_apply, pow_add]
    | add Q Q' hQ hQ' => rw [mul_add, facetDecor_add, facetDecor_add, mul_add, hQ, hQ']
  | add P P' hP hP' => rw [add_mul, facetDecor_add, facetDecor_add, add_mul, hP, hP']

/-- Powers of one dot on a facet. -/
theorem dotPower_mem (j : Fin a) (p : ℕ) :
    pieceCell k L (.dot a j) R ^ p ∈ foamCells k n (some (eraseZeros (L ++ [a] ++ R))) [] [] := by
  induction p with
  | zero => rw [pow_zero]; exact one_mem_cells (k := k) _ _
  | succ p ih =>
    rw [pow_succ]
    exact mul_mem_cells ih (by
      simpa only [facetDecor_X] using facetDecor_mem (k := k) (n := n) L a R (X j))

/-- Stacks of dots on a facet. -/
theorem dotStack_mem (l : List (Fin a)) (d : Fin a → ℕ) :
    (l.map fun j => pieceCell k L (.dot a j) R ^ d j).prod ∈
      foamCells k n (some (eraseZeros (L ++ [a] ++ R))) [] [] := by
  induction l with
  | nil => simpa using one_mem_cells (k := k) _ _
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_mem_cells (dotPower_mem L a R j _) ih

/-- Two foams on identity webs commute. -/
theorem FoamEq.comm_of_endo {o : Option (List ℕ)} {p m : FoamCell k}
    (hp : p ∈ foamCells k n o [] []) (hm : m ∈ foamCells k n o [] []) :
    FoamEq k n o [] [] (p * m) (m * p) := by
  simpa [whisk_nil] using FoamEq.exchange hm rfl hp

/-- Stacks of dots multiply. -/
theorem dotStack_mul (l : List (Fin a)) (d e : Fin a → ℕ) :
    FoamEq k n (some (eraseZeros (L ++ [a] ++ R))) [] []
      (l.map fun j => pieceCell k L (.dot a j) R ^ (d j + e j)).prod
      ((l.map fun j => pieceCell k L (.dot a j) R ^ d j).prod *
        (l.map fun j => pieceCell k L (.dot a j) R ^ e j).prod) := by
  induction l with
  | nil => simp [FoamEq.refl]
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [pow_add]
    refine (FoamEq.mul_left (mul_mem_cells (dotPower_mem L a R j (d j))
      (dotPower_mem L a R j (e j))) ih).trans ?_
    simp only [mul_assoc]
    refine FoamEq.mul_left (dotPower_mem L a R j (d j)) ?_
    simp only [← mul_assoc]
    exact (FoamEq.comm_of_endo (dotPower_mem L a R j (e j)) (dotStack_mem L a R l d)).mul_right
      (dotStack_mem L a R l e)

/-- The decoration by a product is the composite of the decorations, modulo the relations. -/
theorem facetDecor_mul (P Q : MvPolynomial (Fin a) k) :
    FoamEq k n (some (eraseZeros (L ++ [a] ++ R))) [] []
      (facetDecor k L a R (P * Q)) (facetDecor k L a R P * facetDecor k L a R Q) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial e c' =>
      rw [monomial_mul, facetDecor_monomial, facetDecor_monomial, facetDecor_monomial,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      exact (by simpa using dotStack_mul (k := k) (n := n) L a R (List.finRange a) d e :
        FoamEq k n _ [] [] _ _).smul (c * c')
    | add Q Q' hQ hQ' =>
      rw [mul_add, facetDecor_add, facetDecor_add, mul_add]
      exact hQ.add hQ'
  | add P P' hP hP' =>
    rw [add_mul, facetDecor_add, facetDecor_add, add_mul]
    exact hP.add hP'

end FoamCat
