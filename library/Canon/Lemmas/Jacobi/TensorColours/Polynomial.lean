/-
The weight system of a structure tensor on formal Gaussian integrals.
-/
import Canon.Lemmas.Jacobi.SO3Gaussian
import Canon.Lemmas.Jacobi.TensorColours.Basic

/-!
# The polynomial of a coloured diagram for a structure tensor

A diagram coloured by `p` variables gives a polynomial in `p` vectors: the state sum of the
tensor times, for every leg, the coordinate of the vector of its colour.  Gluing the legs of a
diagram without strut components through struts weighted by a matrix becomes the Wick pairing of
the polynomial, with the matrix tensored with the identity of the coordinates.

## Main definitions

* `Jacobi.tensorPolynomial K p hf`
* `Jacobi.formExtension A`

## Main results

* `Jacobi.weight_strutPairing`
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial TangleDiagram

/-- The image of a structure tensor under a ring homomorphism is a structure tensor. -/
theorem IsStructureTensor.map {ι : Type*} [Fintype ι] {R T : Type*} [CommRing R] [CommRing T]
    {f : ι → ι → ι → R} (hf : IsStructureTensor f) (φ : R →+* T) :
    IsStructureTensor fun a b c => φ (f a b c) where
  swap12 a b c := by rw [hf.swap12, map_neg]
  swap23 a b c := by rw [hf.swap23, map_neg]
  jacobi a b c d := by simp only [← map_mul, ← map_sum, ← map_add, hf.jacobi a b c d]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Type*) [Field K] (p : ℕ)

/-- The factor of a colour: the product of the coordinates of its vector at the legs of that
colour. -/
def indexProd (s : Colour p) (l : List ι) : MvPolynomial (Colour p × ι) K :=
  (l.map fun a => X (s, a)).prod

omit [Fintype ι] [DecidableEq ι] in
/-- The factor of a colour does not depend on the order of its legs. -/
theorem indexProd_perm {K : Type*} [Field K] {p : ℕ} (s : Colour p) {l l' : List ι}
    (h : l.Perm l') : indexProd K p s l = indexProd K p s l' :=
  (h.map _).prod_eq

/-- The polynomial in the coordinates of `p` vectors given by the weight system of the
structure tensor on diagrams coloured by `p` variables. -/
def tensorPolynomial {f : ι → ι → ι → K} (hf : IsStructureTensor f) :
    TangleSpace K (colourKinds p) →ₗ[K] MvPolynomial (Colour p × ι) K :=
  TangleSpace.lift (tensorSum (fun a b c => C (f a b c)) (indexProd K p))
    (fun _ _ h => tensorSum_iso (κ := colourKinds p) _ (indexProd K p)
      (fun s l l' hl => indexProd_perm s (show List.Perm l l' from hl)) h)
    (fun D v _ _ hij => tensorSum_swapSlots (hf.map C) _ D v hij)
    (fun D _ _ hD hvw => tensorSum_ihx (hf.map C) _ D hD hvw)
    (fun _ _ _ _ _ _ _ hs _ => by
      rcases hs with hs | hs <;> exact absurd hs (by simp [colourKinds]))
    (fun _ _ _ hs _ => absurd hs (by simp [colourKinds]))

/-- A matrix on the colours tensored with the scalar product of the coordinates. -/
def formExtension (A : Matrix (Colour p) (Colour p) K) (a b : Colour p × ι) : K :=
  if a.2 = b.2 then A a.1 b.1 else 0

variable {K p} {f : ι → ι → ι → K} (hf : IsStructureTensor f)

omit [Fintype ι] [DecidableEq ι] in
/-- The product of the factors of the colours is the product over the legs. -/
theorem prod_indexProd (D : TangleDiagram (Colour p)) (c : D.L → ι) :
    ∏ s, indexProd K p s ((D.legs s).map c) = ∏ l, X (D.site l, c l) := by
  classical
  rw [← Finset.prod_fiberwise univ D.site]
  refine prod_congr rfl fun s _ => ?_
  have hs : (univ.filter fun l => D.site l = s) = (D.legs s).toFinset := by
    ext l
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun h => h ▸ D.mem_legs_site l, fun h => D.site_eq_of_mem h⟩
  rw [hs, List.prod_toFinset _ (D.legs_nodup s), indexProd, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
  simp [D.site_eq_of_mem hl]

/-- The polynomial of the class of a diagram, as a combination of products of coordinates. -/
theorem tensorPolynomial_of (D : TangleDiagram (Colour p)) :
    tensorPolynomial K p hf (TangleSpace.of K (colourKinds p) D) =
      ∑ c : D.L → ι, D.graph.stateSum f c • ∏ l, X (D.site l, c l) := by
  rw [tensorPolynomial, TangleSpace.lift_of, tensorSum]
  refine sum_congr rfl fun c _ => ?_
  rw [prod_indexProd, smul_eq_C_mul, ← Diagram.stateSum_ringHom]

variable [CharZero K]

/-- The weight system of the structure tensor carries the gluing of a diagram without strut
components through struts to the Wick pairing of its polynomial. -/
theorem weight_strutPairing (A : Matrix (Colour p) (Colour p) K)
    {z : TangleSpace K (colourKinds p)} (hz : z ∈ strutFreePart K p) :
    Space.weight f hf.swap12 hf.swap23 hf.jacobi Empty.elim (strutPairing A z) =
      wickPairing (formExtension K p A) (tensorPolynomial K p hf z) := by
  classical
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [strutPairing, TangleSpace.lift_of, tensorPolynomial_of, map_sum, glueThroughStruts]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, LinearMap.comp_apply,
      wickPairing_prod_X, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    have hglue : Space.weight f hf.swap12 hf.swap23 hf.jacobi Empty.elim
        (joinEnds (Fintype.card D.L / 2) (Space.relabelLegs K e.symm (D.graph.cls K))) =
      ∑ c : D.L → ι, if ∀ j, c (e (j, false)) = c (e (j, true)) then
        D.graph.stateSum f c else 0 := by
      have hlegs : (D.graph.relabelLegs e.symm).LegsOnVertices := fun l => by
        obtain ⟨q, hq⟩ := hD (e l)
        exact ⟨q, by simp [Diagram.relabelLegs, Diagram.legEquiv, hq]⟩
      rw [Space.relabelLegs_cls, joinEnds, LinearMap.comp_apply, Space.contract_cls,
        Diagram.glueLoops_eq_zero _ hlegs, pow_zero, one_smul, Space.relabelLegs_cls,
        Space.weight_cls, Diagram.stateSum_relabelLegs,
        Diagram.stateSum_glue _ hlegs]
      refine (Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ fun c => ?_).symm
      rw [Diagram.stateSum_relabelLegs]
      refine if_congr ⟨fun h => ⟨fun ⟨j, b⟩ => ?_, fun l => isEmptyElim l⟩, fun h j => ?_⟩ ?_ rfl
      · cases b <;> simp [flipEnds, h j]
      · simpa [flipEnds] using h.1 (j, true)
      · congr 1
        funext l
        simp
    rw [hglue, mul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [show ∏ j, formExtension K p A (D.site (e (j, false)), c (e (j, false)))
        (D.site (e (j, true)), c (e (j, true))) =
      if ∀ j, c (e (j, false)) = c (e (j, true)) then
        ∏ j, A (D.site (e (j, false))) (D.site (e (j, true))) else 0 by
      split_ifs with h
      · exact prod_congr rfl fun j _ => if_pos (h j)
      · obtain ⟨j, hj⟩ := not_forall.1 h
        exact prod_eq_zero (mem_univ j) (if_neg hj)]
    split_ifs <;> ring


end Jacobi

end
