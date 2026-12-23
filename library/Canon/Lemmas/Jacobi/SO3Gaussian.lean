/-
The weight system of the cross product on formal Gaussian integrals.
-/
import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Algebra.WickPairing
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Jacobi.StateSumGlue
import Canon.Lemmas.Jacobi.TreeIso

/-!
# The weight system of the cross product and gluing through struts

A diagram coloured by `p` variables gives a polynomial in `p` vectors of three coordinates: the
state sum of the alternating tensor times, for every leg, the coordinate of the vector of its
colour. Gluing the legs of a diagram without strut components through struts weighted by a
matrix becomes the Wick pairing of the polynomial, with the matrix tensored with the scalar
product.

## Main definitions

* `Jacobi.so3Polynomial K p`
* `Jacobi.scalarExtension A`

## Main results

* `Jacobi.epsilonWeight_strutPairing`
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial TangleDiagram

variable (K : Type*) [Field K] (p : ℕ)

/-- The factor of a colour: the product of the coordinates of its vector at the legs of that
colour. -/
def coordinateProd (s : Colour p) (l : List (Fin 3)) : MvPolynomial (Colour p × Fin 3) K :=
  (l.map fun a => X (s, a)).prod

/-- The factor of a colour does not depend on the order of its legs. -/
theorem coordinateProd_perm {K : Type*} [Field K] {p : ℕ} (s : Colour p) {l l' : List (Fin 3)}
    (h : l.Perm l') : coordinateProd K p s l = coordinateProd K p s l' :=
  (h.map _).prod_eq

/-- The polynomial in the coordinates of `p` vectors given by the weight system of the
alternating tensor on diagrams coloured by `p` variables. -/
def so3Polynomial : TangleSpace K (colourKinds p) →ₗ[K] MvPolynomial (Colour p × Fin 3) K :=
  TangleSpace.lift (so3Sum (coordinateProd K p))
    (fun _ _ h => so3Sum_iso (κ := colourKinds p) (coordinateProd K p)
      (fun s l l' hl => coordinateProd_perm s (show List.Perm l l' from hl)) h)
    (fun D v _ _ hij => so3Sum_swapSlots _ D v hij)
    (fun D _ _ hD hvw => so3Sum_ihx _ D hD hvw)
    (fun _ _ _ _ _ _ _ hs _ => by
      rcases hs with hs | hs <;> exact absurd hs (by simp [colourKinds]))
    (fun _ _ _ hs _ => absurd hs (by simp [colourKinds]))

/-- A matrix on the colours tensored with the scalar product of three coordinates. -/
def scalarExtension (A : Matrix (Colour p) (Colour p) K) (a b : Colour p × Fin 3) : K :=
  if a.2 = b.2 then A a.1 b.1 else 0

variable {K p}

/-- The product of the factors of the colours is the product over the legs. -/
theorem prod_coordinateProd (D : TangleDiagram (Colour p)) (c : D.L → Fin 3) :
    ∏ s, coordinateProd K p s ((D.legs s).map c) = ∏ l, X (D.site l, c l) := by
  classical
  rw [← Finset.prod_fiberwise univ D.site]
  refine prod_congr rfl fun s _ => ?_
  have hs : (univ.filter fun l => D.site l = s) = (D.legs s).toFinset := by
    ext l
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun h => h ▸ D.mem_legs_site l, fun h => D.site_eq_of_mem h⟩
  rw [hs, List.prod_toFinset _ (D.legs_nodup s), coordinateProd, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
  simp [D.site_eq_of_mem hl]

/-- The polynomial of the class of a diagram, as a combination of products of coordinates. -/
theorem so3Polynomial_of (D : TangleDiagram (Colour p)) :
    so3Polynomial K p (TangleSpace.of K (colourKinds p) D) =
      ∑ c : D.L → Fin 3, D.graph.stateSum (epsilon K) c • ∏ l, X (D.site l, c l) := by
  rw [so3Polynomial, TangleSpace.lift_of, so3Sum]
  refine sum_congr rfl fun c _ => ?_
  rw [prod_coordinateProd, smul_eq_C_mul, ← Diagram.stateSum_ringHom]
  congr 2

variable [CharZero K]

/-- The weight system of the alternating tensor carries the gluing of a diagram without strut
components through struts to the Wick pairing of its polynomial. -/
theorem epsilonWeight_strutPairing (A : Matrix (Colour p) (Colour p) K)
    {z : TangleSpace K (colourKinds p)} (hz : z ∈ strutFreePart K p) :
    Space.epsilonWeight K Empty.elim (strutPairing A z) =
      wickPairing (scalarExtension K p A) (so3Polynomial K p z) := by
  classical
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [strutPairing, TangleSpace.lift_of, so3Polynomial_of, map_sum, glueThroughStruts]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, LinearMap.comp_apply,
      wickPairing_prod_X, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    have hglue : Space.epsilonWeight K Empty.elim
        (joinEnds (Fintype.card D.L / 2) (Space.relabelLegs K e.symm (D.graph.cls K))) =
      ∑ c : D.L → Fin 3, if ∀ j, c (e (j, false)) = c (e (j, true)) then
        D.graph.stateSum (epsilon K) c else 0 := by
      have hlegs : (D.graph.relabelLegs e.symm).LegsOnVertices := fun l => by
        obtain ⟨q, hq⟩ := hD (e l)
        exact ⟨q, by simp [Diagram.relabelLegs, Diagram.legEquiv, hq]⟩
      rw [Space.relabelLegs_cls, joinEnds, LinearMap.comp_apply, Space.contract_cls,
        Diagram.glueLoops_eq_zero _ hlegs, pow_zero, one_smul, Space.relabelLegs_cls,
        Space.epsilonWeight, Space.weight_cls, Diagram.stateSum_relabelLegs,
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
    rw [show ∏ j, scalarExtension K p A (D.site (e (j, false)), c (e (j, false)))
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
