import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.Jacobi.GaussianParts.Recolour
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.Jacobi.Wheeling.LegGrading
import Canon.Lemmas.Jacobi.Wheeling.Locality
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Scaling a variable of integration

Multiplying every leg of one colour by a scalar `t` is a homomorphism of coloured open diagrams.
The formal Gaussian integral is unchanged when a colour changes its sign and the matrix is
conjugated by the same sign, as it is when a component of a link changes its orientation.

## Main definitions

* `Jacobi.colourScale`: the legs of one colour multiplied by a scalar.

## Main results

* `Jacobi.strutPairing_colourScale`: the pairing takes the scalar into the weights.
* `Jacobi.gaussianIntegral_colourScale_neg_one`: the integral does not see a change of sign.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram colouredOpenAlgebra

variable {k : Type*} [Field k] {p : ℕ}

/-- The homomorphism that multiplies a diagram by `t ^ n` for its `n` legs of the colour `s`. -/
def colourScale (s : Colour p) (t : k) :
    TangleSpace k (colourKinds p) →ₐ[k] TangleSpace k (colourKinds p) :=
  AlgHom.ofLinearMap (legScale k (colourKinds p) s (GaussianParts.colourKinds_eq p s) t)
    ((legScale_of k (GaussianParts.colourKinds_eq p s) t _).trans
      (by simp [numLegs, TangleDiagram.empty]; rfl))
    fun x y => by
      induction x using TangleSpace.induction_on with
      | h0 => simp
      | hof D =>
        induction y using TangleSpace.induction_on with
        | h0 => simp
        | hof E => rw [colouredOpenAlgebra.of_mul_of, legScale_of, legScale_of, legScale_of,
            smul_mul_smul_comm, colouredOpenAlgebra.of_mul_of, numLegs_stack, pow_add]
        | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
        | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
      | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
      | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- The value of `colourScale` on the class of a diagram. -/
theorem colourScale_of (s : Colour p) (t : k) (D : TangleDiagram (Colour p)) :
    colourScale s t (of k (colourKinds p) D) = t ^ D.numLegs s • of k (colourKinds p) D :=
  legScale_of k (GaussianParts.colourKinds_eq p s) t D

/-- Scaling a colour keeps the degree. -/
theorem colourScale_mem_degreePart (s : Colour p) (t : k) (d : ℕ)
    (x : TangleSpace k (colourKinds p)) (hx : x ∈ degreePart k (colourKinds p) d) :
    colourScale s t x ∈ degreePart k (colourKinds p) d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [colourScale_of]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The scalar of a leg: `t` at the colour `s`, `1` at the others. -/
abbrev colourFactor (s : Colour p) (t : k) (c : Colour p) : k := if c = s then t else 1

/-- The product of the scalars of all legs is the power of `t` for the legs of the colour `s`. -/
theorem prod_colourFactor_site (s : Colour p) (t : k) (D : TangleDiagram (Colour p)) :
    ∏ l, colourFactor s t (D.site l) = t ^ D.numLegs s := by
  have h : Finset.univ.filter (fun l => D.site l = s) = (D.legs s).toFinset := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨fun e => e ▸ D.mem_legs_site l, D.site_eq_of_mem⟩
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, h,
    List.toFinset_card_of_nodup (D.legs_nodup s), numLegs]

variable [CharZero k]

/-- **The pairing takes the scalar into the weights.** -/
theorem strutPairing_colourScale (A : Matrix (Colour p) (Colour p) k) (s : Colour p) (t : k)
    (x : TangleSpace k (colourKinds p)) :
    strutPairing A (colourScale s t x) =
      strutPairing
        (Matrix.diagonal (colourFactor s t) * A * Matrix.diagonal (colourFactor s t)) x := by
  refine LinearMap.congr_fun (f := (strutPairing A).comp (colourScale s t).toLinearMap)
    (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, colourScale_of, map_smul, strutPairing,
    TangleSpace.lift_of, strutPairing, TangleSpace.lift_of]
  simp only [glueThroughStruts, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Finset.smul_sum, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_smul]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [← prod_colourFactor_site s t D, ← Equiv.prod_comp e, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rw [mul_left_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by ring

/-- Scaling a colour takes the exponential of a quadratic to the one of the scaled matrix. -/
theorem map_colourScale_quadraticExp (A : Matrix (Colour p) (Colour p) k) (s : Colour p) (t : k) :
    GradedCompletion.map (colourScale s t) (colourScale_mem_degreePart s t) (quadraticExp A) =
      quadraticExp
        (Matrix.diagonal (colourFactor s t) * A * Matrix.diagonal (colourFactor s t)) := by
  rw [quadraticExp, GradedCompletion.map_exp, quadraticExp]
  congr 1
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs with hd
  · simp only [map_smul, map_sum, colouredStrut, colourScale_of, smul_smul,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [numLegs_strandChord, pow_add]
    simp only [colourFactor, eq_comm (a := s)]
    split_ifs <;> simp <;> ring
  · exact map_zero _

/-- **A change of sign of a variable does not change the formal Gaussian integral**, the matrix
being conjugated by the same sign. -/
theorem gaussianIntegral_colourScale_neg_one (Λ : Matrix (Colour p) (Colour p) k) (s : Colour p)
    (G : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) :
    gaussianIntegral
        (Matrix.diagonal (colourFactor s (-1)) * Λ * Matrix.diagonal (colourFactor s (-1)))
        (GradedCompletion.map (colourScale s (-1)) (colourScale_mem_degreePart s (-1)) G) =
      gaussianIntegral Λ G := by
  set D : Matrix (Colour p) (Colour p) k := Matrix.diagonal (colourFactor s (-1)) with hD
  have hDD : D * D = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext c
    by_cases hc : c = s <;> simp [colourFactor, hc]
  have hDi : D⁻¹ = D := Matrix.inv_eq_right_inv hDD
  have hinv : D * (D * Λ * D)⁻¹ * D = Λ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDi, ← mul_assoc, ← mul_assoc, hDD, one_mul,
      mul_assoc, hDD, mul_one]
  have hP : gaussianPerturbation (D * Λ * D)
      (GradedCompletion.map (colourScale s (-1)) (colourScale_mem_degreePart s (-1)) G) =
      GradedCompletion.map (colourScale s (-1)) (colourScale_mem_degreePart s (-1))
        (gaussianPerturbation Λ G) := by
    rw [gaussianPerturbation, gaussianPerturbation, map_mul, map_colourScale_quadraticExp, ← hD,
      mul_neg, neg_mul]
  refine GradedCompletion.ext fun n => ?_
  simp only [GradedCompletion.component_apply, gaussianIntegral, PowerSeries.coeff_mk, hP]
  refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
  have hc : GradedCompletion.component _ d
      (GradedCompletion.map (colourScale s (-1)) (colourScale_mem_degreePart s (-1))
        (gaussianPerturbation Λ G)) =
      colourScale s (-1) (GradedCompletion.component _ d (gaussianPerturbation Λ G)) :=
    GradedCompletion.component_map _ _ _ _
  rw [GradedCompletion.component_apply, GradedCompletion.component_apply] at hc
  rw [hc, strutPairing_colourScale, ← hD, hinv]

end Jacobi

end
