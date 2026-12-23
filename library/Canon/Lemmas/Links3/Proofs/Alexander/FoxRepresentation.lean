import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Gauge.SplittingTorsion.Fox
import Canon.Lemmas.GroupHomology.Fox

/-!
# Fox derivatives read at a representation

The Fox derivatives `FreeGroup.foxDerivativeB` of a word lie in the integral group ring of the free
group. Some proofs use their images at a representation instead: `Gauge.SplittingTorsion.fox` for
representations by matrices, and `FoxHomology.D` for modules, on which the group ring acts from the
right, through the inverses of the group elements.

## Main results

* `Published3.Links.FoxRepresentation.fox_eq`: the blocks of the first are the images of the Fox
  derivatives.
* `Published3.Links.FoxRepresentation.D_eq`: the coordinates of the second are the images of the Fox
  derivatives under the action through inverses.
-/

namespace Published3.Links.FoxRepresentation

open MonoidAlgebra MulOpposite

variable {ι R : Type*} [CommRing R] [DecidableEq ι]

/-- **At a representation by matrices**, the block of the generator `i` is the image of the Fox
derivative with respect to `i`. -/
theorem fox_eq [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FreeGroup ι →* Matrix n n R) (w : FreeGroup ι) (i : ι) :
    (Gauge.SplittingTorsion.fox ρ w).submatrix id (Prod.mk i) =
      MonoidAlgebra.lift ℤ (Matrix n n R) (FreeGroup ι) ρ
        (FreeGroup.foxDerivativeB i (of ℤ (FreeGroup ι) w)) := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [Gauge.SplittingTorsion.fox_one, map_one, FreeGroup.foxDerivative_one, map_zero]
    rfl
  | of j =>
    rw [Gauge.SplittingTorsion.fox_of, FreeGroup.foxDerivative_of_of]
    ext a b
    by_cases h : j = i
    · simp [h, Matrix.one_apply, eq_comm]
    · simp [h, Ne.symm h]
  | inv_of j h =>
    rw [Gauge.SplittingTorsion.fox_inv, FreeGroup.foxDerivative_of_inv, map_neg, map_mul, ← h,
      lift_of]
    rfl
  | mul u v hu hv =>
    rw [Gauge.SplittingTorsion.fox_mul, FreeGroup.foxDerivative_of_mul, map_add, map_mul, ← hu,
      ← hv, lift_of]
    rfl

variable {G W V : Type*} [Group G] [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]
  (ρ : Representation R G W) (x : ι → G)

/-- The action of the free group from the right, through the inverses of its elements. -/
def rightAction : FreeGroup ι →* (Module.End R W)ᵐᵒᵖ where
  toFun w := op (ρ (FreeGroup.lift x w)⁻¹)
  map_one' := by simp
  map_mul' u v := by rw [map_mul, mul_inv_rev, map_mul, op_mul]

/-- **On a module**, the coordinate of the generator `i` is the image of the Fox derivative with
respect to `i` under the action from the right. The values in another module `V` are the images
under the given map `q` of those in the module of the coordinates. -/
theorem D_eq (q : (ι →₀ W) →ₗ[R] V) (w : FreeGroup ι) :
    FoxHomology.D ρ x q w = q ∘ₗ FoxHomology.D ρ x LinearMap.id w ∧
      ∀ (a : W) (i : ι), FoxHomology.D ρ x LinearMap.id w a i =
        (MonoidAlgebra.lift ℤ (Module.End R W)ᵐᵒᵖ (FreeGroup ι) (rightAction ρ x)
          (FreeGroup.foxDerivativeB i (of ℤ (FreeGroup ι) w))).unop a := by
  refine ⟨FoxHomology.D_comp ρ x LinearMap.id q w, fun a i => ?_⟩
  induction w using FreeGroup.induction_on generalizing a with
  | C1 =>
    rw [FoxHomology.D_one, map_one, FreeGroup.foxDerivative_one, map_zero]
    rfl
  | of j =>
    rw [FoxHomology.D_of, FreeGroup.foxDerivative_of_of]
    by_cases h : j = i <;> simp [h]
  | inv_of j h =>
    rw [FoxHomology.D_inv, FreeGroup.foxDerivative_of_inv, map_neg, map_mul, lift_of,
      Finsupp.neg_apply, h]
    simp [rightAction]
  | mul u v hu hv =>
    rw [FoxHomology.D_mul, FreeGroup.foxDerivative_of_mul, map_add, map_mul, Finsupp.add_apply, hu,
      hv, lift_of]
    rfl

end Published3.Links.FoxRepresentation
