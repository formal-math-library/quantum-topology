/-
Values of weights on a torus.
-/
import Canon.Lemmas.KTheory.FHT.TorusCharacter

/-!
# Values of weights on a torus

The characters of the tuples of weights at a point of a torus, as a homomorphism, and the values of
their combinations.
-/

noncomputable section

namespace KTheory.ConjugationTwisting

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]

/-- The characters of the tuples of weights at the point `y` of the torus, as a homomorphism. -/
def torusWeight (y : (Σ j, I j) → ℝ) : Multiplicative (∀ j, I j → ℤ) →* ℂ where
  toFun μ := (weightExp (fun p => μ.toAdd p.1 p.2) y : ℂ)
  map_one' := by
    rw [show (fun p : Σ j, I j => (1 : Multiplicative (∀ j, I j → ℤ)).toAdd p.1 p.2) = 0 from rfl,
      weightExp_zero, Circle.coe_one]
  map_mul' μ ν := by
    rw [← Circle.coe_mul, ← weightExp_add_weight]
    rfl

/-- The value of a combination of weights at a point of the torus, in the coordinates of the
pairs of a factor and an index. -/
theorem lift_torusWeight_eq_sum (f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)) (y : (Σ j, I j) → ℝ) :
    AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f =
      ((f.coeff : (∀ j, I j → ℤ) →₀ ℤ).mapDomain fun μ p => μ p.1 p.2).sum
        fun ν n => (n : ℂ) * weightExp ν y := by
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    fun _ _ _ => by push_cast; ring]
  exact Finset.sum_congr rfl fun μ _ => by simp [torusWeight]

end KTheory.ConjugationTwisting
