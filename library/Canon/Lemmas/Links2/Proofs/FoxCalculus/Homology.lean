/-
The Fox derivatives that act on a representation, and the official ones.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.GroupHomology.Fox

/-!
# Fox derivatives that act on a representation

For a representation `A` of a group `G`, elements `x i` of `G` and a word `w` in letters `i`, the
linear map `FoxHomology.fox A x w` takes an element `a` of `A` to a chain on the letters.  Its value
at `i` is the official Fox derivative `∂w/∂x_i`, with every group element inverted, applied to `a`.
For the free group acting on its own integral group ring, and `a = 1`, this is the official
derivative itself with every group element inverted.

## Main results

* `Published2.Links.FoxCalculus.fox_apply`: the formula for all representations.
* `Published2.Links.FoxCalculus.fox_leftRegular`: the official Fox derivative is a
  special case of `FoxHomology.fox`.
-/

namespace Published2.Links.FoxCalculus

universe u

variable {k G : Type u} [CommRing k] [Group G] {ι : Type*}

/-- The additive map from the integral group ring of a free group to a representation that takes a
group element `g` to `g⁻¹ • a`. -/
noncomputable def inverseOrbit (A : Rep.{u} k G) (x : ι → G) (a : A) :
    MonoidAlgebra ℤ (FreeGroup ι) →ₗ[ℤ] A :=
  Finsupp.linearCombination ℤ (fun g ↦ A.ρ (FreeGroup.lift x g)⁻¹ a) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- Multiplication by a group element from the left moves the base point by the inverse element. -/
theorem inverseOrbit_of_mul (A : Rep.{u} k G) (x : ι → G) (a : A) (u : FreeGroup ι)
    (b : MonoidAlgebra ℤ (FreeGroup ι)) :
    inverseOrbit A x a (MonoidAlgebra.of ℤ _ u * b) =
      inverseOrbit A x (A.ρ (FreeGroup.lift x u)⁻¹ a) b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => rw [mul_add, map_add, map_add, hb, hc]
  | single g n => simp [inverseOrbit, ← Module.End.mul_apply, ← map_mul, ← mul_inv_rev]

/-- The value at `i` of `FoxHomology.fox A x w a` is the official Fox derivative `∂w/∂x_i`, with
every group element `g` replaced by `g⁻¹`, applied to `a`: if `∂w/∂x_i` is the sum of the `n g`, it
is the sum of the `n • g⁻¹ • a`. -/
theorem fox_apply [DecidableEq ι] (A : Rep.{u} k G) (x : ι → G) (w : FreeGroup ι) (a : A) (i : ι) :
    FoxHomology.fox A x w a i =
      (FreeGroup.foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup ι) w)).coeff.sum
        fun g n ↦ n • A.ρ (FreeGroup.lift x g)⁻¹ a := by
  change _ = inverseOrbit A x a _
  induction w using FreeGroup.induction_on generalizing a with
  | C1 => rw [map_one, FreeGroup.foxDerivative_one, map_zero]; simp
  | of j =>
    rw [FoxHomology.D_of, FreeGroup.foxDerivative_of_of, LinearMap.id_apply,
      Finsupp.single_apply]
    split_ifs
    · simp [inverseOrbit, MonoidAlgebra.one_def]
    · simp
  | inv_of j h =>
    rw [FoxHomology.D_inv, FreeGroup.foxDerivative_of_inv, map_neg, inverseOrbit_of_mul,
      Finsupp.neg_apply, h, map_inv (FreeGroup.lift x), inv_inv]
  | mul u v hu hv =>
    rw [FoxHomology.D_mul, FreeGroup.foxDerivative_of_mul, map_add, inverseOrbit_of_mul,
      Finsupp.add_apply, hu, hv]

/-- For the free group acting on its own integral group ring by left multiplication, the value at
`i` of `FoxHomology.fox` at the word `w` and the unit is the official Fox derivative `∂w/∂x_i` with
every group element inverted. -/
theorem fox_leftRegular {ι : Type} [DecidableEq ι] (w : FreeGroup ι) (i : ι) :
    FoxHomology.fox (Rep.leftRegular ℤ (FreeGroup ι)) FreeGroup.of w
        (1 : MonoidAlgebra ℤ (FreeGroup ι)) i =
      MonoidAlgebra.mapDomain (·⁻¹)
        (FreeGroup.foxDerivativeB i (MonoidAlgebra.of ℤ (FreeGroup ι) w)) := by
  rw [fox_apply]
  change inverseOrbit (Rep.leftRegular ℤ (FreeGroup ι)) FreeGroup.of
    (1 : MonoidAlgebra ℤ (FreeGroup ι)) _ = _
  generalize FreeGroup.foxDerivativeB i _ = b
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => rw [map_add, hb, hc, MonoidAlgebra.mapDomain_add]
  | single g n => simp [inverseOrbit, MonoidAlgebra.one_def, FreeGroup.lift_of_apply]

end Published2.Links.FoxCalculus
