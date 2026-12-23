/-
The two theories of the group of order two: the toric code charges and the semions.
-/
import Canon.Lemmas.FusionTheory.SemionBraiding
import Canon.Lemmas.FusionTheory.PointedBraiding

/-!
# The two pointed theories of the group of order two

`signTheory false` has trivial F-symbols and, with `signBraiding false`, trivial exchanges: the
charges of the toric code, a symmetric category. `signTheory true` is the semion theory, with its
modular braiding. Both are written over `ℤˣ`, so that examples can be computed for both at once.

* `LatticeConjectures.SignModel.signTheory`, `LatticeConjectures.SignModel.signBraiding`.
-/

namespace LatticeConjectures.SignModel

open FusionTheory

/-- The cocycle of the theory `w`: the semion cocycle or the constant one. -/
def signCocycle (w : Bool) (a b c : ℤˣ) : ℂ := bif w then semionCocycle a b c else 1

/-- The cocycle has modulus one. -/
theorem norm_signCocycle (w : Bool) (a b c : ℤˣ) : ‖signCocycle w a b c‖ = 1 := by
  cases w
  · exact norm_one
  · exact norm_semionCocycle a b c

/-- The pointed theory of `ℤˣ` with the cocycle `signCocycle w`. -/
noncomputable def signTheory (w : Bool) : FusionTheory ℤˣ :=
  ofMultiplicityFree (fun a b c => a * b = c) (fun a b c _ _ _ => signCocycle w a b c) 1
    (fun a => a⁻¹) (fun a => mul_one a) (fun a => one_mul a) (fun a => mul_inv_cancel a)
    (fun a => inv_mul_cancel a) (fun a _ h => (mul_one a).symm.trans h)
    (fun a _ h => (one_mul a).symm.trans h)
    (fun a b c u e e' => Anyon.F_mul_star_group (signCocycle w) (norm_signCocycle w) a b c u e e')
    (fun a b c u f f' => Anyon.star_F_mul_group (signCocycle w) (norm_signCocycle w) a b c u f f')
    (fun x v _ _ => by cases w <;> simp [signCocycle, semionCocycle])
    ((Anyon.pentagon_group_iff (signCocycle w)).2 fun x y z u => by
      cases w
      · simp [signCocycle]
      · unfold signCocycle semionCocycle
        rcases Int.units_eq_one_or x with rfl | rfl <;>
          rcases Int.units_eq_one_or y with rfl | rfl <;>
          rcases Int.units_eq_one_or z with rfl | rfl <;>
          rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [Units.ext_iff])
    (fun a => by
      exact norm_ne_zero_iff.1 ((norm_signCocycle w a a⁻¹ a).trans_ne one_ne_zero))

/-- With the cocycle it is the semion theory. -/
theorem signTheory_true : signTheory true = semion := rfl

/-- Without the cocycle it is the pointed theory of `ℤˣ`. -/
theorem signTheory_false : signTheory false = pointed ℤˣ := rfl

/-- The exchange phase of the theory `w`. -/
def signPhase (w : Bool) (a b : ℤˣ) : ℂ := bif w then semionPhase a b else 1

/-- The braiding of the theory `w`: semions are exchanged with the phase `i`, the charges of the
toric code trivially. -/
noncomputable def signBraiding : ∀ w : Bool, (signTheory w).Braiding
  | true => semionBraiding
  | false => pointedBraiding (fun _ _ => 1) (fun _ _ => by simp) (fun _ _ _ => one_mul _)
      fun _ _ _ => one_mul _

/-- The exchange of `a` and `b` is the phase. -/
theorem signBraiding_R (w : Bool) (a b c : ℤˣ) (i j) :
    (signBraiding w).R a b c i j = signPhase w a b := by
  cases w <;> rfl

/-- All labels have dimension one. -/
theorem qdim_signTheory (w : Bool) (a : ℤˣ) : (signTheory w).qdim a = 1 := by
  change ‖signCocycle w a a⁻¹ a‖⁻¹ = 1
  rw [norm_signCocycle, inv_one]

/-- The twist of `a` is its exchange phase with itself. -/
theorem topologicalSpin_signBraiding (w : Bool) (a : ℤˣ) :
    (signTheory w).topologicalSpin (signBraiding w) a = signPhase w a a := by
  cases w
  · rw [topologicalSpin, qdim_signTheory, Fintype.sum_eq_single (a * a) fun c hc => ?_]
    · rw [qdim_signTheory]
      simp only [Complex.ofReal_one, inv_one, one_mul, Matrix.trace, Matrix.diag]
      exact sum_V_pointed (G := ℤˣ) rfl _
    · have : IsEmpty ((signTheory false).V a a c) := ⟨fun h => hc h.down.symm⟩
      simp [Matrix.trace, Finset.univ_eq_empty]
  · exact topologicalSpin_semionBraiding a

end LatticeConjectures.SignModel
