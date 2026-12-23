import Canon.Lemmas.Parabolic.Manifold.Coefficients
import Canon.Published3.Analysis.CarreDuChamp

/-!
# The symbol of an elliptic family: two versions that agree

The symbol of a family of operators on the differentials of two functions, as a proof in the library
writes it (`Parabolic.symbolCoeff`), is the official carré du champ of the operator at every time
(`Published3.carreDuChamp`).

## Main results

* `Published3.Links.symbolCoeff_eq_carreDuChamp`
-/

namespace Published3.Links

/-- **The symbol of a family of operators** on two functions at the time `t` is the carré du champ
of the operator `L t`, for all functions and every family. -/
theorem symbolCoeff_eq_carreDuChamp {M : Type*} (L : ℝ → (M → ℝ) → M → ℝ) (f g : M → ℝ) (t : ℝ) :
    Parabolic.symbolCoeff L f g t = carreDuChamp (L t) f g := by
  ext x
  rw [Parabolic.symbolCoeff, mul_comm (L t (fun _ => 1) x)]
  rfl

end Published3.Links
