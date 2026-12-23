/-
The objects of categorified quantum sl_m.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation

/-!
# The objects of `U_Q(sl_m)`

The objects of the 2-category `U_Q(sl_m)` are the weights, and its 1-morphisms are the formal sums
of shifted words in the letters `E_i` and `F_i`, each of which adds or subtracts a simple root.

* `FoamCat.Sl2.existsUnique_weightOf_eq`
* `FoamCat.Sl2.wordAct_weightOf`
-/

open CategoryTheory Bicategory PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- **The objects are the weights**: every weight belongs to exactly one object. -/
theorem existsUnique_weightOf_eq (lam : Fin (m - 1) → ℤ) :
    ∃! a : CategorifiedSl ℤ m, weightOf a = lam :=
  ⟨FormalSums.of (SlDiagrams.weightObj m lam), rfl, fun _ h =>
    congrArg (fun mu => FormalSums.of (SlDiagrams.weightObj m mu)) h⟩

/-- **The words of a 1-morphism** lead from the weight of its source to that of its target. -/
theorem wordAct_weightOf {a b : CategorifiedSl ℤ m} (F : a ⟶ b) (p : F.ι) :
    wordAct (KacMoody.act (slRoot m)) (F.X p).1.1 (weightOf a) = weightOf b :=
  (F.X p).1.2

end FoamCat.Sl2
