/-
The generators of the instanton complex of the flat three-torus.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusGenerators

/-!
# The generators of the three-torus

Without perturbation the data of the flat three-torus with a marked circle are good, and the
instanton complex has two generators.

## Main results

* `InstantonFloer.Admissible.TorusModel.isGood`
* `InstantonFloer.Admissible.TorusModel.card_criticalClass`
-/

open scoped Manifold
open Set InstantonWeb
open GaugeAnalysis.TwistedTorus (dualCircle)
open FurtherProofs.InstantonKnot.TorusClasses (isIso_circleConnection_or isGoodUpTo_nil)

namespace InstantonFloer.Admissible.TorusModel

/-- Without perturbation all trajectories of the flat three-torus are regular. -/
theorem isGood : IsGoodUpTo metric ([] : Perturbation atlas univ dualCircle) 5 :=
  isGoodUpTo_nil 5

variable (h : IsGoodUpTo metric ([] : Perturbation atlas univ dualCircle) 5)

/-- The two marked flat connections are all generators. -/
theorem bijective_criticalPoint :
    Function.Bijective fun b => (Quot.mk _ (criticalPoint h b) : (data h).CriticalClass) := by
  refine ⟨injective_criticalPoint h, fun x => ?_⟩
  obtain ⟨c, rfl⟩ := Quot.exists_rep x
  rcases isIso_circleConnection_or c.2 with e | e
  exacts [⟨true, (Quot.sound e).symm⟩, ⟨false, (Quot.sound e).symm⟩]

/-- **The three-torus has two generators**, without perturbation. -/
theorem card_criticalClass : Nat.card (data h).CriticalClass = 2 :=
  (Nat.card_congr (Equiv.ofBijective _ (bijective_criticalPoint h))).symm.trans (by simp)

end InstantonFloer.Admissible.TorusModel
