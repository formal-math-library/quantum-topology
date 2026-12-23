/-
Naturality maps of the Floer complexes.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.NaturalityMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HandlePushes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TowersAgree
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.ResidualFiniteness.FlavourComplexes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.LowerLoops

/-!
# Naturality maps

The complexes of pairs of handlebodies have residually finite groups of automorphisms, so towers of
handles give the same maps in any order.  Read in the model of these complexes, loops of steps off a
part of the lower circles are trivial, and so the steps between official diagrams make up naturality
maps.

## Main results

* `FurtherProofs.FloerNaturality.towersAgree_pairModel`: towers of handles agree;
* `FurtherProofs.FloerNaturality.hasNaturalityMaps`: naturality maps of the Floer complexes.
-/

noncomputable section

open CategoryTheory Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

namespace FurtherProofs.FloerNaturality

variable (f : Flavour)

/-- The automorphisms of the complex of a pair are a residually finite group. -/
theorem residuallyFinite_pairObj {g : ℕ} (P : BodyPair (modelSurface g)) :
    Group.ResiduallyFinite (Aut (pairObj f P)) := by
  match g with
  | 0 => exact (isEmpty_bodyPair.false P).elim
  | g + 1 =>
    let v := (modelStage g).vertex f P
    have := (Isotopy.withCircles v.isLower v.isUpper v.crosses).finite_generator
    exact residuallyFinite_aut_of_coefficients f fun x y n hn => if_pos hn

/-- **Towers of handles agree** on the complexes of pairs of handlebodies. -/
theorem towersAgree_pairModel : (pairModel f).toBendTheory.TowersAgree := by
  obtain ⟨h, h'⟩ := (pairModel f).toBendTheory.commutes_and_birthsAgree fun P =>
    residuallyFinite_pairObj f _
  exact BendTheory.towersAgree h h'

variable {f} {X : BasedThreeManifold} {s : X.SpinClass}

/-- **Loops of steps** off a part of the lower circles are trivial. -/
theorem isSimpleOffLower_complexSteps (H : HasSurfaceSystem f s) :
    IsSimpleOffLower (complexSteps H) :=
  (pairReading f s).isSimpleOffLower H (towersAgree_pairModel f)

variable (s) in
/-- **Naturality maps**: any two official diagrams of a class are joined by one, and it is unique up
to homotopy. -/
theorem hasNaturalityMaps : HasNaturalityMaps f s :=
  hasNaturalityMaps_of_system isSimpleOffLower_complexSteps s

end FurtherProofs.FloerNaturality

end
