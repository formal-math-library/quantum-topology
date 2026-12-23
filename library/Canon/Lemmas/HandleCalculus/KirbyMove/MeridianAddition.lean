/-
A meridian of a dotted circle is no distant unknot.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.KirbyMove.Examples
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.LinkingDeterminant

/-!
# Unknots added beside dotted circles

The disc of an added unknot misses the dotted circles too.

* `HandleCalculus.MoveWitness.not_isUnknotAddition_hopf`: the Hopf link with one dot is no unknot
  addition of any diagram, whatever the framing of the undotted circle.
-/

open Metric

noncomputable section

namespace HandleCalculus.MoveWitness

/-- The Hopf link with one dot arises from no diagram by adding a distant unknot: the dotted circle
links the other. -/
theorem not_isUnknotAddition_hopf (D : KirbyDiagram) (f : ℤ) : ¬ D.IsUnknotAddition (hopf f) := by
  rintro ⟨a, ι, ha, -, -, -, -, -, d, hd, -, -, hb, hj⟩
  change Fin 2 at a
  have ha1 : a = 1 := by
    fin_cases a
    · exact absurd (rfl : (0 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2))) ha
    · rfl
  subst ha1
  have h := Knot.hopfLink.toSphere.sphereLinkingNumber_eq_zero_of_disc (0 : Fin 2) (1 : Fin 2) hd hb
    fun w hw ⟨t, ht⟩ => hj (0 : Fin 2) (fun h : (0 : Fin 2) = 1 => absurd h (by decide)) t
      ⟨w, hw, ht.symm⟩
  rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_hopfLink (by decide)] at h
  exact absurd h (by decide)

end HandleCalculus.MoveWitness
