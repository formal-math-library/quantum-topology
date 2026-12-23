/-
The laws of instanton homology from the numbers of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NumbersValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Proofs.Multiplies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ActionLaw
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.Bounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.OddSphere
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# The laws of instanton homology

All laws of instanton homology follow from the numbers of solutions on bordisms, the surgery
triangle, and the values of the operators for surfaces of genus one and two.

## Main results

* `FurtherProofs.InstantonKnot.Values.valueLaws`
* `FurtherProofs.InstantonKnot.Numbers.laws`
-/

open Module InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

/-- The laws that determine the values of the operators, from the values of bordisms. -/
theorem Values.valueLaws (V : Values) (L : OperatorLaws) (T : TriangleLaw)
    (h : ∀ g : ℕ, 0 < g → g ≤ 2 →
      ∃ (A : Marked) (a : FloerData A.orientation A.curve) (d : OrientationData a),
        A.IsTwistedProduct g ∧ HasValues (d.muOfMap A.surface) d.muPoint g ∧
          finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint g) = 1) : ValueLaws :=
  have hd {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
      (x y : a.CriticalClass) := d.exists_hasParityDifference A.isTransverseCurve x y
  { toBasicLaws := V.basicLaws L fun A => SurgeryFrame.nonempty_orientedFrame A.orientation
    triangle := T
    multiplies := fun E hE => E.multiplies V L hd hE
    exists_action := fun _ hA _ d => V.exists_action hA (SurgeryFrame.nonempty_orientedFrame _) d
    exists_degree := fun {A} _ d => d.exists_degree_eq_sub A.isTransverseCurve
    exists_subsingleton_homology := exists_subsingleton_homology
    exists_hasValues := h }

/-- **The laws of instanton homology** from the numbers of solutions. -/
theorem Numbers.laws (D : Numbers) (L : OperatorLaws) (T : TriangleLaw)
    (h : ∀ g : ℕ, 0 < g → g ≤ 2 →
      ∃ (A : Marked) (a : FloerData A.orientation A.curve) (d : OrientationData a),
        A.IsTwistedProduct g ∧ HasValues (d.muOfMap A.surface) d.muPoint g ∧
          finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint g) = 1) : Laws :=
  let ⟨V⟩ := D.nonempty_values
  (V.valueLaws L T h).laws

end FurtherProofs.InstantonKnot
