import Canon.Bridge.Proofs.LMO.Iota
import Canon.Other.Proofs.Lemmas.FiniteType.ChordResolution.Inverse
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Split

/-!
# The map of Le, Murakami and Ohtsuki on chord diagrams and on Jacobi diagrams

The map `ι_n` replaces the circles of a diagram by forests.  On chord diagrams the two versions of
it are equal.  One of them is also defined on Jacobi diagrams on circles: a diagram each of whose
components meets a circle is, by the relation STU, one combination of chord diagrams, and its value
is the official value of that combination.

## Main results

* `Published3.Links.LMOIota.iotaChord_eq`: the two maps agree on chord diagrams.
* `Published3.Links.LMOIota.exists_iotaDiagram_eq`: the value on a Jacobi diagram is the official
  value on its combination of chord diagrams.
-/

open Canon.FiniteType

namespace Published3.Links.LMOIota

variable (R : Type) [CommRing R] [Algebra ℚ R] (n : ℕ) {k d : ℕ}

/-- **The two maps `ι_n` agree on chord diagrams**, the spaces of chord diagrams and of trivalent
graphs being identified diagram by diagram. -/
theorem iotaChord_eq (x : FramedChordSpace R (Skeleton.circles k) d) :
    Canon.FiniteType.LMO.iotaChord R n k d x =
      Jacobi.Space.trivalentEquiv R (LMO.iota R n k (ChordDiagram.Space.ofFramed k d R x)) :=
  (LMO.trivalentEquiv_iota R n x).symm

/-- **The two maps `ι_n` agree on Jacobi diagrams.**  A Jacobi diagram on circles each of whose
components meets a circle has the class of exactly one combination `x` of chord diagrams, and its
value is the official value of `x`. -/
theorem exists_iotaDiagram_eq (D : JacobiDiagram (Skeleton.circles k) Empty)
    (hD : D.HasNoClosedComponent) :
    ∃ x : FramedChordSpace R (Skeleton.circles k) D.degree,
      (∀ y, FramedChordSpace.toClosedJacobiSpace R y = JacobiModule.mk D hD ↔ y = x) ∧
      Canon.FiniteType.LMO.iotaDiagram R n D =
        Jacobi.Space.trivalentEquiv R
          (LMO.iota R n k (ChordDiagram.Space.ofFramed k D.degree R x)) := by
  obtain ⟨x, hx⟩ := FramedChordSpace.cls_mem_range_toClosedJacobiSpace (R := R) D rfl
  rw [JacobiSpace.cls_of hD] at hx
  refine ⟨x, fun y => ⟨fun hy => FramedChordSpace.toClosedJacobiSpace_injective (hy.trans hx.symm),
    fun hy => hy ▸ hx⟩, ?_⟩
  rw [← iotaChord_eq, Canon.FiniteType.LMO.iotaChord, LinearMap.comp_apply, LinearMap.comp_apply,
    hx, Canon.FiniteType.LMO.allDiagrams, JacobiModule.lift_mk, Canon.FiniteType.LMO.iota,
    JacobiModule.lift_mk]

end Published3.Links.LMOIota
