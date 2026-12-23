/-
Units of associative tensor products are units of monoidal bicategories.
-/
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.Axioms
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.LeftCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.LeftPrism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.LeftUnitor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.MiddleCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.MiddlePrism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.RightCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.RightPrism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.RightUnitor

/-!
# Units are free

Let `S` be a tensor product on a bicategory with an associator and a pentagonator that satisfies the
associahedron equation. Every object that is a unit up to equivalence, for unitors subject to no
law, is the unit object of a monoidal bicategory with this tensor product: the unitors are replaced
by others, and these have comparison cells that satisfy the unit equations.

## Main definitions and results

* `FurtherProofs.EmergentFermions.exists_coherentUnit`: the unitors and their cells.
* `FurtherProofs.EmergentFermions.monoidalOfUnit`: the monoidal bicategory.
* `FurtherProofs.EmergentFermions.nonempty_middleCell_monoidalOfUnit`: its left unitor at the unit
  object comes from the given right unitor.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {π : Pentagonator S}

/-- **Every unit with unitors is a unit of a monoidal bicategory** with the same unit object. Its
left unitor at the unit object comes from the given right unitor. -/
theorem exists_coherentUnit (hπ : π.Associahedron) (U : TensorUnit S) :
    ∃ (l : Bicategory.Equivalence ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor)
        (Pseudofunctor.id M))
      (r : Bicategory.Equivalence ((Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor)
        (Pseudofunctor.id M))
      (ν : TwoUnitors (⟨U.unit, l, r⟩ : TensorUnit S)), (ν.UnitPrism₂ π ∧ ν.UnitPrism₃ π) ∧
        Nonempty (MiddleCell ⟨U.unit, l, r⟩ (U.rApp U.unit) U.unit) := by
  obtain ⟨l, β, hβ⟩ := exists_leftUnitor U
  obtain ⟨n, hn, h₂⟩ := exists_leftCells β hβ π
  have h₁ := leftPrism_of_middlePrism hβ hπ h₂
  obtain ⟨r, e, he⟩ := exists_rightUnitor ⟨U.unit, l, U.rightUnitor⟩
  let V : TensorUnit S := ⟨U.unit, l, r⟩
  obtain ⟨m, hm, h⟩ := exists_middleCells (U := V) (n := n) hn π he
  have h₂' := middlePrism_of_leftPrism (U := V) hn hm hπ h₁ h
  obtain ⟨ρ, hρ, h₃⟩ := exists_rightCells (U := V) hm π
  exact ⟨l, r, .ofInverse n hn m hm ρ hρ, ⟨unitPrism₂_of_respects h₂',
    unitPrism₃_of_respects (rightPrism_of_middlePrism hm hρ hπ h₂' h₃)⟩, ⟨β U.unit⟩⟩

/-- The monoidal bicategory of an associative tensor product and a unit object with unitors. -/
def monoidalOfUnit (hπ : π.Associahedron) (U : TensorUnit S) : MonoidalBicategory M :=
  let h := exists_coherentUnit hπ U
  { S with
    pentagonator := π
    associahedron := hπ
    tensorUnit := ⟨U.unit, h.choose, h.choose_spec.choose⟩
    twoUnitors := h.choose_spec.choose_spec.choose
    unitPrism₂ := h.choose_spec.choose_spec.choose_spec.1.1
    unitPrism₃ := h.choose_spec.choose_spec.choose_spec.1.2 }

@[simp]
theorem monoidalOfUnit_unit (hπ : π.Associahedron) (U : TensorUnit S) :
    (monoidalOfUnit hπ U).tensorUnit.unit = U.unit :=
  rfl

@[simp]
theorem monoidalOfUnit_toTensorAssociator (hπ : π.Associahedron) (U : TensorUnit S) :
    (monoidalOfUnit hπ U).toTensorAssociator = S :=
  rfl

/-- The left unitor of the unit object comes from the given right unitor. -/
theorem nonempty_middleCell_monoidalOfUnit (hπ : π.Associahedron) (U : TensorUnit S) :
    Nonempty (MiddleCell (monoidalOfUnit hπ U).tensorUnit (U.rApp U.unit) U.unit) :=
  (exists_coherentUnit hπ U).choose_spec.choose_spec.choose_spec.2

end FurtherProofs.EmergentFermions

end
