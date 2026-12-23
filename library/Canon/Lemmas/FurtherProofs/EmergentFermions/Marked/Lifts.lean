/-
Monoidal homomorphisms to marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Homomorphism

/-!
# Monoidal homomorphisms to marked objects

Let the values of a monoidal homomorphism have marks over an involution of a half-braided object. If
its 1-morphisms and its comparison of tensor products commute with the marks, then so does its
comparison of the units, because the mark of the unit is unique.

## Main result

* `FurtherProofs.EmergentFermions.monoidalLifts_marked`: it is a homomorphism to marked objects.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {X : HalfBraided MD}
  {s : X.obj ⟶ X.obj} {μ : s ≫ s ≅ 𝟙 X.obj} {Z : Type u₁} [Bicategory.{w₁, v₁} Z]
  {MZ : MonoidalBicategory Z}

/-- **A monoidal homomorphism lifts to the marked objects** if its 1-morphisms and its comparison of
tensor products commute with marks of its values. -/
theorem monoidalLifts_marked {K : MonoidalHomomorphism MZ MD}
    {m : ∀ z, (marked μ).Mark (K.obj z)}
    (hm : ∀ {y z : Z} (f : y ⟶ z), (marked μ).Mem (m y) (m z) (K.map f))
    (hχ : ∀ y z, (marked μ).Mem ((marked μ).tensorMark (m y) (m z)) (m (MZ.tensorObj y z))
      (K.χ.hom.app (y, z))) : (marked μ).MonoidalLifts K m := by
  let R := passing X X s
  let I := MZ.tensorUnit.unit
  have hι : R.Mem R.unitMark (m I).1 K.ι.hom := by
    obtain ⟨κ, hκ⟩ := exists_cellsCommute K.ι (m I).1
    have h₁ : R.Mem (R.tensorMark κ (m I).1) (m I).1 (MD.tensorUnit.lApp (K.obj I)) :=
      CellsCommute.of_iso (K.γ I).symm (R.comp_mem (R.tensor_mem hκ (R.id_mem (m I).1))
        (R.comp_mem (hχ I I) (hm (MZ.tensorUnit.lApp I))))
    have h₂ : R.tensorMark κ (m I).1 = R.tensorMark R.unitMark (m I).1 :=
      CellsCommute.source_unique (Bicategory.isEquivalence_app MD.tensorUnit.leftUnitor _) h₁
        (R.left_mem (m I).1)
    have h₃ : R.tensorMark κ κ = R.tensorMark R.unitMark κ :=
      CellsCommute.source_unique (SymBicatGeneral.isEquivalence_tensorHom _ (.id _)
        ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩) (R.tensor_mem (R.id_mem κ) hκ)
          (h₂ ▸ R.tensor_mem (R.id_mem R.unitMark) hκ)
    have h₄ : CellsPaste X.braiding.monoidality X.braiding.monoidality R.unitMark κ
      (R.tensorMark κ κ) := h₃ ▸ (exists_cellsPaste _ _ R.unitMark κ).choose_spec
    have h₅ : κ = R.unitMark := (exists_cellsPaste _ _ κ κ).choose_spec.left_unique h₄
    exact h₅ ▸ hκ
  exact ⟨hm, hχ, fun y z => CellsCommute.inv (e := appEquivalence K.χ (y, z)) (hχ y z), hι,
    CellsCommute.inv (e := K.ι) hι⟩

end FurtherProofs.EmergentFermions
