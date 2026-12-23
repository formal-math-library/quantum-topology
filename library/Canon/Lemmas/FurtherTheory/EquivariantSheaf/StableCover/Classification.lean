import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Existence
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.Sumihiro.LocallyLinear

/-!
# Smooth varieties with an action of the multiplicative group

The schemes that are glued from the diagrams of graded rings of smooth varieties are the smooth
separated schemes of finite type over the complex numbers with an algebraic action of the
multiplicative group.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_isSmoothVariety_isModHom_iff`
-/

open CategoryTheory AlgebraicGeometry

namespace FurtherTheory.EquivariantSheaf

/-- **The smooth varieties with an action of `ℂˣ`** given by diagrams of graded rings are the smooth
separated schemes of finite type over the complex numbers with an algebraic action of the
multiplicative group. -/
theorem exists_isSmoothVariety_isModHom_iff (Y : Over (Spec (.of ℂ)))
    [ModObj multiplicativeGroup Y] :
    (∃ (P : Type) (_ : Preorder P) (X : GradedRingDiagram P) (_ : IsSmoothVariety X)
      (e : overScheme X ≅ Y), IsModHom multiplicativeGroup e.hom) ↔
        Smooth Y.hom ∧ IsSeparated Y.hom ∧ LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom := by
  constructor
  · rintro ⟨P, _, X, _, e, -⟩
    let e' : coverScheme X ≅ Y.left := (Over.forget _).mapIso e
    have h : Y.hom = e'.inv ≫ toSpecComplex X := (Over.w e.inv).symm
    have hY : Smooth Y.hom := h ▸ inferInstance
    exact ⟨hY, h ▸ inferInstance, inferInstance,
      (quasiCompact_iff_compactSpace _).2 e'.hom.homeomorph.compactSpace⟩
  · rintro ⟨_, _, -, hY⟩
    have := (quasiCompact_iff_compactSpace _).1 hY
    obtain ⟨ι, X, hX, h⟩ := exists_isModHom_of_isLocallyLinearAction (isLocallyLinearAction Y)
    exact ⟨_, _, X, hX, h⟩

end FurtherTheory.EquivariantSheaf
