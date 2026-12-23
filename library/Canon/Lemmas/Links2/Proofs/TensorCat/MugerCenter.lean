import Canon.Other.Proofs.Category.MuegerCentre
import Canon.TensorCat.Centralizer

/-!
# Centralizers and the Müger centre

Two objects of a braided category centralize each other for `Canon.Centralizes` exactly when they
do for `TensorCat.Centralize`: both ask that the double braiding is the identity. So both notions
of the centralizer of a class of objects agree, and with them the Müger centre and the condition
that it is trivial.

## Main results

* `Published2.Links.MugerCenter.centralizes_iff_centralize`
* `Published2.Links.MugerCenter.centralizer_eq_centralizer`,
  `Published2.Links.MugerCenter.muegerCentre_eq_mugerCenter`
* `Published2.Links.MugerCenter.hasTrivialMuegerCentre_iff_hasTrivialMugerCenter`
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Published2.Links.MugerCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Two objects of a braided monoidal category centralize each other in the sense of
`Canon.Centralizes` exactly when they do in the sense of `TensorCat.Centralize`. -/
theorem centralizes_iff_centralize (X Y : C) :
    Canon.Centralizes X Y ↔ TensorCat.Centralize X Y :=
  Iff.rfl

/-- For every class of objects of a braided monoidal category, the two notions of its centralizer
are the same class of objects. -/
theorem centralizer_eq_centralizer (P : ObjectProperty C) :
    Canon.centralizer P = TensorCat.centralizer P :=
  funext fun X => propext <| forall_congr' fun Y =>
    imp_congr_right fun _ => centralizes_iff_centralize X Y

variable (C) in
/-- The two notions of the Müger centre of a braided monoidal category are the same class of
objects. -/
theorem muegerCentre_eq_mugerCenter : Canon.muegerCentre C = TensorCat.mugerCenter C :=
  centralizer_eq_centralizer ⊤

variable (C) in
/-- A braided monoidal category with zero morphisms has trivial Müger centre in the sense of
`Canon.HasTrivialMuegerCentre` exactly when it has in the sense of
`TensorCat.HasTrivialMugerCenter`: the transparent objects are the finite direct sums of copies
of the unit object. -/
theorem hasTrivialMuegerCentre_iff_hasTrivialMugerCenter [HasZeroMorphisms C] :
    Canon.HasTrivialMuegerCentre C ↔ TensorCat.HasTrivialMugerCenter C := by
  unfold Canon.HasTrivialMuegerCentre TensorCat.HasTrivialMugerCenter
  rw [muegerCentre_eq_mugerCenter]

end Published2.Links.MugerCenter
