/-
Data whose marked objects agree compare over a double cover.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.PresentedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.MarkedComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageFirstFactor
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageTransformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.Data

/-!
# Comparisons from marked objects

Let the marked data of two data present one fusion 2-category, and let the strict half-braidings of
the two deck transformations have the same image. Then the data compare over their double covers.
For a datum that presents a fusion 2-category, its marked data present the marked objects, and the
image is the odd object.

## Main results

* `FurtherProofs.EmergentFermions.nonempty_centralComparison_of_isImage`
-/

universe w v₀ v u₀ u

open CategoryTheory Bicategory MonoidalCategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d d' : FermionDatum}
  {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

omit [TensorCat.IsFusion ℂ M] in
/-- The marked objects of a presented fusion 2-category are a fusion 2-category. -/
theorem FermionDatum.Presentation.isFusionTwoCategory_marked (p : d.Presentation P MD)
    (hD : IsFusionTwoCategory ℂ MD) {U : CentreUnit MD}
    {s : (unitBraided U).obj ⟶ (unitBraided U).obj} (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj) :
    IsFusionTwoCategory ℂ (EmergentFermions.marked μ).monoidal :=
  EmergentFermions.isFusionTwoCategory_marked μ hD fun _ hX =>
    exists_inverse_of_group (R := fun g => p.functor.obj ⟨g⟩)
      (fun Y hY => (p.exists_equivalence Y hY).elim fun x hx => ⟨x.elt, hx⟩)
      ⟨p.unit.hom, _, ⟨p.unit.unit⟩, ⟨p.unit.counit⟩⟩ p.mul (fun a b =>
        let e := Bicategory.Equivalence.appEquivalence p.χ (⟨a⟩, ⟨b⟩)
        ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩) hX

/-- **Data compare over a double cover** if the strict half-braidings of their deck transformations
have the same image along presentations of one fusion 2-category by the marked data. -/
theorem nonempty_centralComparison_of_isImage (hF : F.IsIsing) (hd : d.cochain.IsNormal)
    (hd' : d'.cochain.IsNormal) (hD : IsFusionTwoCategory ℂ MD) {q : d.marked.Presentation P MD}
    {q' : d'.marked.Presentation P MD} {n : HalfBraided MD}
    (hq : (FermionDelooping.strictCells P (FermionDatum.isTrivialAt_deck hd)).IsImage
      q.homomorphism.toMonoidalHomomorphismData n.braiding.cells)
    (hq' : (FermionDelooping.strictCells P (FermionDatum.isTrivialAt_deck hd')).IsImage
      q'.homomorphism.toMonoidalHomomorphismData n.braiding.cells) :
    Nonempty (d.CentralComparison d') := by
  obtain ⟨E, hE⟩ := FermionDatum.exists_comparison_areTensorEquivalent hF hD q q'
  have : ∀ a b, (q'.homomorphism.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a
    b).IsEquivalence := q'.isEquivalence_mapFunctor
  exact E.nonempty_centralComparison_of_isImage hF hd hd'
    ((hq.of_areTensorEquivalent hE).of_comp hq')

end FurtherProofs.EmergentFermions
