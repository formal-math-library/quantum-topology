/-
Fusion 2-categories with a fermion are presented by data.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PentagonatorScalars
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Presentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Associator
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Cocycles
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Pseudofunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.TensorComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Pentagonator
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Twist

/-!
# Recognition of fusion 2-categories with a fermion

Let the line operators of a fusion 2-category be the unit and a fermion. Then the delooping of an
Ising category maps to it, with a tensor product, an associator and a pentagonator in normal form.

* `FurtherProofs.EmergentFermions.exists_presentation`: the fusion 2-category is presented by a
  finite group with a central involution and its cochains.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory Limits TensorComparison
open CategoryTheory.Bicategory (Pentagonator)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} (P : LineCrossing F) {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **Fusion 2-categories with a fermion are presented by data.** -/
theorem exists_presentation (hF : F.IsIsing) (hD : IsFusionTwoCategory ℂ MD)
    {Ψ : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} (hΨ : IsFermion Ψ)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ Ψ Ψ).hom = -𝟙 (Ψ ≫ Ψ)) :
    ∃ d : FermionDatum, Nonempty (d.Presentation P MD) := by
  obtain ⟨K, _, _, c, H, hc, hH, hl, ht, ⟨ι⟩, hall⟩ := exists_delooping_pseudofunctor hD hΨ hs hF
  -- the tensor product, with some associator and pentagonator
  obtain ⟨χ₀⟩ := exists_tensorComparison hD hΨ hs hF hc H ht ⟨ι⟩
  obtain ⟨a, ω₀, hω₀⟩ := exists_associatorOver MD.toTensorAssociator
    (StepDelooping.tensor (F.steps c)) H χ₀
  obtain ⟨ϖ, -, -⟩ := exists_pentagonatorOver (SA := ⟨StepDelooping.tensor (F.steps c), a⟩)
    MD.tensorUnit H χ₀ ⟨1⟩ ι ω₀ hω₀ MD.pentagonator MD.associahedron
  -- their normal form
  obtain ⟨x, Λ, ω', hω'⟩ := FermionDelooping.exists_normalForm P hF hc ϖ
  obtain ⟨χ, ω, hω⟩ := exists_assocCell_twist
    (a' := (FermionDelooping.tensorAssociator P x).associator) χ₀ ω₀ hω₀ Λ ω' hω'
  obtain ⟨π, hπ, h⟩ := exists_pentagonatorOver (SA := FermionDelooping.tensorAssociator P x)
    MD.tensorUnit H χ ⟨1⟩ ι ω hω MD.pentagonator MD.associahedron
  have hx : x.IsCocycle := fun k l m p => (add_assoc _ _ _).symm.trans
    (FermionDelooping.cocycle_of_pentagonator P hc π k l m p).2
  obtain ⟨L, hL, rfl⟩ := FermionDelooping.exists_eq_pentagonator hF π hx
  have := TensorCat.IsFusion.simple_unit ℂ M
  exact ⟨⟨K, c, hc, x, hx, L, hL, (FermionDelooping.associahedron_iff P x (Simple.not_isZero _)
    (FermionDelooping.value_pentagonator P x hL hx)).1 hπ⟩,
    ⟨⟨H, hH, hl, χ, ω, hω, h, ι, hall⟩⟩⟩

end FurtherProofs.EmergentFermions
