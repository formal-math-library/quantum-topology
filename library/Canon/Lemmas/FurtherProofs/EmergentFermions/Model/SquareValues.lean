import Canon.Lemmas.Bicategory.SquarePaste
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PentagonatorScalars
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Cocycles

/-!
# Values of squares of lines

The values of squares of lines in the delooping of a fermion multiply when the squares are pasted.
Over a fusion category every invertible 2-morphism between lines has a value.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.Value.exists_units`
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions.FermionDelooping.Value

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

/-- Invertible 2-morphisms between lines have values. -/
theorem exists_units [TensorCat.IsFusion ℂ M] {A B : FermionDelooping F c} {f g : A ⟶ B} [IsLine f]
    [IsLine g] (η : f ≅ g) : IsLine.charge f = IsLine.charge g ∧ ∃ z : ℂˣ, Value η.hom z := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h := F.eq_of_iso ((IsLine.iso (f := f)).symm ≪≫ morIso η ≪≫ IsLine.iso (f := g))
  have := F.simple_line (IsLine.charge g)
  have : Simple (Hom.obj g) := .of_iso IsLine.iso
  obtain ⟨z, hz⟩ := exists_eq_scaleIso (morIso η)
    (IsLine.iso (f := f) ≪≫ eqToIso (congrArg F.line h) ≪≫ (IsLine.iso (f := g)).symm)
  exact ⟨h, z, h, (congrArg (fun t => t.hom ≫ (IsLine.iso (f := g)).hom) hz).trans
    (by simp [scaleIso])⟩

theorem pasteNat {a b d a' b' d' : FermionDelooping F c} {p : a ⟶ a'} {q : b ⟶ b'} {r : d ⟶ d'}
    {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ d} {x₂' : b' ⟶ d'} {n₁ : p ≫ x₁' ≅ x₁ ≫ q}
    {n₂ : q ≫ x₂' ≅ x₂ ≫ r} [IsLine p] [IsLine q] [IsLine r] [IsLine x₁] [IsLine x₁'] [IsLine x₂]
    [IsLine x₂'] {z z' : ℂ} (h₁ : Value n₁.hom z) (h₂ : Value n₂.hom z') :
    Value (Bicategory.pasteNat n₁ n₂).hom (z * z') :=
  .congr (((Value.associator _ _ _).inv (one_mul 1)).comp <| (h₁.whiskerRight _).comp <|
    (Value.associator _ _ _).comp <| (h₂.whiskerLeft _).comp <|
      (Value.associator _ _ _).inv (one_mul 1)) (by ring)

theorem sqVPaste {a a' b b' d d' : FermionDelooping F c} {p : a ⟶ b} {p' : a' ⟶ b'} {q : b ⟶ d}
    {q' : b' ⟶ d'} {x₁ : a ⟶ a'} {x₂ : b ⟶ b'} {x₃ : d ⟶ d'} {σ : p ≫ x₂ ≅ x₁ ≫ p'}
    {τ : q ≫ x₃ ≅ x₂ ≫ q'} [IsLine p] [IsLine q] [IsLine p'] [IsLine q'] [IsLine x₁] [IsLine x₂]
    [IsLine x₃] {z z' : ℂ} (h₁ : Value σ.hom z) (h₂ : Value τ.hom z') :
    Value (Bicategory.sqVPaste σ τ).hom (z * z') :=
  .congr ((Value.associator _ _ _).comp <| (h₂.whiskerLeft _).comp <|
    ((Value.associator _ _ _).inv (one_mul 1)).comp <| (h₁.whiskerRight _).comp <|
      Value.associator _ _ _) (by ring)

end FurtherProofs.EmergentFermions.FermionDelooping.Value
