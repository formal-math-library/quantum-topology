/-
Inverse images of line bundles along extensions of the structure group in two steps.
-/
import Canon.Lemmas.FurtherProofs.BundleProducts.BunProduct
import Canon.Lemmas.FurtherProofs.BundleProducts.RelatedMaps
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.LineBundle

/-!
# Extension of the structure group in two steps

Extension of the structure group along two homomorphisms is that along the composite, and so are the
inverse images of line bundles.

## Main results

* `ClassicalLanglands.Bun.exists_inducedBundle_comp`
* `ClassicalLanglands.Bun.nonempty_pullbackAlong_comp`
* `ClassicalLanglands.Bun.nonempty_pullbackAlong_comp_const`: the composite is trivial.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry StatementNotions
open SchemeTorsor LanglandsTheory.BunPicard SatakeTheory.Tori StackModule

namespace ClassicalLanglands.Bun

section

variable {B : Scheme.{u}} {C G G' G'' : Over B} [GrpObj G] [GrpObj G'] [GrpObj G'']
  [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] [IsAffineHom G''.hom]
  [Flat G''.hom] [LocallyOfFinitePresentation G''.hom] {φ : G ⟶ G'} {ψ : G' ⟶ G''} {χ : G ⟶ G''}
  [IsMonHom φ] [IsMonHom ψ] [IsMonHom χ]

/-- Extension of the structure group in two steps. -/
theorem exists_inducedBundle_comp (h : φ ≫ ψ = χ) :
    ∃ τ : inducedBundle C χ ⟶ inducedBundle C φ ⋙ inducedBundle C ψ,
      ∀ a, Hom.base (τ.app a) = 𝟙 a.base := by
  subst h
  choose t ht using fun a : Bun C G ↦
    exists_inducedComposite φ ψ a.torsor (f := C ◁ 𝟙 a.base) (by simp)
  refine ⟨⟨fun a ↦ ⟨𝟙 a.base, t a⟩, fun a b f ↦ Hom.ext' ((Category.comp_id f.base).trans
    (Category.id_comp f.base).symm) (congrArg MapOver.hom (compOver_eq_of_induced (φ ≫ ψ)
      (m₁ := inducedMapOver (φ ≫ ψ) f.map) (n₁ := t b) (m₂ := t a)
      (n₂ := inducedMapOver ψ (inducedMapOver φ f.map)) (f := C ◁ f.base) (by simp) (by simp) ?_))⟩,
    fun a ↦ rfl⟩
  rw [toInducedAlong_inducedMapOver_assoc, ht, reassoc_of% ht a, toInducedAlong_inducedMapOver,
    toInducedAlong_inducedMapOver_assoc]

/-- **Inverse images of line bundles** along extensions of the structure group in two steps. -/
theorem nonempty_pullbackAlong_comp (h : φ ≫ ψ = χ) {L : StackModule (toBase : Bun C G'' ⥤ _)}
    (hL : L.IsLineBundle) :
    Nonempty ((L.pullbackAlong (π' := toBase) (inducedBundle C ψ) rfl).pullbackAlong (π' := toBase)
      (inducedBundle C φ) rfl ≅ L.pullbackAlong (π' := toBase) (inducedBundle C χ) rfl) := by
  obtain ⟨τ, hτ⟩ := exists_inducedBundle_comp (C := C) h
  exact nonempty_pullbackAlong_iso (q := toBase) hL (F := inducedBundle C χ)
    (F' := inducedBundle C φ ⋙ inducedBundle C ψ) rfl rfl τ fun a ↦ congrArg (𝟙 _ ≫ ·) (hτ a)

end

variable {k : Type u} [Field k] {C G G' G'' : Over (Spec (.of k))} [GrpObj G] [GrpObj G']
  [GrpObj G''] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
  [IsAffineHom G''.hom] [Flat G''.hom] [LocallyOfFinitePresentation G''.hom] {φ : G ⟶ G'}
  {ψ : G' ⟶ G''} [IsMonHom φ] [IsMonHom ψ]

/-- Inverse images of line bundles along extensions of the structure group with trivial
composite. -/
theorem nonempty_pullbackAlong_comp_const (h : φ ≫ ψ = toUnit G ≫ MonObj.one)
    {L : StackModule (toBase : Bun C G'' ⥤ _)} (hL : L.IsLineBundle) :
    Nonempty ((L.pullbackAlong (π' := toBase) (inducedBundle C ψ) rfl).pullbackAlong (π' := toBase)
      (inducedBundle C φ) rfl ≅
        const toBase (Scheme.Modules.structureModule (Spec (.of k)))) := by
  obtain ⟨t, ht⟩ := exists_hom_trivialPoint (C := C) h
  have hO := isLocallyFreeOfRank_one_structureModule (Spec (.of k))
  obtain ⟨u⟩ := nonempty_iso_of_field (hL.isLocallyFree (trivialPoint C G''))
    ((isLineBundle_const (toBase : Bun C G'' ⥤ _) hO).isLocallyFree (trivialPoint C G''))
  exact nonempty_pullbackAlong_iso_const hL hO (F := inducedBundle C φ ⋙ inducedBundle C ψ) rfl t ht
    u

end ClassicalLanglands.Bun
