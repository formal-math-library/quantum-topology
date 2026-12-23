/-
Bundles of a product of groups with a fixed second factor.
-/
import Canon.Lemmas.FurtherProofs.BundleProducts.BunProduct

/-!
# Pairs with a fixed bundle

Let a group be the product of `G₁` and `G₂`, and let `φ` be a homomorphism from it to `G₃`.  With a
fixed bundle `Q` of `G₂` every family of bundles of `G₁` gives one of `G₃` over the same base: the
family induced along `φ` from its pairs with `Q`.  For the tensor product of matrices this is the
tensor product with `Q`.

## Main definitions

* `ClassicalLanglands.Bun.image`: a map of stacks on families.

## Main results

* `ClassicalLanglands.Bun.exists_family_of_factor`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard StatementNotions

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} {C G G₁ G₂ G₃ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂] [GrpObj G₃]

/-- The families of a second group, over the same bases, that belong to those of a first one. -/
abbrev image (E : ∀ a : Bun C G₁, SchemeTorsor G₃ (C ⊗ a.base)) (a : Bun C G₁) : Bun C G₃ :=
  ⟨a.base, E a⟩

variable (π₁ : G ⟶ G₁) (π₂ : G ⟶ G₂) (φ : G ⟶ G₃) [IsMonHom π₁] [IsMonHom π₂] [IsMonHom φ]
  [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom]
  [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]
  [IsAffineHom G₃.hom] [Flat G₃.hom] [LocallyOfFinitePresentation G₃.hom]

/-- **The families induced from pairs with a fixed bundle `Q`**, with their maps.  A bundle of the
product with maps to a member and to `Q` induces that of the member. -/
theorem exists_family_of_factor [IsIso (lift π₁ π₂)] {Q : Bun C G₂} (hQ : IsTerminal Q.base) :
    ∃ E : ∀ a : Bun C G₁, SchemeTorsor G₃ (C ⊗ a.base),
      (∀ {a b : Bun C G₁} (f : a ⟶ b),
        ∃ f' : image E a ⟶ image E b, f'.base = f.base) ∧
      ∀ {a : Bun C G₁} {w : Bun C G} (m : (inducedBundle C π₁).obj w ⟶ a),
        ((inducedBundle C π₂).obj w ⟶ Q) →
          ∃ f : (inducedBundle C φ).obj w ⟶ image E a, f.base = m.base := by
  have key (a : Bun C G₁) : ∃ (E : SchemeTorsor G (C ⊗ a.base))
      (q₁ : (inducedBundle C π₁).obj ⟨a.base, E⟩ ⟶ a)
      (q₂ : (inducedBundle C π₂).obj ⟨a.base, E⟩ ⟶ Q), q₁.base = 𝟙 a.base ∧
        IsPair (p := (toBase : Bun C G ⥤ _)) (p₁ := toBase) (p₂ := toBase)
          (F₁ := inducedBundle C π₁) (F₂ := inducedBundle C π₂) rfl rfl q₁ q₂ := by
    obtain ⟨E, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inducedAlong_pair π₁ π₂
      (a.torsor.pullback (C ◁ 𝟙 a.base)) (Q.torsor.pullback (C ◁ hQ.from a.base))
    let q₁ : (inducedBundle C π₁).obj ⟨a.base, E⟩ ⟶ a :=
      ⟨𝟙 _, (MapOver.ofIso e₁).compOver (.ofPullback _ _) (Category.id_comp _)⟩
    let q₂ : (inducedBundle C π₂).obj ⟨a.base, E⟩ ⟶ Q :=
      ⟨hQ.from _, (MapOver.ofIso e₂).compOver (.ofPullback _ _) (Category.id_comp _)⟩
    exact ⟨E, q₁, q₂, rfl, isPair ⟨BinaryFan.IsLimit.mk _ (fun f _ => f)
      (fun f _ => Category.comp_id f) (fun _ _ => hQ.hom_ext _ _)
      fun f _ g h _ => (Category.comp_id g).symm.trans h⟩⟩
  choose E q₁ q₂ hb hq using key
  refine ⟨fun a => inducedAlong φ (E a), fun {a b} f => ?_, fun {a w} m n => ?_⟩
  · obtain ⟨m, ⟨h, -⟩, -⟩ := (hq b).existsUnique_hom (b := ⟨a.base, E a⟩) (q₁ a ≫ f) (q₂ a)
    refine ⟨(inducedBundle C φ).map m, (Category.comp_id m.base).symm.trans ?_⟩
    exact (congrArg (m.base ≫ ·) (hb b).symm).trans ((congrArg Hom.base h).trans
      ((congrArg (· ≫ f.base) (hb a)).trans (Category.id_comp f.base)))
  · obtain ⟨m', ⟨h, -⟩, -⟩ := (hq a).existsUnique_hom m n
    exact ⟨(inducedBundle C φ).map m', (Category.comp_id m'.base).symm.trans
      ((congrArg (m'.base ≫ ·) (hb a).symm).trans (congrArg Hom.base h))⟩

end ClassicalLanglands.Bun
