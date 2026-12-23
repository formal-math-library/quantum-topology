import Canon.Lemmas.IntegralTransform.BaseChange.Mate
import Canon.Lemmas.IntegralTransform.BaseChange.Pointwise

/-!
# Base change for functors of quasicategories

The two steps of the proof of base change for pushforwards, read in the homotopy 2-category of
quasicategories.  For squares of left adjoints between quasicategories the base-change map is
invertible

* as soon as it is invertible at objects that generate the source under colimits, when all four
  functors in it preserve these colimits (the affine case);
* as soon as it is so after restriction along a jointly conservative family of functors, which
  have invertible base-change maps themselves (the passage to the general case by a cover of the
  target).
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatDescent (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- A composite of maps that preserve colimits of a shape preserves them. -/
theorem preservesColimitsOfShape_comp {A B C : SSet.QCat.{u}} {K : SSet.{u}} {f : A ⟶ B}
    {g : B ⟶ C} (hf : PreservesColimitsOfShape K f.hom) (hg : PreservesColimitsOfShape K g.hom) :
    PreservesColimitsOfShape K (f ≫ g).hom := fun h x hh => hg _ _ (hf h x hh)

open scoped CategoryTheory.Bicategory

variable {a b c d : SSet.QCat.{u}} {g₁ : a ⟶ c} {h₁ : b ⟶ d} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
  {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : Bicategory.Adjunction l₁ r₁)
  (adj₂ : Bicategory.Adjunction l₂ r₂) (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁)

/-- **Base change on generators.**  When the pushforwards and the vertical functors preserve
colimits, the base-change map is invertible as soon as it is so at generators. -/
theorem isIso_mateEquiv_of_generators (W : Set SSet.{u}) (G : Set (b.obj _⦋0⦌))
    (hgen : ∀ P : Set (b.obj _⦋0⦌), G ⊆ P →
      (∀ K ∈ W, ∀ (c : K ⊗ Δ[1] ⟶ b.obj) (x : b.obj _⦋0⦌), IsColimitCocone c x →
        (∀ k, (ι₀ ≫ c).app _ k ∈ P) → x ∈ P) → ∀ x, x ∈ P)
    (hg₁ : ∀ K ∈ W, PreservesColimitsOfShape K g₁.hom)
    (hh₁ : ∀ K ∈ W, PreservesColimitsOfShape K h₁.hom)
    (hr₁ : ∀ K ∈ W, PreservesColimitsOfShape K r₁.hom)
    (hr₂ : ∀ K ∈ W, PreservesColimitsOfShape K r₂.hom)
    (hm : ∀ x ∈ G, IsIso (Bicategory.whiskerLeft (pointMap x)
      (Bicategory.mateEquiv adj₁ adj₂ α))) :
    IsIso (Bicategory.mateEquiv adj₁ adj₂ α) :=
  isIso_of_generators _ W G hgen
    (fun K hK => preservesColimitsOfShape_comp (hr₁ K hK) (hg₁ K hK))
    (fun K hK => preservesColimitsOfShape_comp (hh₁ K hK) (hr₂ K hK)) hm

/-- **Base change is local on the target.**  If the restrictions `g₂ i` are jointly conservative,
each has an invertible base-change map and so does its pasting with `α`, then the base-change
map of `α` is invertible. -/
theorem isIso_mateEquiv_of_jointlyConservative {ι : Type w} {e f : ι → SSet.QCat.{u}}
    {g₂ : ∀ i, c ⟶ e i} {h₂ : ∀ i, d ⟶ f i} {l₃ : ∀ i, e i ⟶ f i} {r₃ : ∀ i, f i ⟶ e i}
    (adj₃ : ∀ i, Bicategory.Adjunction (l₃ i) (r₃ i))
    (hcons : ∀ ⦃x y : c.obj _⦋0⦌⦄ (s : Edge x y),
      (∀ i, IsInvertibleEdge (s.map (g₂ i).hom)) → IsInvertibleEdge s)
    (β : ∀ i, g₂ i ≫ l₃ i ⟶ l₂ ≫ h₂ i)
    (hβ : ∀ i, IsIso (Bicategory.mateEquiv adj₂ (adj₃ i) (β i)))
    (hαβ : ∀ i, IsIso (Bicategory.mateEquiv adj₁ (adj₃ i)
      (Bicategory.leftAdjointSquare.vcomp α (β i)))) :
    IsIso (Bicategory.mateEquiv adj₁ adj₂ α) :=
  Bicategory.isIso_mateEquiv_of_family adj₁ adj₂ α adj₃
    (fun _ _ γ hγ => isIso_of_forall_whiskerRight g₂ hcons γ hγ) β hβ hαβ

end InfinityCat.TwoCells
