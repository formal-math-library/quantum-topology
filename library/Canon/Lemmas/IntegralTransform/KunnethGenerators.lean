import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Exterior products of generators generate

The step by which a product of perfect stacks is compactly generated. An object `N` of the
product without maps from exterior products of generators has zero pushforwards of
`N ⊗ P₂ b'` to the first factor; restricting to a chart of that factor turns this, by base
change, into the vanishing of maps from each generator `b` of the second factor to the
pushforward of `N`, so `N` vanishes as soon as these pushforwards detect zero objects.
-/

universe v v₁ v₂ u u₁ u₂ w w' t

open CategoryTheory Limits MonoidalCategory

namespace IntegralTransform

/-- If the morphisms out of a generator are all zero, they form a subsingleton. -/
theorem subsingleton_of_forall_eq_zero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Y : C} (h : ∀ f : X ⟶ Y, f = 0) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => (h f).trans (h g).symm⟩

variable {D₁ : Type u₁} [Category.{v₁} D₁] [HasZeroMorphisms D₁]
  {D₂ : Type u₂} [Category.{v₂} D₂] [MonoidalCategory D₂] [HasZeroMorphisms D₂]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [HasZeroMorphisms D]
  {P₁ : D₁ ⥤ D} {Q₁ : D ⥤ D₁} {P₂ : D₂ ⥤ D} [P₂.Monoidal]
  {ι : Type t} {A E : ι → Type w} [∀ i, Category.{w'} (A i)] [∀ i, MonoidalCategory (A i)]
  [∀ i, Category.{w'} (E i)] [∀ i, MonoidalCategory (E i)]
  {r : ∀ i, D₁ ⥤ A i} {ρ : ∀ i, D ⥤ E i} [∀ i, (ρ i).Monoidal]
  {W : ∀ i, A i ⥤ E i} [∀ i, (W i).Monoidal] {c : ∀ i, E i ⥤ A i} {q : ∀ i, E i ⥤ D₂}

/-- Exterior products of generators generate: an object without maps from `P₁ a ⊗ P₂ b` for
generators `a` and dualisable generators `b` is zero, given base change to charts of the first
factor on which restriction followed by pushforward to the second factor detects zero objects. -/
theorem isZero_of_forall_exterior (adj₁ : P₁ ⊣ Q₁) (adjW : ∀ i, W i ⊣ c i)
    (adjq : ∀ i, P₂ ⋙ ρ i ⊣ q i) (bc : ∀ i, Q₁ ⋙ r i ≅ ρ i ⋙ c i)
    (G₁ : ObjectProperty D₁) (hG₁ : ∀ a, G₁.rightOrthogonal a → IsZero a)
    (G₂ : ObjectProperty D₂) (hG₂ : ∀ b, G₂.rightOrthogonal b → IsZero b)
    (hdual : ∀ b, G₂ b → ∃ b', Nonempty (ExactPairing b b'))
    (hr : ∀ i (a : D₁), IsZero a → IsZero ((r i).obj a)) (N : D)
    (hdetect : (∀ i, IsZero ((q i).obj ((ρ i).obj N))) → IsZero N)
    (hN : ∀ a b, G₁ a → G₂ b → ∀ f : P₁.obj a ⊗ P₂.obj b ⟶ N, f = 0) : IsZero N := by
  refine hdetect fun i => hG₂ _ fun b f hb => ?_
  obtain ⟨b', ⟨p⟩⟩ := hdual b hb
  let _ := p
  let _ := Functor.Monoidal.mapExactPairing P₂ b b'
  let _ := Functor.Monoidal.mapExactPairing (P₂ ⋙ ρ i) b b'
  have hQ : IsZero (Q₁.obj (N ⊗ P₂.obj b')) := hG₁ _ fun a g ha => by
    have := subsingleton_of_forall_eq_zero (hN a b ha hb)
    have : Subsingleton (P₁.obj a ⟶ N ⊗ P₂.obj b') :=
      (tensorRightHomEquiv (P₁.obj a) (P₂.obj b) (P₂.obj b') N).symm.injective.subsingleton
    exact (adj₁.homEquiv a _).symm.injective (Subsingleton.elim _ _)
  have hc : IsZero ((c i).obj ((ρ i).obj (N ⊗ P₂.obj b'))) :=
    (hr i _ hQ).of_iso ((bc i).app _).symm
  have : Subsingleton (𝟙_ (A i) ⟶ (c i).obj ((ρ i).obj (N ⊗ P₂.obj b'))) :=
    ⟨fun g h => hc.eq_of_tgt g h⟩
  have : Subsingleton ((ρ i).obj (P₂.obj b) ⟶ (ρ i).obj N) :=
    ((λ_ _).homFromEquiv.symm.trans <| (tensorRightHomEquiv (𝟙_ (E i)) ((P₂ ⋙ ρ i).obj b)
      ((P₂ ⋙ ρ i).obj b') ((ρ i).obj N)).trans <|
      (Functor.Monoidal.μIso (ρ i) N (P₂.obj b')).homToEquiv.trans <|
      (Functor.Monoidal.εIso (W i)).homFromEquiv.trans ((adjW i).homEquiv _ _)).injective.subsingleton
  exact ((adjq i).homEquiv b _).symm.injective
    (Subsingleton.elim (α := (ρ i).obj (P₂.obj b) ⟶ (ρ i).obj N) _ _)

end IntegralTransform
