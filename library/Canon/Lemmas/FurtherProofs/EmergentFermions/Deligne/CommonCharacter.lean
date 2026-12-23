import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Character
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.UnitAlgebra
import Canon.Lemmas.TensorCat.Stability.Bending
import Canon.Lemmas.TensorCat.UnitPairing

/-!
# Characters of the images of an algebra under two functors

Let `F` and `F'` be braided functors from a fusion category to fusion categories that are like super
vector spaces: every simple object is the unit or has self-braiding `-1`. Then one algebra
represents the morphisms to the unit after both functors, by characters of its two images.

## Main results

* `FurtherProofs.EmergentFermions.IsCharacter`: characters of the image of an algebra.
* `FurtherProofs.EmergentFermions.exists_character_bijective`: the algebra.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FurtherProofs.MultifusionClassification
open scoped MonObj Obj

namespace FurtherProofs.EmergentFermions

/-- A point `s` of an object gives a functional on its dual. The coevaluation followed by a
functional `f` and this one is the value of `f` at `s`. -/
theorem coevaluation_tensorHom {P : Type u} [Category.{v} P] [MonoidalCategory P] (V W : P)
    [ExactPairing V W] (s : 𝟙_ P ⟶ V) (f : V ⟶ 𝟙_ P) :
    η_ V W ≫ (f ⊗ₘ ((ρ_ W).inv ≫ W ◁ s ≫ ε_ V W)) ≫ (λ_ (𝟙_ P)).hom = s ≫ f := by
  have h : η_ V W ≫ V ◁ ((ρ_ W).inv ≫ W ◁ s ≫ ε_ V W) = s ≫ (ρ_ V).inv := by
    calc _ = 𝟙 _ ⊗≫ (η_ V W ▷ 𝟙_ P ≫ (V ⊗ W) ◁ s) ⊗≫ V ◁ ε_ V W := by monoidal
      _ = 𝟙 _ ⊗≫ s ⊗≫ (η_ V W ▷ V ≫ (α_ V W V).hom ≫ V ◁ ε_ V W) := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        monoidal
  rw [MonoidalCategory.tensorHom_def', Category.assoc, reassoc_of% h]
  monoidal

section Character

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {P : Type u₁} [Category.{v₁} P]
  [MonoidalCategory P] (F : E ⥤ P) [F.Monoidal] {A : E} [MonObj A]

/-- A morphism of algebras from the image of `A` to the unit. -/
structure IsCharacter (e : F.obj A ⟶ 𝟙_ P) : Prop where
  one : Functor.LaxMonoidal.ε F ≫ F.map η[A] ≫ e = 𝟙 (𝟙_ P)
  mul : Functor.LaxMonoidal.μ F A A ≫ F.map μ[A] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ P)).hom

variable {F} {e : F.obj A ⟶ 𝟙_ P}

/-- The value of a character on a product. -/
theorem IsCharacter.map_mul (h : IsCharacter F e) {X Y : E} (q : 𝟙_ E ⟶ X ⊗ Y) (g : X ⟶ A)
    (g' : Y ⟶ A) : Functor.LaxMonoidal.ε F ≫ F.map (q ≫ (g ⊗ₘ g') ≫ μ[A]) ≫ e =
      (Functor.LaxMonoidal.ε F ≫ F.map q ≫ Functor.OplaxMonoidal.δ F X Y) ≫
        ((F.map g ≫ e) ⊗ₘ (F.map g' ≫ e)) ≫ (λ_ (𝟙_ P)).hom := by
  rw [← tensorHom_comp_tensorHom, Category.assoc (F.map g ⊗ₘ F.map g'), ← h.mul,
    Functor.LaxMonoidal.μ_natural_assoc]
  simp only [Category.assoc, Functor.map_comp, Functor.Monoidal.δ_μ_assoc]

variable {P' : Type u₂} [Category.{v₂} P'] [MonoidalCategory P'] {F' : E ⥤ P'} [F'.Monoidal]
  {e' : F'.obj A ⟶ 𝟙_ P'}

/-- Let a character represent the morphisms to the unit after `F`. If it has a section on some
elements of the algebra, then any other character after any other functor has one on them. -/
theorem IsCharacter.exists_section (h : IsCharacter F e) (h' : IsCharacter F' e')
    (he : ∀ X : E, Function.Bijective fun g : X ⟶ A => F.map g ≫ e) {X Y : E} [ExactPairing X Y]
    {g : X ⟶ A} {s : 𝟙_ P ⟶ F.obj X} (hs : s ≫ F.map g ≫ e = 𝟙 _) :
    ∃ s' : 𝟙_ P' ⟶ F'.obj X, s' ≫ F'.map g ≫ e' = 𝟙 _ := by
  let _ := Functor.Monoidal.mapExactPairing F X Y
  obtain ⟨g', hg'⟩ := (he Y).2 ((ρ_ (F.obj Y)).inv ≫ F.obj Y ◁ s ≫ ε_ (F.obj X) (F.obj Y))
  have hη : η_ X Y ≫ (g ⊗ₘ g') ≫ μ[A] = η[A] := (he _).1 ((cancel_epi
    (Functor.LaxMonoidal.ε F)).1 ((h.map_mul _ g g').trans (Eq.trans (by
      rw [show F.map g' ≫ e = _ from hg']
      exact coevaluation_tensorHom (F.obj X) (F.obj Y) s (F.map g ≫ e)) (hs.trans h.one.symm))))
  refine ⟨(Functor.LaxMonoidal.ε F' ≫ F'.map (η_ X Y) ≫ Functor.OplaxMonoidal.δ F' X Y) ≫
    F'.obj X ◁ (F'.map g' ≫ e') ≫ (ρ_ _).hom, Eq.trans ?_ h'.one⟩
  rw [← hη, h'.map_mul, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  monoidal

/-- A character after two functors, the second fully faithful, is one after the first. -/
theorem IsCharacter.exists_of_comp {G : P ⥤ P'} [G.Monoidal] [G.Full] [G.Faithful]
    {d : (F ⋙ G).obj A ⟶ 𝟙_ P'} (h : IsCharacter (F ⋙ G) d)
    (hd : ∀ X : E, Function.Bijective fun g : X ⟶ A => (F ⋙ G).map g ≫ d) :
    ∃ e : F.obj A ⟶ 𝟙_ P, IsCharacter F e ∧
      ∀ X : E, Function.Bijective fun g : X ⟶ A => F.map g ≫ e := by
  obtain ⟨e, he⟩ := G.map_surjective (d ≫ Functor.LaxMonoidal.ε G)
  have h₁ : ∀ {X : E} (g : X ⟶ A), G.map (F.map g ≫ e) =
      ((F ⋙ G).map g ≫ d) ≫ Functor.LaxMonoidal.ε G := fun g => by
    rw [G.map_comp, he, Category.assoc]
    rfl
  refine ⟨e, ⟨G.map_injective ?_, G.map_injective ?_⟩, fun X => ⟨fun g g' hg => (hd X).1 ?_,
    fun f => ?_⟩⟩
  · rw [← cancel_epi (Functor.LaxMonoidal.ε G), G.map_comp, h₁]
    have := h.one
    rw [Functor.LaxMonoidal.comp_ε, Category.assoc] at this
    simpa using this =≫ Functor.LaxMonoidal.ε G
  · rw [← cancel_epi (Functor.LaxMonoidal.μ G _ _), G.map_comp, h₁]
    have := h.mul
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at this
    have h₂ := this =≫ Functor.LaxMonoidal.ε G
    simp only [Category.assoc] at h₂ ⊢
    rw [h₂, G.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc, he, ← tensorHom_comp_tensorHom]
    rw [tensorHom_def' (Functor.LaxMonoidal.ε G), Category.assoc, Category.assoc,
      ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]
  · exact (cancel_mono (Functor.LaxMonoidal.ε G)).1 ((h₁ g).symm.trans ((congrArg G.map hg).trans
      (h₁ g')))
  · obtain ⟨g, hg⟩ := (hd X).2 (G.map f ≫ Functor.OplaxMonoidal.η G)
    refine ⟨g, G.map_injective ((h₁ g).trans ?_)⟩
    dsimp only at hg
    rw [hg]
    simp

end Character

section Fusion

variable (k : Type w) [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {P : Type u₁} [Category.{v₁} P] [Preadditive P] [Linear k P]

/-- The morphisms to `Y` that a morphism from the image of `A` gives, as a linear map. -/
def mapCompLinearMap (F : E ⥤ P) [F.Additive] [F.Linear k] {A : E} {Y : P} (e : F.obj A ⟶ Y)
    (X : E) : (X ⟶ A) →ₗ[k] (F.obj X ⟶ Y) :=
  Linear.rightComp k _ e ∘ₗ F.mapLinearMap k

variable [IsAlgClosed k] [MonoidalCategory E] [BraidedCategory E] [IsFusion k E]
  [MonoidalCategory P] [BraidedCategory P] [IsFusion k P] {P' : Type u₂} [Category.{v₂} P']
  [Preadditive P'] [Linear k P'] [MonoidalCategory P'] [BraidedCategory P'] [IsFusion k P']
  (F : E ⥤ P) [F.Braided] [F.Additive] [F.Linear k] (F' : E ⥤ P') [F'.Braided] [F'.Additive]

/-- The algebra that represents the morphisms to the unit after `F` has a character after `F'`, and
this separates the morphisms to the algebra. -/
theorem exists_character_injective (h2 : (2 : k) ≠ 0)
    (hP' : ∀ (S : P') [Simple S], Nonempty (S ≅ 𝟙_ P') ∨ (β_ S S).hom = -𝟙 (S ⊗ S)) :
    ∃ (A : E) (_ : MonObj A) (e : F.obj A ⟶ 𝟙_ P) (e' : F'.obj A ⟶ 𝟙_ P'),
      IsCharacter F e ∧ IsCharacter F' e' ∧
        (∀ X, Function.Bijective fun g : X ⟶ A => F.map g ≫ e) ∧
          ∀ X, Function.Injective fun g : X ⟶ A => F'.map g ≫ e' := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P')
  have := IsMultitensor.monoidalLinear (k := k) (C := P')
  have := IsFusion.simple_unit k E
  have := IsFusion.simple_unit k P
  have := IsFusion.simple_unit k P'
  have := IsLocallyFinite.hasKernels k E
  have := fun X Y : P => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨A, ψ, hψ, hnat⟩ := exists_bijective_of_isSemisimple k F (𝟙_ P)
  let e : F.obj A ⟶ 𝟙_ P := ψ A (𝟙 A)
  have he : ∀ X : E, Function.Bijective fun g : X ⟶ A => F.map g ≫ e := fun X => by
    have h1 : (fun g : X ⟶ A => F.map g ≫ e) = ψ X := funext fun g => by
      rw [← hnat, Category.comp_id]
    exact h1 ▸ hψ X
  obtain ⟨_, he₁, he₂⟩ := exists_monObj F e he
  have := isCommMonObj F e (he _).1 he₂
  have hη : η[A] ≠ 0 := fun h => by
    rw [h, F.map_zero, zero_comp, comp_zero] at he₁
    exact id_nonzero _ he₁.symm
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k A) hη
  have hη' : η[F'.obj A] ≠ 0 := fun h => by
    have h1 : η[F'.obj A] ≫ F'.map r ≫ Functor.OplaxMonoidal.η F' = 𝟙 _ := by
      rw [Functor.obj.η_def, Category.assoc, ← Functor.map_comp_assoc, hr]
      simp
    rw [h, zero_comp] at h1
    exact id_nonzero _ h1.symm
  obtain ⟨χ, hχ₁, hχ₂⟩ := exists_character k h2 hP' (F'.obj A) hη'
  have hχ : IsCharacter F' χ :=
    ⟨(Category.assoc _ _ _).symm.trans hχ₁, (Category.assoc _ _ _).symm.trans hχ₂⟩
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := E)
  refine ⟨A, _, e, χ, ⟨he₁, he₂⟩, hχ, he, fun X => (injective_iff_map_eq_zero
    ((Preadditive.rightComp _ χ).comp (F'.mapAddHom : (X ⟶ A) →+ _))).2 fun g hg => ?_⟩
  by_contra hg0
  obtain ⟨s, hs⟩ := exists_section_of_ne_zero_to_simple k (f := F.map g ≫ e)
    fun h => hg0 ((he X).1 (h.trans (by simp)))
  obtain ⟨s', hs'⟩ := IsCharacter.exists_section ⟨he₁, he₂⟩ hχ he (Y := Xᘁ) hs
  rw [show F'.map g ≫ χ = 0 from hg, comp_zero] at hs'
  exact id_nonzero _ hs'.symm

/-- **A common algebra for two functors.** Two braided functors from a fusion category to fusion
categories like super vector spaces have one algebra that represents the morphisms to the unit,
by a character of its image under each of them. -/
theorem exists_character_bijective [F'.Linear k] (h2 : (2 : k) ≠ 0)
    (hP : ∀ (S : P) [Simple S], Nonempty (S ≅ 𝟙_ P) ∨ (β_ S S).hom = -𝟙 (S ⊗ S))
    (hP' : ∀ (S : P') [Simple S], Nonempty (S ≅ 𝟙_ P') ∨ (β_ S S).hom = -𝟙 (S ⊗ S)) :
    ∃ (A : E) (_ : MonObj A) (e : F.obj A ⟶ 𝟙_ P) (e' : F'.obj A ⟶ 𝟙_ P'),
      IsCharacter F e ∧ IsCharacter F' e' ∧
        (∀ X, Function.Bijective fun g : X ⟶ A => F.map g ≫ e) ∧
          ∀ X, Function.Bijective fun g : X ⟶ A => F'.map g ≫ e' := by
  have := fun X Y : E => IsLocallyFinite.finite_hom (k := k) X Y
  have := fun X Y : P => IsLocallyFinite.finite_hom (k := k) X Y
  have := fun X Y : P' => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨A, _, e, e', h, h', he, he'⟩ := exists_character_injective k F F' h2 hP'
  obtain ⟨B, _, d, d', -, -, hd, hd'⟩ := exists_character_injective k F' F h2 hP
  refine ⟨A, _, e, e', h, h', he, fun X => ⟨he' X, ?_⟩⟩
  have h₁ := (LinearEquiv.ofBijective (mapCompLinearMap k F e X) (he X)).finrank_eq
  have h₂ := LinearMap.finrank_le_finrank_of_injective (f := mapCompLinearMap k F' e' X) (he' X)
  have h₃ := (LinearEquiv.ofBijective (mapCompLinearMap k F' d X) (hd X)).finrank_eq
  have h₄ := LinearMap.finrank_le_finrank_of_injective (f := mapCompLinearMap k F d' X) (hd' X)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := mapCompLinearMap k F' e' X)
    (le_antisymm h₂ (h₃.symm.trans_le (h₄.trans h₁.symm.le)))).1 (he' X)

end Fusion

end FurtherProofs.EmergentFermions
