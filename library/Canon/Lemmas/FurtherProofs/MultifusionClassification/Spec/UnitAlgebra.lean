import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.WittGroup.LocalFactor

/-!
# The algebra that represents the morphisms to the unit along a monoidal functor

Let `F : C ⥤ D` be a monoidal functor and let `e : F A ⟶ 𝟙` represent the functor
`X ↦ Hom(F X, 𝟙)`, so that `A` is the value at `𝟙` of the right adjoint of `F`.

* `exists_monObj`: `A` is an algebra and `e` is multiplicative and unital.
* `isCommMonObj`: `A` is commutative when `F` is braided.
* `bijective_map_evalAt`: when the objects of `C` have duals, the functor from the free
  `A`-modules to `D` that extends `F` is fully faithful.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory TensorCat

open scoped MonObj

namespace FurtherProofs.MultifusionClassification

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A : C} (e : F.obj A ⟶ 𝟙_ D)

/-- An object that represents the morphisms to the unit along a monoidal functor is an algebra
with a multiplicative and unital universal morphism. -/
theorem exists_monObj (he : ∀ X : C, Function.Bijective fun g : X ⟶ A => F.map g ≫ e) :
    ∃ _ : MonObj A, Functor.LaxMonoidal.ε F ≫ F.map η[A] ≫ e = 𝟙 (𝟙_ D) ∧
      Functor.LaxMonoidal.μ F A A ≫ F.map μ[A] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom := by
  obtain ⟨o, ho⟩ := (he (𝟙_ C)).2 (Functor.OplaxMonoidal.η F)
  obtain ⟨m, hm⟩ := (he (A ⊗ A)).2
    (Functor.OplaxMonoidal.δ F A A ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom)
  dsimp only at ho hm
  have ho' : Functor.LaxMonoidal.ε F ≫ F.map o ≫ e = 𝟙 (𝟙_ D) := by
    rw [ho, Functor.Monoidal.ε_η]
  have hm' : Functor.LaxMonoidal.μ F A A ≫ F.map m ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom := by
    rw [hm, Functor.Monoidal.μ_δ_assoc]
  refine ⟨{ one := o, mul := m, one_mul := ?_, mul_one := ?_, mul_assoc := ?_ }, ho', hm'⟩
  · apply (he _).1
    dsimp only
    rw [← cancel_epi (Functor.LaxMonoidal.μ F (𝟙_ C) A),
      ← cancel_epi (Functor.LaxMonoidal.ε F ▷ F.obj A), Functor.map_comp, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_left_assoc, hm', ← Functor.LaxMonoidal.left_unitality_assoc,
      MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc, ho']
    monoidal
  · apply (he _).1
    dsimp only
    rw [← cancel_epi (Functor.LaxMonoidal.μ F A (𝟙_ C)),
      ← cancel_epi (F.obj A ◁ Functor.LaxMonoidal.ε F), Functor.map_comp, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_right_assoc, hm',
      ← Functor.LaxMonoidal.right_unitality_assoc, MonoidalCategory.tensorHom_def',
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ho']
    monoidal
  · apply (he _).1
    dsimp only
    have h₁ : ∀ {X : D} (p : X ⟶ F.obj A), p ▷ F.obj A ≫ (e ⊗ₘ e) =
        (p ≫ e) ▷ F.obj A ≫ 𝟙_ D ◁ e := fun p => by
      rw [MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc]
    have h₂ : ∀ {X : D} (p : X ⟶ F.obj A), F.obj A ◁ p ≫ (e ⊗ₘ e) =
        e ▷ X ≫ 𝟙_ D ◁ (p ≫ e) := fun p => by
      rw [MonoidalCategory.tensorHom_def, whisker_exchange_assoc,
        MonoidalCategory.whiskerLeft_comp]
    rw [← cancel_epi (Functor.LaxMonoidal.μ F (A ⊗ A) A),
      ← cancel_epi (Functor.LaxMonoidal.μ F A A ▷ F.obj A), Functor.map_comp, Functor.map_comp,
      Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_left_assoc, hm', Functor.LaxMonoidal.associativity_assoc,
      ← Functor.LaxMonoidal.μ_natural_right_assoc, hm', ← comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h₁, reassoc_of% h₂, Category.assoc,
      hm', MonoidalCategory.tensorHom_def]
    monoidal

end Algebra

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {D : Type u'}
  [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided] {A : C}
  [MonObj A] (e : F.obj A ⟶ 𝟙_ D)

/-- The algebra that represents the morphisms to the unit along a braided functor is
commutative. -/
theorem isCommMonObj (he : Function.Injective fun g : A ⊗ A ⟶ A => F.map g ≫ e)
    (hm : Functor.LaxMonoidal.μ F A A ≫ F.map μ[A] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom) :
    IsCommMonObj A where
  mul_comm := by
    apply he
    dsimp only
    rw [← cancel_epi (Functor.LaxMonoidal.μ F A A), Functor.map_comp, Category.assoc,
      Functor.LaxBraided.braided_assoc, hm, ← BraidedCategory.braiding_naturality_assoc,
      braiding_tensorUnit_left]
    monoidal

end Braided

section FullyFaithful

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A : C} (e : F.obj A ⟶ 𝟙_ D)

/-- The evaluation of the free module on the unit. -/
theorem map_leftUnitor_comp :
    F.map (λ_ A).hom ≫ e = FreeMod.evalAt F e (𝟙_ C) ≫ Functor.OplaxMonoidal.η F := by
  rw [Functor.Monoidal.map_leftUnitor, FreeMod.evalAt, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, ← leftUnitor_naturality, ← rightUnitor_naturality,
    whisker_exchange_assoc, unitors_equal]

/-- The evaluation of the free module on the unit, as a morphism from the algebra. -/
theorem map_leftUnitor_inv_evalAt :
    F.map (λ_ A).inv ≫ FreeMod.evalAt F e (𝟙_ C) = e ≫ Functor.LaxMonoidal.ε F := by
  rw [← cancel_epi (F.map (λ_ A).hom), ← cancel_mono (Functor.OplaxMonoidal.η F)]
  simp [← map_leftUnitor_comp]

/-- The mate `W' ⊗ V ⟶ A` of a morphism `h : V ⟶ W ⊗ A`, followed by the evaluation of `A`, is
`F h` with its factor `A` evaluated, paired with the dual `W'` of `W`. -/
theorem map_mate_comp {V W W' : C} [ExactPairing W W'] (h : V ⟶ W ⊗ A) :
    Functor.LaxMonoidal.μ F W' V ≫ F.map ((tensorLeftHomEquiv V W W' A).symm h) ≫ e =
      F.obj W' ◁ (F.map h ≫ FreeMod.evalAt F e W) ≫ Functor.LaxMonoidal.μ F W' W ≫
        F.map (ε_ W W') ≫ Functor.OplaxMonoidal.η F := by
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, Functor.map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc, map_leftUnitor_comp F e,
    FreeMod.map_whiskerRight_evalAt_assoc,
    FreeMod.μ_associator_inv_evalAt_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- When the objects of the source have duals, the functor from the free modules over the algebra
that represents the morphisms to the unit to the target is fully faithful. -/
theorem bijective_map_evalAt (he : ∀ X : C, Function.Bijective fun g : X ⟶ A => F.map g ≫ e)
    (V : C) {W W' : C} [ExactPairing W W'] :
    Function.Bijective fun h : V ⟶ W ⊗ A => F.map h ≫ FreeMod.evalAt F e W := by
  let _ : ExactPairing (F.obj W) (F.obj W') := Functor.Monoidal.mapExactPairing F W W'
  have hinj : Function.Injective fun f : F.obj V ⟶ F.obj W => F.obj W' ◁ f ≫
      Functor.LaxMonoidal.μ F W' W ≫ F.map (ε_ W W') ≫ Functor.OplaxMonoidal.η F := by
    intro f g hfg
    have h : ∀ f : F.obj V ⟶ F.obj W,
        (tensorLeftHomEquiv (F.obj V) (F.obj W) (F.obj W') (𝟙_ D)).symm (f ≫ (ρ_ _).inv) =
          F.obj W' ◁ f ≫ ε_ (F.obj W) (F.obj W') := fun f => by
      simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
      monoidal
    exact (cancel_mono (ρ_ (F.obj W)).inv).1
      ((tensorLeftHomEquiv _ _ _ _).symm.injective ((h f).trans (hfg.trans (h g).symm)))
  have hcomp : Function.Bijective fun h : V ⟶ W ⊗ A =>
      Functor.LaxMonoidal.μ F W' V ≫ F.map ((tensorLeftHomEquiv V W W' A).symm h) ≫ e :=
    (Iso.homFromEquiv (Functor.Monoidal.μIso F W' V)).symm.bijective.comp
      ((he _).comp (tensorLeftHomEquiv V W W' A).symm.bijective)
  simp only [map_mate_comp] at hcomp
  refine ⟨fun h h' hh => hcomp.1 ?_, fun f => ?_⟩
  · exact congrArg (fun t => F.obj W' ◁ t ≫ _) hh
  · obtain ⟨h, hh⟩ := hcomp.2 (F.obj W' ◁ f ≫ _)
    exact ⟨h, hinj hh⟩

end FullyFaithful

end FurtherProofs.MultifusionClassification
