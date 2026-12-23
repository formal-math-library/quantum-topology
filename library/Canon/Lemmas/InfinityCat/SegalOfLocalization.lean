import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Segal conditions from localizations of powers

Let `j` localize the nerve of a category `C` at a class `W` that contains the identities, and let
`l` localize the nerve of a finite power of `C` at the families of morphisms in `W`.  Functors out
of the target of `l` that restrict along `l` to the projections followed by `j` exhibit that target
as the power of the target of `j`, as products of localizations are localizations.

## Main results

* `InfinityCat.isEquivalence_toUnit_of_isLocalizationAt`: the empty power.
* `InfinityCat.isEquivalence_lift_of_isLocalizationAt`: the square.
* `InfinityCat.isEquivalence_lift₃_of_isLocalizationAt`: the cube.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- The identity is a localisation at a class of invertible edges. -/
theorem isLocalizationAt_id_of_invertible {X : SSet.{u}} {S : X _⦋1⦌ → Prop}
    (hS : ∀ e, S e → X.IsInvertibleEdge e) : IsLocalizationAt S (𝟙 X) := by
  refine ⟨fun e he => hS e he, fun E _ => ?_⟩
  have hpre : (MonoidalClosed.pre (𝟙 X)).app E = 𝟙 _ := by
    rw [MonoidalClosed.pre_id]
    rfl
  rw [hpre, CategoryTheory.Functor.map_id]
  refine ⟨inferInstanceAs (𝟭 _).Full, inferInstanceAs (𝟭 _).Faithful, fun G => ?_⟩
  refine ⟨fun _ e he => ?_, fun _ => ⟨hoObj G, ⟨Iso.refl _⟩⟩⟩
  obtain ⟨I⟩ := hS e he
  exact ⟨(I.map (homOfVertex G)).ofEq rfl⟩

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- The nerve of the square of a category is the square of the nerve. -/
def nervePiTwoIso : nerve (Fin 2 → C) ≅ nerve C ⊗ nerve C where
  hom := lift (nerveMap (Pi.eval (fun _ : Fin 2 => C) 0)) (nerveMap (Pi.eval (fun _ : Fin 2 => C) 1))
  inv := (nerveProdIso C C).inv ≫
    nerveMap (Functor.pi' (C := fun _ : Fin 2 => C) ![CategoryTheory.Prod.fst C C,
      CategoryTheory.Prod.snd C C])
  hom_inv_id := by
    rw [show lift (nerveMap (Pi.eval (fun _ : Fin 2 => C) 0))
        (nerveMap (Pi.eval (fun _ : Fin 2 => C) 1)) = nerveMap ((Pi.eval (fun _ : Fin 2 => C) 0).prod'
          (Pi.eval (fun _ : Fin 2 => C) 1)) ≫ (nerveProdIso C C).hom from rfl,
      Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg nerveMap (Functor.pi_ext
      (((Pi.eval (fun _ : Fin 2 => C) 0).prod' (Pi.eval (fun _ : Fin 2 => C) 1)) ⋙
        Functor.pi' (C := fun _ : Fin 2 => C) ![CategoryTheory.Prod.fst C C,
          CategoryTheory.Prod.snd C C]) (𝟭 (Fin 2 → C)) fun i => by
        rw [Functor.assoc, Functor.pi'_eval]
        fin_cases i <;> rfl)
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, Category.id_comp]
      rfl
    · rw [Category.assoc, Category.assoc, lift_snd, Category.id_comp]
      rfl

variable (C) in
/-- The nerve of the cube of a category is the cube of the nerve. -/
def nervePiThreeIso : nerve (Fin 3 → C) ≅ (nerve C ⊗ nerve C) ⊗ nerve C where
  hom := lift (lift (nerveMap (Pi.eval (fun _ : Fin 3 => C) 0))
    (nerveMap (Pi.eval (fun _ : Fin 3 => C) 1))) (nerveMap (Pi.eval (fun _ : Fin 3 => C) 2))
  inv := (nerveProdIso C C).inv ▷ nerve C ≫ (nerveProdIso (C × C) C).inv ≫
    nerveMap (Functor.pi' (C := fun _ : Fin 3 => C)
      ![CategoryTheory.Prod.fst (C × C) C ⋙ CategoryTheory.Prod.fst C C,
        CategoryTheory.Prod.fst (C × C) C ⋙ CategoryTheory.Prod.snd C C,
        CategoryTheory.Prod.snd (C × C) C])
  hom_inv_id := by
    rw [show lift (lift (nerveMap (Pi.eval (fun _ : Fin 3 => C) 0))
        (nerveMap (Pi.eval (fun _ : Fin 3 => C) 1))) (nerveMap (Pi.eval (fun _ : Fin 3 => C) 2)) =
        nerveMap (((Pi.eval (fun _ : Fin 3 => C) 0).prod' (Pi.eval (fun _ : Fin 3 => C) 1)).prod'
          (Pi.eval (fun _ : Fin 3 => C) 2)) ≫ (nerveProdIso (C × C) C).hom ≫
            (nerveProdIso C C).hom ▷ nerve C from
      CartesianMonoidalCategory.hom_ext _ _
        (by simp only [Category.assoc, lift_fst, whiskerRight_fst]; rfl)
        (by simp only [Category.assoc, lift_snd, whiskerRight_snd]; rfl),
      Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc]
    exact congrArg nerveMap (Functor.pi_ext
      ((((Pi.eval (fun _ : Fin 3 => C) 0).prod' (Pi.eval (fun _ : Fin 3 => C) 1)).prod'
          (Pi.eval (fun _ : Fin 3 => C) 2)) ⋙ Functor.pi' (C := fun _ : Fin 3 => C)
        ![CategoryTheory.Prod.fst (C × C) C ⋙ CategoryTheory.Prod.fst C C,
          CategoryTheory.Prod.fst (C × C) C ⋙ CategoryTheory.Prod.snd C C,
          CategoryTheory.Prod.snd (C × C) C]) (𝟭 (Fin 3 → C)) fun i => by
        rw [Functor.assoc, Functor.pi'_eval]
        fin_cases i <;> rfl)
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    all_goals
      simp only [Category.assoc, lift_fst, lift_snd,
        Category.id_comp]
      rfl

/-- A class of morphisms with the identities contains the degenerate edges. -/
theorem nerveEdges_degenerate {W : MorphismProperty C} [W.ContainsIdentities]
    (x : (nerve C) _⦋0⦌) :
    nerveEdges W ((nerve C).σ 0 x) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  exact W.id_mem a

variable {W : MorphismProperty C} [W.ContainsIdentities] {E₁ : SSet.{max u v}} [Quasicategory E₁]
  {j : nerve C ⟶ E₁}

omit [W.ContainsIdentities] in
/-- A localization of the nerve of a category with one object and one morphism at all of it is
contractible. -/
theorem isEquivalence_toUnit_of_isLocalizationAt {D : Type u} [Category.{v} D] [Unique D]
    [∀ a b : D, Subsingleton (a ⟶ b)] {T : MorphismProperty D} {E₀ : SSet.{max u v}}
    [Quasicategory E₀] {l : nerve D ⟶ E₀} (hl : IsLocalizationAt (nerveEdges T) l) :
    IsEquivalence (toUnit E₀) := by
  have hinv : ∀ e, nerveEdges T e → (nerve D).IsInvertibleEdge e := fun e _ => by
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have : IsIso f := ⟨eqToHom (Subsingleton.elim b a), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact isInvertibleEdge_nerve_mk₁ f
  obtain ⟨F, hF, -⟩ := exists_isEquivalence_of_isLocalizationAt
    (isLocalizationAt_id_of_invertible hinv) hl
  have hsub : ∀ n : SimplexCategoryᵒᵖ, Subsingleton ((nerve D).obj n) := fun n =>
    ⟨fun a b => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
      fun _ _ _ => Subsingleton.elim _ _⟩
  have : IsIso (toUnit (nerve D : SSet.{max u v})) :=
    ⟨SSet.const (nerveEquiv.symm default),
      SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => (hsub n).elim _ _,
      toUnit_unique _ _⟩
  refine hF.of_comp_left ?_
  rw [toUnit_unique (F ≫ toUnit E₀) (toUnit (nerve D))]
  exact isEquivalence_of_isIso _

/-- **The square.**  Functors restricting to the two projections give an equivalence to the
square. -/
theorem isEquivalence_lift_of_isLocalizationAt (hj : IsLocalizationAt (nerveEdges W) j)
    {E₂ : SSet.{max u v}} [Quasicategory E₂] {l : nerve (Fin 2 → C) ⟶ E₂}
    (hl : IsLocalizationAt (nerveEdges (MorphismProperty.pi fun _ : Fin 2 => W)) l)
    {G : Fin 2 → (E₂ ⟶ E₁)}
    (hG : ∀ i, AreNaturallyEquivalent (l ≫ G i)
      (nerveMap (Pi.eval (fun _ : Fin 2 => C) i) ≫ j)) :
    IsEquivalence (lift (G 0) (G 1)) := by
  have : Quasicategory (E₁ ⊗ E₁ : SSet.{max u v}) := quasicategory_tensorObj E₁ E₁
  have : Quasicategory (nerve C ⊗ nerve C : SSet.{max u v}) := quasicategory_tensorObj _ _
  have hloc := isLocalizationAt_iso_comp
    (S := nerveEdges (MorphismProperty.pi fun _ : Fin 2 => W)) (nervePiTwoIso C) (fun e => ?_)
    (isLocalizationAt_tensorHom hj hj nerveEdges_degenerate nerveEdges_degenerate)
  · obtain ⟨T, hT, hlT⟩ := exists_isEquivalence_of_isLocalizationAt hl hloc
    refine hT.of_areNaturallyEquivalent ?_
    have h : AreNaturallyEquivalent (l ≫ lift (G 0) (G 1))
        ((nervePiTwoIso C).hom ≫ (j ⊗ₘ j)) := by
      simpa [nervePiTwoIso, comp_lift, lift_map] using (hG 0).prod_lift (hG 1)
    exact areNaturallyEquivalent_of_natEquiv (natEquiv_symm
      (natEquiv_of_comp hl inferInstance (natEquiv_trans (natEquiv_of_areNaturallyEquivalent h)
        (natEquiv_symm hlT))))
  · exact ⟨fun h i => by fin_cases i; exacts [h.1, h.2], fun h => ⟨h 0, h 1⟩⟩

/-- **The cube.**  Functors restricting to the three projections give an equivalence to the
cube. -/
theorem isEquivalence_lift₃_of_isLocalizationAt (hj : IsLocalizationAt (nerveEdges W) j)
    {E₃ : SSet.{max u v}} [Quasicategory E₃] {l : nerve (Fin 3 → C) ⟶ E₃}
    (hl : IsLocalizationAt (nerveEdges (MorphismProperty.pi fun _ : Fin 3 => W)) l)
    {G : Fin 3 → (E₃ ⟶ E₁)}
    (hG : ∀ i, AreNaturallyEquivalent (l ≫ G i)
      (nerveMap (Pi.eval (fun _ : Fin 3 => C) i) ≫ j)) :
    IsEquivalence (lift (lift (G 0) (G 1)) (G 2)) := by
  have : Quasicategory (E₁ ⊗ E₁ : SSet.{max u v}) := quasicategory_tensorObj E₁ E₁
  have : Quasicategory ((E₁ ⊗ E₁) ⊗ E₁ : SSet.{max u v}) := quasicategory_tensorObj _ _
  have : Quasicategory (nerve C ⊗ nerve C : SSet.{max u v}) := quasicategory_tensorObj _ _
  have : Quasicategory ((nerve C ⊗ nerve C) ⊗ nerve C : SSet.{max u v}) :=
    quasicategory_tensorObj _ _
  have hloc := isLocalizationAt_iso_comp
    (S := nerveEdges (MorphismProperty.pi fun _ : Fin 3 => W)) (nervePiThreeIso C) (fun e => ?_)
    (isLocalizationAt_tensorHom (isLocalizationAt_tensorHom hj hj nerveEdges_degenerate
      nerveEdges_degenerate) hj (fun x => ⟨nerveEdges_degenerate x.1, nerveEdges_degenerate x.2⟩)
      nerveEdges_degenerate)
  · obtain ⟨T, hT, hlT⟩ := exists_isEquivalence_of_isLocalizationAt hl hloc
    refine hT.of_areNaturallyEquivalent ?_
    have h : AreNaturallyEquivalent (l ≫ lift (lift (G 0) (G 1)) (G 2))
        ((nervePiThreeIso C).hom ≫ ((j ⊗ₘ j) ⊗ₘ j)) := by
      simpa [nervePiThreeIso, comp_lift, lift_map] using ((hG 0).prod_lift (hG 1)).prod_lift (hG 2)
    exact areNaturallyEquivalent_of_natEquiv (natEquiv_symm
      (natEquiv_of_comp hl inferInstance (natEquiv_trans (natEquiv_of_areNaturallyEquivalent h)
        (natEquiv_symm hlT))))
  · exact ⟨fun h i => by fin_cases i; exacts [h.1.1, h.1.2, h.2], fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩

end InfinityCat
