import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitBraiding
import Canon.Lemmas.TensorCat.GradedProjection
import Canon.Lemmas.TensorCat.GroupAction
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalFunctorDual

/-!
# The two traces of a crossed category with a self-dual twist

The twist of a braided `G`-crossed pivotal category is the partial trace of its self-braidings.

* `FurtherTheory.CrossedRibbon.coevaluation_braiding_twist`: the crossed braiding and the twist
  carry one coevaluation of an object to the other.
* `FurtherTheory.CrossedRibbon.isSpherical_of_twist`: if the action is by pivotal functors and the
  twist is self-dual, the two traces of every endomorphism agree.
-/

universe w w' v u

noncomputable section

namespace FurtherTheory.CrossedRibbon

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal

section Pure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A strand `Y ⊗ X` that slides past everything absorbs the partial trace of a crossing. -/
theorem comp_rightPartialTrace_whiskerRight {X Y Z P Q : C} [ExactPairing Y P] [ExactPairing P Y]
    [ExactPairing Z Q] (u : 𝟙_ C ⟶ Y ⊗ X) (c : X ⊗ Z ⟶ Y ⊗ X) (c' : X ⊗ Q ⟶ P ⊗ X)
    (e : Y ⊗ Y ⟶ Z ⊗ Y)
    (h1 : u ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ c ≫ (α_ Y Y X).inv ≫ e ▷ X ≫ (α_ Z Y X).hom =
      (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ u)
    (h2 : X ◁ η_ Z Q ≫ (α_ X Z Q).inv ≫ c ▷ Q ≫ (α_ Y X Q).hom ≫ Y ◁ c' =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ η_ Y P ▷ X ≫ (α_ Y P X).hom) :
    u ≫ Pivotal.rightPartialTrace Y P e ▷ X =
      η_ Z Q ≫ Z ◁ ((λ_ Q).inv ≫ u ▷ Q ≫ (α_ Y X Q).hom ≫ Y ◁ c' ≫ (α_ Y P X).inv ≫
        ε_ P Y ▷ X ≫ (λ_ X).hom) := by
  dsimp only [Pivotal.rightPartialTrace]
  calc _ = 𝟙 _ ⊗≫ u ⊗≫ Y ◁ ((ρ_ X).hom ≫ (λ_ X).inv ≫ η_ Y P ▷ X ≫ (α_ Y P X).hom) ⊗≫
        e ▷ P ▷ X ⊗≫ Z ◁ ε_ P Y ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ 𝟙_ C ≫ (Y ⊗ X) ◁ η_ Z Q) ⊗≫ Y ◁ c ▷ Q ⊗≫ ((Y ⊗ Y) ◁ c' ≫ e ▷ (P ⊗ X)) ⊗≫
        Z ◁ ε_ P Y ▷ X ⊗≫ 𝟙 _ := by rw [← h2]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Z Q ⊗≫ (u ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ c ≫ (α_ Y Y X).inv ≫ e ▷ X ≫
        (α_ Z Y X).hom) ▷ Q ⊗≫ Z ◁ Y ◁ c' ⊗≫ Z ◁ ε_ P Y ▷ X ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange u, whisker_exchange e]; monoidal
    _ = _ := by rw [h1]; monoidal

/-- Closing a crossing `e` along `X` and then a map `t` that slides past `X` give the inverse of the
crossing `e'` followed by an evaluation. -/
theorem whiskerLeft_rightPartialTrace_comp {X P B B' : C} [ExactPairing X P] [ExactPairing P X]
    (e : X ⊗ X ≅ B ⊗ X) (e' : X ⊗ P ≅ B' ⊗ X) (t : B' ⊗ B ⟶ 𝟙_ C)
    (h : t ▷ X = (α_ B' B X).hom ≫ B' ◁ e.inv ≫ (α_ B' X X).inv ≫ e'.inv ▷ X ≫
      (α_ X P X).hom ≫ X ◁ ε_ X P ≫ (ρ_ X).hom ≫ (λ_ X).inv) :
    B' ◁ Pivotal.rightPartialTrace X P e.hom ≫ t = e'.inv ≫ ε_ P X := by
  dsimp only [Pivotal.rightPartialTrace]
  calc _ = 𝟙 _ ⊗≫ B' ◁ X ◁ η_ X P ⊗≫ B' ◁ e.hom ▷ P ⊗≫
        ((B' ⊗ B) ◁ ε_ P X ≫ t ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ B' ◁ X ◁ η_ X P ⊗≫ B' ◁ (e.hom ≫ e.inv) ▷ P ⊗≫ e'.inv ▷ X ▷ P ⊗≫
        X ◁ ε_ X P ▷ P ⊗≫ ε_ P X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, show t ▷ (X ⊗ P) = 𝟙 _ ⊗≫ t ▷ X ▷ P ⊗≫ 𝟙 _ by monoidal, h]; monoidal
    _ = 𝟙 _ ⊗≫ ((B' ⊗ X) ◁ η_ X P ≫ e'.inv ▷ (X ⊗ P)) ⊗≫ X ◁ ε_ X P ▷ P ⊗≫ ε_ P X ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ e'.inv ⊗≫ X ◁ (P ◁ η_ X P ⊗≫ ε_ X P ▷ P) ⊗≫ ε_ P X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Pure

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- A morphism from the unit object to `Y ⊗ X`, for objects of inverse degrees, slides past every
object. -/
theorem comp_braiding_braiding (g : G) {X Y : C} (hX : S.grading.component g X)
    (hY : S.grading.component g⁻¹ Y) (u : 𝟙_ C ⟶ Y ⊗ X) (W : C) :
    u ▷ W ≫ (α_ Y X W).hom ≫ Y ◁ (S.braiding g X hX W).hom ≫
        (α_ Y ((S.action.F g).obj W) X).inv ≫
          ((S.braiding g⁻¹ Y hY ((S.action.F g).obj W)).hom ≫
            ((S.action.γ g⁻¹ g).hom.app W ≫
              eqToHom (congrArg (fun m => (S.action.F m).obj W) (inv_mul_cancel g)) ≫
                S.action.unitIso.hom.app W) ▷ Y) ▷ X ≫ (α_ W Y X).hom =
      (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ u := by
  have h1 : S.grading.component 1 (Y ⊗ X) := by
    simpa using S.grading.tensor_mem hY hX
  have hr := S.hexagon_reverse g⁻¹ g Y X hY hX W
  have hc := S.braiding_comp_eqToHom (inv_mul_cancel g) (Y ⊗ X) (S.grading.tensor_mem hY hX) h1 W
  have hn := S.trivialBraiding_naturality_left S.grading.unit_mem h1 u W
  rw [S.trivialBraiding_unit_left, S.trivialBraiding_hom, ← hc] at hn
  have key : Y ◁ (S.braiding g X hX W).hom ≫ (α_ Y ((S.action.F g).obj W) X).inv ≫
      (S.braiding g⁻¹ Y hY ((S.action.F g).obj W)).hom ▷ X ≫
        (((S.action.γ g⁻¹ g).hom.app W ≫
          eqToHom (congrArg (fun m => (S.action.F m).obj W) (inv_mul_cancel g)) ≫
            S.action.unitIso.hom.app W) ▷ Y) ▷ X =
      (α_ Y X W).inv ≫ (S.braiding (g⁻¹ * g) (Y ⊗ X) (S.grading.tensor_mem hY hX) W).hom ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj W) (inv_mul_cancel g)) ▷ (Y ⊗ X) ≫
          S.action.unitIso.hom.app W ▷ (Y ⊗ X) ≫ (α_ W Y X).inv := by
    rw [← reassoc_of% hr]
    simp
  rw [comp_whiskerRight, Category.assoc, reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  simpa using hn

variable [RightRigidCategory C]

/-- The crossed braiding past the coevaluation of `Z` is the coevaluation of the image of `Z`. -/
theorem whiskerLeft_coevaluation_braiding (g : G) {X : C} (hX : S.grading.component g X) (Z : C) :
    X ◁ η_ Z (Zᘁ : C) ≫ (α_ X Z (Zᘁ : C)).inv ≫ (S.braiding g X hX Z).hom ▷ (Zᘁ : C) ≫
        (α_ ((S.action.F g).obj Z) X (Zᘁ : C)).hom ≫
          (S.action.F g).obj Z ◁ ((S.braiding g X hX (Zᘁ : C)).hom ≫
            (mapRightDualIso (S.action.F g) Z).hom ▷ X) =
      (ρ_ X).hom ≫ (λ_ X).inv ≫
        η_ ((S.action.F g).obj Z) (((S.action.F g).obj Z)ᘁ : C) ▷ X ≫
          (α_ ((S.action.F g).obj Z) (((S.action.F g).obj Z)ᘁ : C) X).hom := by
  have hf := S.hexagon_forward g X hX Z (Zᘁ : C)
  have hn := S.braiding_naturality_right g X hX (η_ Z (Zᘁ : C))
  have hu : (S.braiding g X hX (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv ≫ ε (S.action.F g) ▷ X := by
    rw [← reassoc_of% S.braiding_unit_right g X hX, ← comp_whiskerRight, Functor.Monoidal.η_ε,
      id_whiskerRight, Category.comp_id]
  have hd : ε (S.action.F g) ≫ (S.action.F g).map (η_ Z (Zᘁ : C)) ≫
      Functor.OplaxMonoidal.δ (S.action.F g) Z (Zᘁ : C) ≫
        (S.action.F g).obj Z ◁ (mapRightDualIso (S.action.F g) Z).hom =
      η_ ((S.action.F g).obj Z) (((S.action.F g).obj Z)ᘁ : C) := by
    rw [← (rightDualIso_spec (Functor.Monoidal.mapExactPairing (S.action.F g) Z (Zᘁ : C))
      inferInstance).1]
    change _ = (ε (S.action.F g) ≫ (S.action.F g).map (η_ Z (Zᘁ : C)) ≫
      Functor.OplaxMonoidal.δ (S.action.F g) Z (Zᘁ : C)) ≫
        (S.action.F g).obj Z ◁ (mapRightDualIso (S.action.F g) Z).hom
    simp
  rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hf, Iso.inv_hom_id_assoc,
    reassoc_of% hn, hu, ← hd]
  simp

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

omit [Preadditive C] in
/-- A pivotal functor carries the evaluation on the other side to that of the image. -/
theorem mapRightDualIso_evaluation {F : C ⥤ C} [F.Monoidal] (hF : IsPivotalFunctor F) (Z : C) :
    F.obj Z ◁ (mapRightDualIso F Z).hom ≫ ε_ ((F.obj Z)ᘁ : C) (F.obj Z) =
      μ F Z (Zᘁ : C) ≫ F.map (ε_ (Zᘁ : C) Z) ≫ Functor.OplaxMonoidal.η F := by
  obtain ⟨φ, h₁, h₂⟩ := hF Z
  obtain rfl : φ = (mapRightDualIso F Z).hom :=
    whiskerRight_comp_evaluation_injective (h₁.trans (mapRightDualIso_hom_evaluation F Z).symm)
  exact h₂

/-- The crossed braiding past the evaluation of `Z` is the evaluation of the image of `Z`. -/
theorem braiding_evaluation (g : G) (hF : IsPivotalFunctor (S.action.F g)) {X : C}
    (hX : S.grading.component g X) (Z : C) :
    (S.braiding g X hX Z).hom ▷ (Zᘁ : C) ≫ (α_ ((S.action.F g).obj Z) X (Zᘁ : C)).hom ≫
        (S.action.F g).obj Z ◁ ((S.braiding g X hX (Zᘁ : C)).hom ≫
          (mapRightDualIso (S.action.F g) Z).hom ▷ X) ≫
            (α_ ((S.action.F g).obj Z) (((S.action.F g).obj Z)ᘁ : C) X).inv ≫
              ε_ (((S.action.F g).obj Z)ᘁ : C) ((S.action.F g).obj Z) ▷ X ≫ (λ_ X).hom =
      (α_ X Z (Zᘁ : C)).hom ≫ X ◁ ε_ (Zᘁ : C) Z ≫ (ρ_ X).hom := by
  have hf := S.hexagon_forward g X hX Z (Zᘁ : C)
  have hn := S.braiding_naturality_right g X hX (ε_ (Zᘁ : C) Z)
  have hu := S.braiding_unit_right g X hX
  have he := congrArg (· ▷ X) (mapRightDualIso_evaluation hF Z)
  simp only [comp_whiskerRight] at he
  have ha : (α_ ((S.action.F g).obj Z) ((S.action.F g).obj (Zᘁ : C)) X).hom ≫
      (S.action.F g).obj Z ◁ (mapRightDualIso (S.action.F g) Z).hom ▷ X ≫
        (α_ ((S.action.F g).obj Z) (((S.action.F g).obj Z)ᘁ : C) X).inv =
      ((S.action.F g).obj Z ◁ (mapRightDualIso (S.action.F g) Z).hom) ▷ X := by simp
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% hf, reassoc_of% ha, reassoc_of% he, ← comp_whiskerRight_assoc _ _ X,
    Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp, ← reassoc_of% hn, reassoc_of% hu]
  simp

/-- **The crossed braiding and the twist carry one coevaluation of an object to the other.**  The
twist is that of the image of the dual, carried back to the dual. -/
theorem coevaluation_braiding_twist (g : G) (hF : IsPivotalFunctor (S.action.F g)) {X : C}
    (hX : S.grading.component g X)
    (hY : S.grading.component g⁻¹ ((S.action.F g).obj (Xᘁ : C))) :
    η_ X (Xᘁ : C) ≫ (S.braiding g X hX (Xᘁ : C)).hom ≫
        (Pivotal.rightPartialTrace ((S.action.F g).obj (Xᘁ : C))
            (((S.action.F g).obj (Xᘁ : C))ᘁ : C)
            (S.braiding g⁻¹ _ hY ((S.action.F g).obj (Xᘁ : C))).hom ≫
          (S.action.γ g⁻¹ g).hom.app (Xᘁ : C) ≫
            eqToHom (congrArg (fun m => (S.action.F m).obj (Xᘁ : C)) (inv_mul_cancel g)) ≫
              S.action.unitIso.hom.app (Xᘁ : C)) ▷ X =
      η_ (Xᘁ : C) X := by
  have h := comp_rightPartialTrace_whiskerRight _ _ _ _
    (comp_braiding_braiding S g hX hY (η_ X (Xᘁ : C) ≫ (S.braiding g X hX (Xᘁ : C)).hom) (Xᘁ : C))
    (whiskerLeft_coevaluation_braiding S g hX (Xᘁ : C))
  rw [← Category.assoc, ← Pivotal.rightPartialTrace_comp_right]
  refine h.trans ?_
  have hr := braiding_evaluation S g hF hX (Xᘁ : C)
  rw [comp_whiskerRight, Category.assoc, hr]
  have hm := PivotalCategoryB.matesAgree_id_rightDual X
  have hc := Pivotal.coevaluation_rightMate (Xᘁ : C) X (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (𝟙 (Xᘁ : C))
  rw [hm, id_whiskerRight, Category.comp_id] at hc
  rw [← hc]
  simp [Pivotal.leftMate]

/-- The twist past the image of the evaluation of `X` gives the inverse braiding followed by the
other evaluation. -/
theorem whiskerLeft_twist_evaluation (g : G) {X : C} (hX : S.grading.component g X) :
    (S.action.F g).obj (Xᘁ : C) ◁
          Pivotal.rightPartialTrace X (Xᘁ : C) (S.braiding g X hX X).hom ≫
        μ (S.action.F g) (Xᘁ : C) X ≫ (S.action.F g).map (ε_ X (Xᘁ : C)) ≫
          Functor.OplaxMonoidal.η (S.action.F g) =
      (S.braiding g X hX (Xᘁ : C)).inv ≫ ε_ (Xᘁ : C) X := by
  refine whiskerLeft_rightPartialTrace_comp (S.braiding g X hX X)
    (S.braiding g X hX (Xᘁ : C)) _ ?_
  have hf := S.hexagon_forward g X hX (Xᘁ : C) X
  have hn := S.braiding_naturality_right g X hX (ε_ X (Xᘁ : C))
  have hu := S.braiding_unit_right g X hX
  rw [← cancel_epi ((S.braiding g X hX (Xᘁ : C)).hom ▷ X ≫
    (α_ ((S.action.F g).obj (Xᘁ : C)) X X).hom ≫
      (S.action.F g).obj (Xᘁ : C) ◁ (S.braiding g X hX X).hom ≫
        (α_ ((S.action.F g).obj (Xᘁ : C)) ((S.action.F g).obj X) X).inv)]
  simp only [Category.assoc]
  rw [← reassoc_of% hf, Iso.hom_inv_id_assoc]
  simp only [comp_whiskerRight]
  rw [← comp_whiskerRight_assoc _ _ X, Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp,
    ← reassoc_of% hn, hu]
  simp

variable {S}

/-- **A crossed category with a self-dual twist is spherical.**  If the action is by pivotal functors
and for `X` of degree `g` the twist of `T_g(Xᘁ)`, carried back to `Xᘁ`, is dual to the twist of
`X`, then the two traces of every endomorphism agree. -/
theorem isSpherical_of_twist
    (hd : ∀ g X, S.grading.component g X → S.grading.component g⁻¹ (Xᘁ : C))
    (hF : ∀ g, IsPivotalFunctor (S.action.F g))
    (ht : ∀ g X (hX : S.grading.component g X)
      (hY : S.grading.component g⁻¹ ((S.action.F g).obj (Xᘁ : C))),
      (Pivotal.rightPartialTrace ((S.action.F g).obj (Xᘁ : C))
              (((S.action.F g).obj (Xᘁ : C))ᘁ : C)
              (S.braiding g⁻¹ _ hY ((S.action.F g).obj (Xᘁ : C))).hom ≫
            (S.action.γ g⁻¹ g).hom.app (Xᘁ : C) ≫
              eqToHom (congrArg (fun m => (S.action.F m).obj (Xᘁ : C)) (inv_mul_cancel g)) ≫
                S.action.unitIso.hom.app (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C) =
        (S.action.F g).obj (Xᘁ : C) ◁
            Pivotal.rightPartialTrace X (Xᘁ : C) (S.braiding g X hX X).hom ≫
          μ (S.action.F g) (Xᘁ : C) X ≫ (S.action.F g).map (ε_ X (Xᘁ : C)) ≫
            Functor.OplaxMonoidal.η (S.action.F g)) :
    IsSpherical C where
  leftTrace_eq_rightTrace {X} f := by
    have hom : ∀ {g : G} {X : C}, S.grading.component g X → ∀ f : X ⟶ X,
        PivotalCategoryB.leftTrace f = PivotalCategoryB.rightTrace f := by
      intro g X hX f
      have hY : S.grading.component g⁻¹ ((S.action.F g).obj (Xᘁ : C)) := by
        simpa using S.map_component g g⁻¹ _ (hd g X hX)
      obtain ⟨d, h1, h2⟩ : ∃ d : (S.action.F g).obj (Xᘁ : C) ⟶ (Xᘁ : C),
          η_ X (Xᘁ : C) ≫ (S.braiding g X hX (Xᘁ : C)).hom ≫ d ▷ X = η_ (Xᘁ : C) X ∧
            d ▷ X ≫ ε_ X (Xᘁ : C) = (S.braiding g X hX (Xᘁ : C)).inv ≫ ε_ (Xᘁ : C) X :=
        ⟨_, coevaluation_braiding_twist S g (hF g) hX hY,
          (ht g X hX hY).trans (whiskerLeft_twist_evaluation S g hX)⟩
      rw [PivotalCategoryB.leftTrace_eq, PivotalCategoryB.rightTrace_eq]
      dsimp only [Pivotal.leftTrace, Pivotal.rightTrace]
      rw [← h1]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc, h2, ← reassoc_of% S.braiding_naturality_left g hX hX f,
        Iso.hom_inv_id_assoc]
    have := S.grading.monoidalPreadditive
    obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := S.grading.exists_decomposition X
    have hf : f = ∑ i, (f ≫ e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv := by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, Grading.sum_bicone_idem hb e, Category.comp_id]
    rw [hf, PivotalCategoryB.leftTrace_eq, PivotalCategoryB.rightTrace_eq, Pivotal.leftTrace_sum,
      Pivotal.rightTrace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← PivotalCategoryB.leftTrace_eq, ← PivotalCategoryB.rightTrace_eq,
      PivotalCategoryB.leftTrace_comp_comm, PivotalCategoryB.rightTrace_comp_comm, hom (hY i)]

end FurtherTheory.CrossedRibbon
