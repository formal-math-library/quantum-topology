/-
Left and right duals of the colours of arcs.
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.TensorCat.PivotalFunctor

/-!
# Left and right duals of the colours of arcs

In a pivotal category the right dual `Xᘁ` is the left dual of `X`, too.  A monoidal functor `F` that
respects the pivotal structure carries either dual to the same isomorphism.

## Main results

* `FurtherTheory.GraphHQFT.signedIso_iff`: the isomorphism `Xᘁ ≅ F (Yᘁ)` given by `X ≅ F Y` is the
  one that respects the evaluations.
* `FurtherTheory.GraphHQFT.isLeftSigned_iff`: for a pivotal functor it is the one that respects the
  evaluations of the left duals.
* `FurtherTheory.GraphHQFT.tensorIso_one`, `conj_naturality`: the law of a coupon with one arc on
  each base.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism to a right dual is determined by its composite with the evaluation. -/
theorem whiskerRight_evaluation_inj {X Y W : C} [ExactPairing X Y] {g g' : W ⟶ Y} :
    g ▷ X ≫ ε_ X Y = g' ▷ X ≫ ε_ X Y ↔ g = g' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have key : ∀ g : W ⟶ Y, (tensorRightHomEquiv W X Y (𝟙_ C)).symm (g ≫ (λ_ _).inv) =
      g ▷ X ≫ ε_ X Y := fun g => by simp [tensorRightHomEquiv, unitors_inv_equal]
  rwa [← key, ← key, Equiv.apply_eq_iff_eq, cancel_mono] at h

/-- A morphism to a left dual is determined by its composite with the evaluation. -/
theorem whiskerLeft_evaluation_inj {X Y W : C} [ExactPairing X Y] {g g' : W ⟶ X} :
    Y ◁ g ≫ ε_ X Y = Y ◁ g' ≫ ε_ X Y ↔ g = g' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have key : ∀ g : W ⟶ X, (tensorLeftHomEquiv W X Y (𝟙_ C)).symm (g ≫ (ρ_ _).inv) =
      Y ◁ g ≫ ε_ X Y := fun g => by simp [tensorLeftHomEquiv, ← unitors_inv_equal]
  rwa [← key, ← key, Equiv.apply_eq_iff_eq, cancel_mono] at h

/-- For a product of one factor `tensorIso` is the isomorphism of this factor. -/
theorem tensorIso_one (F : C ⥤ C) [F.Monoidal] {X Y : Fin 1 → C} (f : ∀ i, X i ≅ F.obj (Y i)) :
    (tensorIso F rfl f).hom ≫ F.map (ρ_ (Y 0)).hom = (ρ_ (X 0)).hom ≫ (f 0).hom := by
  have h : (((f 0).hom ⊗ₘ ε F) ≫ μ F (Y 0) (𝟙_ C)) ≫ F.map (ρ_ (Y 0)).hom =
      (ρ_ (X 0)).hom ≫ (f 0).hom := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
      ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality]
  exact h

omit [MonoidalCategory C] in
/-- A naturality square between objects that are replaced by isomorphic ones. -/
theorem conj_naturality (F : C ⥤ C) {A A' B B' D D' E E' : C} (r : A ≅ B) (r' : A' ≅ B')
    (s : D ≅ E) (s' : D' ≅ E') {h : A ⟶ A'} {h' : D ⟶ D'} {b : A ⟶ F.obj D} {b' : A' ⟶ F.obj D'}
    {i : B ⟶ F.obj E} {i' : B' ⟶ F.obj E'} (H : h ≫ b' = b ≫ F.map h')
    (e : b ≫ F.map s.hom = r.hom ≫ i) (e' : b' ≫ F.map s'.hom = r'.hom ≫ i') :
    (r.inv ≫ h ≫ r'.hom) ≫ i' = i ≫ F.map (s.inv ≫ h' ≫ s'.hom) := by
  rw [Category.assoc, Category.assoc, ← e', Iso.inv_comp_eq, ← Category.assoc r.hom, ← e,
    ← Category.assoc h, H, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
    Iso.hom_inv_id_assoc]

variable [RightRigidCategory C]

/-- The isomorphism `Xᘁ ≅ F (Yᘁ)` given by `f : X ≅ F Y` is the one that respects the
evaluations. -/
theorem signedIso_iff (F : C ⥤ C) [F.Monoidal] {X Y : C} (f : X ≅ F.obj Y)
    (θ : (Xᘁ : C) ≅ F.obj (Yᘁ : C)) :
    θ = signedIso F f (ε := false) (ε' := false) rfl ↔
      θ.hom ▷ X ≫ F.obj (Yᘁ : C) ◁ f.hom ≫ μ F (Yᘁ : C) Y ≫ F.map (ε_ Y (Yᘁ : C)) ≫ η F =
        ε_ X (Xᘁ : C) := by
  let := Functor.Monoidal.mapExactPairing F Y (Yᘁ : C)
  let : ExactPairing X (F.obj (Yᘁ : C)) := exactPairingCongrLeft f
  have h := @rightAdjointMate_comp_evaluation C _ _ X X ⟨F.obj (Yᘁ : C)⟩ ⟨(Xᘁ : C)⟩ (𝟙 X)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact ⟨by rintro rfl; exact h,
    fun h' => Iso.ext ((whiskerRight_evaluation_inj (X := X)).1 (h'.trans h.symm))⟩

variable [PivotalCategoryB C]

/-- The evaluation by which `Xᘁ` is the left dual of `X`. -/
def leftEvaluation (X : C) : X ⊗ (Xᘁ : C) ⟶ 𝟙_ C :=
  (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)

theorem mate_comp_leftEvaluation {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ : C) ≫ leftEvaluation Y =
      X ◁ (fᘁ : (Yᘁ : C) ⟶ (Xᘁ : C)) ≫ leftEvaluation X := by
  rw [leftEvaluation, leftEvaluation, ← comp_whiskerRight_assoc,
    PivotalCategoryB.pivotalIso_naturality, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

theorem whiskerLeft_leftEvaluation_inj {X W : C} {g g' : W ⟶ (Xᘁ : C)} :
    X ◁ g ≫ leftEvaluation X = X ◁ g' ≫ leftEvaluation X ↔ g = g' := by
  rw [leftEvaluation, whisker_exchange_assoc, whisker_exchange_assoc, cancel_epi,
    whiskerLeft_evaluation_inj]

/-- For a pivotal functor `F` the isomorphism `Xᘁ ≅ F (Yᘁ)` given by `f : X ≅ F Y` is the one that
respects the evaluations of the left duals, too. -/
theorem signedIso_iff_left (F : C ⥤ C) [F.Monoidal] (hF : IsPivotalFunctor F) {X Y : C}
    (f : X ≅ F.obj Y) (θ : (Xᘁ : C) ≅ F.obj (Yᘁ : C)) :
    θ = signedIso F f (ε := false) (ε' := false) rfl ↔
      X ◁ θ.hom ≫ f.hom ▷ F.obj (Yᘁ : C) ≫ μ F Y (Yᘁ : C) ≫ F.map (leftEvaluation Y) ≫ η F =
        leftEvaluation X := by
  obtain ⟨φ, h₁, h₂⟩ := hF Y
  have h₂ : F.obj Y ◁ φ ≫ leftEvaluation (F.obj Y) =
      μ F Y (Yᘁ : C) ≫ F.map (leftEvaluation Y) ≫ η F := h₂
  have h₃ : θ.hom ▷ X ≫ F.obj (Yᘁ : C) ◁ f.hom ≫ μ F (Yᘁ : C) Y ≫ F.map (ε_ Y (Yᘁ : C)) ≫ η F =
      (θ.hom ≫ φ ≫ (f.homᘁ : ((F.obj Y)ᘁ : C) ⟶ (Xᘁ : C))) ▷ X ≫ ε_ X (Xᘁ : C) := by
    rw [← h₁, whisker_exchange_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      rightAdjointMate_comp_evaluation]
  have h₄ : X ◁ θ.hom ≫ f.hom ▷ F.obj (Yᘁ : C) ≫ μ F Y (Yᘁ : C) ≫ F.map (leftEvaluation Y) ≫
      η F = X ◁ (θ.hom ≫ φ ≫ (f.homᘁ : ((F.obj Y)ᘁ : C) ⟶ (Xᘁ : C))) ≫ leftEvaluation X := by
    rw [← h₂, ← whisker_exchange_assoc, mate_comp_leftEvaluation]
    simp
  rw [signedIso_iff, h₃, h₄]
  generalize θ.hom ≫ φ ≫ (f.homᘁ : ((F.obj Y)ᘁ : C) ⟶ (Xᘁ : C)) = g
  simpa using (whiskerRight_evaluation_inj (g := g) (g' := 𝟙 _)).trans
    (whiskerLeft_leftEvaluation_inj (g := g) (g' := 𝟙 _)).symm

/-- The isomorphism `g : X^ε ≅ F (Y^ε)` is the one given by `f : X ≅ F Y`, where `X⁺` is `X` and
`X⁻` is the left dual of `X`. -/
def IsLeftSigned (F : C ⥤ C) [F.Monoidal] {X Y : C} (f : X ≅ F.obj Y) :
    ∀ {ε : Bool}, (signed ε X ≅ F.obj (signed ε Y)) → Prop
  | true, g => g = f
  | false, g => X ◁ g.hom ≫ f.hom ▷ F.obj (Yᘁ : C) ≫ μ F Y (Yᘁ : C) ≫
      F.map (leftEvaluation Y) ≫ η F = leftEvaluation X

/-- For a pivotal functor the left duals give the same isomorphisms as the right duals. -/
theorem isLeftSigned_iff (F : C ⥤ C) [F.Monoidal] (hF : IsPivotalFunctor F) {X Y : C}
    (f : X ≅ F.obj Y) {ε : Bool} (g : signed ε X ≅ F.obj (signed ε Y)) :
    IsLeftSigned F f g ↔ g = signedIso F f rfl := by
  cases ε with
  | true => rfl
  | false => exact (signedIso_iff_left F hF f g).symm

end FurtherTheory.GraphHQFT
