/-
The Gray categories of a defect theory.
-/
import Canon.DefectTQFT.Gray.DualEvaluation
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevComp
import Canon.Lemmas.DefectTQFT.Gray.DualsOfPieces
import Canon.Lemmas.DefectTQFT.Gray.PresentationCoherent
import Canon.Lemmas.DefectTQFT.Gray.Slide.HalfTurn
import Canon.Lemmas.FurtherTheory.Gray.RealisationLinear

/-!
# The Gray categories of a defect theory

A defect theory of dimension three gives a `k`-linear Gray category whose cells are bulk labels,
words of surfaces, sequences of lines and the vectors of the theory on spheres, and in which the
identities, the compositions and the tensorator are the values of the theory on balls. With folds
among the lines it has duals.

## Main results

* `FurtherNotions.TheoryGray.exists_grayCategory`: the Gray category of a theory.
* `FurtherNotions.TheoryGray.exists_duals`: its duals.
-/

noncomputable section

open CategoryTheory Bicategory Functor.LaxMonoidal TensorProduct DefectTQFT
open scoped CategoryTheory.Prod

namespace FurtherNotions.TheoryGray

universe v u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {k : Type v} [Field k]
  (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]

/-- A defect theory `Z` gives a `k`-linear Gray category: its objects, 1-morphisms and 2-morphisms
are the bulk labels, the words of surfaces and the sequences of lines or folds, its 3-morphisms are
the vectors of `Z` on the spheres, and each identity, composite and tensorator is the value of `Z`
on its ball. -/
theorem exists_grayCategory
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} (P : Presentation glyph) (hglyph : glyph.IsLineOrFold) :
    ∃ (T : GrayCategory.{v, u, u, u}) (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
      (_ : ∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)) (e₀ : A.data.D3 ≃ T.Obj)
      (e₁ : ∀ {a b : A.data.D3}, SurfaceWord A.data a b ≃ T.Hom (e₀ a) (e₀ b))
      (e₂ : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b},
        StepSequence G f g ≃ (e₁ f ⟶ e₁ g))
      (e₃ : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g},
        Z.obj (P.sphere X X') ≃ₗ[k] (e₂ X ⟶ e₂ X')),
      T.IsLinear k ∧
      (∀ a, e₁ (SurfaceWord.id a) = T.id (e₀ a)) ∧
      (∀ {a b c} (f : SurfaceWord A.data a b) (g : SurfaceWord A.data b c),
        e₁ (f.comp g) = (T.comp _ _ _).obj (e₁ f, e₁ g)) ∧
      (∀ {a b} (f : SurfaceWord A.data a b), e₂ (.nil (f := f)) = 𝟙 (e₁ f)) ∧
      (∀ {a b} {f g h : SurfaceWord A.data a b} (X : StepSequence G f g) (Y : StepSequence G g h),
        e₂ (X.comp Y) = e₂ X ≫ e₂ Y) ∧
      (∀ {a b c} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
        (X : StepSequence G f f') (Y : StepSequence G g g'),
        HEq (e₂ (X.box Y)) (T.grayProduct (e₂ X) (e₂ Y))) ∧
      (∀ {a b} {f g : SurfaceWord A.data a b} (X : StepSequence G f g),
        e₃ (Z.map (P.idBall X).toHom (ε Z (1 : k))) = 𝟙 (e₂ X)) ∧
      (∀ {a b} {f g : SurfaceWord A.data a b} {X Y W : StepSequence G f g}
        (φ : Z.obj (P.sphere X Y)) (ψ : Z.obj (P.sphere Y W)),
        e₃ (Z.map (P.vcomp X Y W).toHom (μ Z _ _ (φ ⊗ₜ[k] ψ))) = e₃ φ ≫ e₃ ψ) ∧
      (∀ {a b} {f g h : SurfaceWord A.data a b} {X X' : StepSequence G f g}
        {Y Y' : StepSequence G g h} (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')),
        HEq (e₃ (Z.map (P.hcomp X X' Y Y').toHom (μ Z _ _ (φ ⊗ₜ[k] ψ))))
          (e₃ φ ▷ e₂ Y ≫ e₂ X' ◁ e₃ ψ)) ∧
      (∀ {a b c} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
        {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'}
        (φ : Z.obj (P.sphere X X')) (ψ : Z.obj (P.sphere Y Y')),
        HEq (e₃ (Z.map (P.box X X' Y Y').toHom (μ Z _ _ (φ ⊗ₜ[k] ψ))))
          (T.grayProduct₂ (e₃ φ) (e₃ ψ))) ∧
      ∀ {a b c} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
        (X : StepSequence G f f') (Y : StepSequence G g g'),
        HEq (e₃ (Z.map (P.crossing X Y).toHom (ε Z (1 : k))))
          (T.tensorator (e₂ X) (e₂ Y)).hom := by
  obtain ⟨R⟩ := Presentation.isLinearGrayCategory_operations (P.isCoherent hglyph) Z
  exact ⟨R.G, R.preadditive, R.linear, R.e₀, R.e₁, R.e₂, R.e₃,
    FurtherTheory.GrayRealisation.isLinear R, R.map_id₁, R.map_comp₁, R.map_id₂, R.map_comp₂,
    R.map_box₂, R.map_id₃, R.map_comp₃, R.map_hcomp₃, R.map_box₃, R.map_tensorator⟩

/-- With folds among the lines a `k`-linear Gray category of the theory has duals: the reversed
word, the diagram turned round, the U-shaped diagram as fold, and as evaluations, coevaluations and
triangulators the values of the theory on their balls. -/
theorem exists_duals (P : DualPresentation A) :
    ∃ (R : (P.toPresentation.cellOperations Z).Realisation) (E : R.G.Duals), R.G.IsLinear k ∧
      (∀ {a b} (f : SurfaceWord A.data a b), R.e₁ f.reverse = E.sharp (R.e₁ f)) ∧
      (∀ {a b} (f : SurfaceWord A.data a b),
        HEq (R.e₂ (FoldedSequence.coev f)) (E.fold (R.e₁ f))) ∧
      (∀ {a b} {f g : SurfaceWord A.data a b} (X : FoldedSequence f g),
        R.e₂ X.dagger = (E.pivotal _ _).dual (R.e₂ X) ∧
        HEq (R.e₃ (Z.map (P.evBall X).toHom (ε Z (1 : k)))) ((E.pivotal _ _).adj (R.e₂ X)).counit ∧
        HEq (R.e₃ (Z.map (P.coevBall X).toHom (ε Z (1 : k))))
          ((E.pivotal _ _).adj (R.e₂ X)).unit) ∧
      ∀ {a b} (f : SurfaceWord A.data a b),
        HEq (R.e₃ (Z.map (P.triangulatorBall f).toHom (ε Z (1 : k))))
          (E.triangulator (R.e₁ f)).hom := by
  obtain ⟨R⟩ := GrayDuals.nonempty_comparison (P.isLinearGrayCategoryWithDuals_of
    (P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph)
    (fun X Y => P.coevBall_comp X Y) (fun hB _ _ _ _ X Y => P.isTurnedShell_mate hB X Y) Z)
  exact ⟨R.toRealisation, R.duals, FurtherTheory.GrayRealisation.isLinear R.toRealisation,
    R.map_sharp, R.map_fold, fun X => ⟨R.map_dagger X, R.map_ev X, R.map_coev X⟩,
    R.map_triangulator⟩

end FurtherNotions.TheoryGray

end
