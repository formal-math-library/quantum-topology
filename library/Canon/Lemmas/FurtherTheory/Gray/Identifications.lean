/-
The Gray category of a defect theory, from a choice of representing diagrams.
-/
import Canon.DefectTQFT.Gray.DualRealisation
import Canon.Lemmas.DefectTQFT.Gray.Bend.CoevComp
import Canon.Lemmas.DefectTQFT.Gray.DualsOfPieces
import Canon.Lemmas.DefectTQFT.Gray.PresentationCoherent
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.Slide.HalfTurn
import Canon.Lemmas.FurtherTheory.Gray.BallExistence
import Canon.Lemmas.FurtherTheory.Gray.RealisationLinear
import Canon.Lemmas.FurtherTheory.Gray.SphereValues
import Canon.Lemmas.FurtherNotions.GrayDuals.Comparison

/-!
# Realisations of a theory from those of a presentation

A choice of representing diagrams turns a theory into the operations of a Gray category. A Gray
category with these operations is one of all spheres: each sphere is carried to the chosen one, and
the value of the theory on every ball is then the operation of the choice.

## Main definitions

* `FurtherTheory.SphereValues.realisation`: the identifications of such a Gray category.
* `FurtherTheory.SphereValues.dualRealisation`: those of one with duals.

## Main results

* `FurtherTheory.SphereValues.exists_realisation`, `exists_dualRealisation`: every theory gives a
  linear Gray category, and one with duals.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DefectTQFT

namespace FurtherTheory.SphereValues

universe v u

attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {k : Type v} [Field k] {Z : DefectObj D ⥤ ModuleCat.{v} k}

/-- If an isomorphism sends the values on all bordisms of a kind to one vector, then the value on
this kind is its preimage. -/
theorem isEvaluation_symm {M N : DefectObj D} {V : Type v} [AddCommGroup V] [Module k V]
    (e : Z.obj N ≃ₗ[k] V) {P : DefectBordism M N → Prop} (hP : ∃ B, P B) {w : Z.obj M} {v : V}
    (h : ∀ B, P B → e (Z.map B.toHom w) = v) : IsEvaluation Z P w (e.symm v) :=
  ⟨hP, fun B hB => (e.eq_symm_apply).2 (h B hB)⟩

/-- A Gray category with the operations of a presentation is that of the theory. -/
def realisation [Z.Braided] (hglyph : glyph.IsLineOrFold) (P : Presentation glyph)
    (R : (P.cellOperations Z).Realisation) : DefectTQFT.GrayRealisation glyph Z R.G where
  obj := R.e₀
  hom := R.e₁
  hom₂ := R.e₂
  nonempty_sphere X X' := ⟨sphere P hglyph X X'⟩
  hom₃ r := (value P Z r).trans R.e₃
  hom₃_map ht x := congrArg R.e₃ (value_map P Z ht x)
  hom_id := R.map_id₁
  hom_comp := R.map_comp₁
  hom₂_nil := R.map_id₂
  hom₂_comp := R.map_comp₂
  hom₂_box := R.map_box₂
  id_eq r := ⟨_, isEvaluation_symm (value P Z r) (BallExistence.product hglyph r.chart)
    fun _ hB => value_product P Z hB,
    (congrArg R.e₃ (LinearEquiv.apply_symm_apply _ _)).trans (R.map_id₃ _)⟩
  comp_eq r s t x y := ⟨_, isEvaluation_symm (value P Z t)
    (BallExistence.vcomp hglyph r.chart s.chart t.chart)
    fun _ hB => value_vcomp P Z hB x y,
    (congrArg R.e₃ (LinearEquiv.apply_symm_apply _ _)).trans (R.map_comp₃ _ _)⟩
  hcomp_eq r s t x y := ⟨_, isEvaluation_symm (value P Z t)
    (BallExistence.hcomp hglyph r.chart s.chart t.chart)
    fun _ hB => value_hcomp P Z hB x y,
    (heq_of_eq (congrArg R.e₃ (LinearEquiv.apply_symm_apply _ _))).trans (R.map_hcomp₃ _ _)⟩
  box_eq r s t x y := ⟨_, isEvaluation_symm (value P Z t)
    (BallExistence.box hglyph r.chart s.chart t.chart)
    fun _ hB => value_box P Z hB x y,
    (heq_of_eq (congrArg R.e₃ (LinearEquiv.apply_symm_apply _ _))).trans (R.map_box₃ _ _)⟩
  tensorator_eq _ _ r := ⟨_, isEvaluation_symm (value P Z r)
    (BallExistence.crossing hglyph r.chart) fun _ hB => value_crossing P Z hB,
    (heq_of_eq (congrArg R.e₃ (LinearEquiv.apply_symm_apply _ _))).trans (R.map_tensorator _ _)⟩

/-- A Gray category with duals that has the operations of a presentation is that of the theory. -/
def dualRealisation [Z.Braided] (P : DualPresentation A)
    (R : FurtherNotions.GrayDuals.Comparison (P.dualOperations Z)) :
    DualGrayRealisation A Z R.duals where
  toGrayRealisation :=
    realisation FoldedLabel.isLineOrFold_glyph P.toPresentation R.toRealisation
  hom_reverse := R.map_sharp
  hom₂_dagger := R.map_dagger
  hom₂_coev := R.map_fold
  ev_eq _ r := ⟨_, isEvaluation_symm (value P.toPresentation Z r)
    (BallExistence.arch r.chart) fun _ hB => value_arch P Z hB,
    (heq_of_eq (congrArg R.e₃ (LinearEquiv.apply_symm_apply _ _))).trans (R.map_ev _)⟩
  coev_eq _ r := ⟨_, isEvaluation_symm
    (value P.toPresentation Z r) (BallExistence.valley r.chart)
    fun _ hB => value_valley P Z hB,
    (heq_of_eq (congrArg R.e₃ (LinearEquiv.apply_symm_apply _ _))).trans (R.map_coev _)⟩
  triangulator_eq _ r := ⟨_, isEvaluation_symm
    (value P.toPresentation Z r)
    (BallExistence.straightening r.chart) fun _ hB => value_straightening P Z hB,
    (heq_of_eq (congrArg R.e₃ (LinearEquiv.apply_symm_apply _ _))).trans (R.map_triangulator _)⟩

/-- A defect theory gives a linear Gray category of the diagrams drawn by `glyph`. -/
theorem exists_realisation (hglyph : glyph.IsLineOrFold) (Z : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Braided] : ∃ (T : GrayCategory.{v, u, u, u})
      (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
      (_ : ∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)),
      T.IsLinear k ∧ Nonempty (DefectTQFT.GrayRealisation glyph Z T) := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  obtain ⟨R⟩ := Presentation.isLinearGrayCategory_operations (P.isCoherent hglyph) Z
  exact ⟨R.G, inferInstance, inferInstance, GrayRealisation.isLinear R, ⟨realisation hglyph P R⟩⟩

/-- A defect theory gives a linear Gray category with duals. -/
theorem exists_dualRealisation (A : AdjacencyReading D) (Z : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Braided] : ∃ (T : GrayCategory.{v, u, u, u})
      (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
      (_ : ∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)) (E : T.Duals),
      T.IsLinear k ∧ Nonempty (DualGrayRealisation A Z E) := by
  obtain ⟨P⟩ := nonempty_dualPresentation A
  obtain ⟨R⟩ := FurtherNotions.GrayDuals.nonempty_comparison (P.isLinearGrayCategoryWithDuals_of
    (P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph) (fun X Y => P.coevBall_comp X Y)
    (fun hB _ _ _ _ X Y => P.isTurnedShell_mate hB X Y) Z)
  exact ⟨R.G, inferInstance, inferInstance, R.duals, GrayRealisation.isLinear R.toRealisation,
    ⟨dualRealisation P R⟩⟩

end FurtherTheory.SphereValues

end
