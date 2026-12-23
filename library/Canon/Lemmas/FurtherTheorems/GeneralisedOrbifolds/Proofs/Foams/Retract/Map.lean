/-
The two images of a cobordism coloured by pairs have one map.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.ClosedValue

/-!
# Bigger colours of a graph in a bordism

A graph coloured by pairs of an object and a retract of it has two images, with the small and with
the big colours.  When the ends have one colour each and the graph is recoloured in the sense of
`FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsRecoloured`, the two images have one map in every
Reshetikhin-Turaev theory: both maps are determined by closed bordisms, and recoloured graphs are
glued to recoloured graphs.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsRecoloured.glue`: gluing recoloured graphs.
* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.map_small_eq_map_big`: the two images have one map.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.RT DefectTQFT.RT.Recolour
open LatticeConjectures.Skein (mapFigure)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

section Figures

variable {C : Type u} [Category.{v} C] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- A figure with equal colours in both places is recoloured. -/
theorem isRecoloured_mapFigure_const (F : ManifoldFigure C I M) :
    IsRecoloured (mapFigure const F) where
  isCut := by
    rintro _ ⟨w, -, rfl⟩
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  eq_true b _ _ := by
    rintro _ ⟨_, ⟨z, -, rfl⟩, rfl, h⟩
    exact absurd (inferInstanceAs (IsIso (𝟙 z.2.2.2))) h

end Figures

section Gluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' S'' : DecoratedSurface (RetractPair C)} {A : DecoratedCobordism S S'}
  {B : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''}

/-- **Recoloured graphs are glued to recoloured graphs** along points with one colour. -/
theorem IsRecoloured.glue (hA : IsRecoloured A.graph.figure) (hB : IsRecoloured B.graph.figure)
    (hS : ∀ p ∈ S'.marks, IsIso p.colour.retract.i) (h : A.IsGluing B X) :
    IsRecoloured X.graph.figure := by
  obtain ⟨j₁, j₂, hg, hsupp, hfst, hsnd, -⟩ := h
  have h₁ : MapsTo j₁ (differing A.graph.figure) (differing X.graph.figure) := by
    rintro _ ⟨z, hz, rfl, hi⟩
    exact ⟨_, (hfst.ge (Or.inl ⟨z, hz, rfl⟩)).1, rfl, hi⟩
  have h₂ : MapsTo j₂ (differing B.graph.figure) (differing X.graph.figure) := by
    rintro _ ⟨z, hz, rfl, hi⟩
    exact ⟨_, (hfst.ge (Or.inr ⟨z, hz, rfl⟩)).1, rfl, hi⟩
  refine ⟨fun w hw => ?_, fun b hb hc => ?_⟩
  · obtain ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ := hsnd.le hw
    exacts [hA.isCut w' hw', hB.isCut w' hw']
  rintro _ ⟨z, hz, rfl, hi⟩
  by_cases hs : z.1 ∈ range (j₁ ∘ A.toBordismB.outEnd)
  · obtain ⟨p, hp, v, -, α, -, β, -, c, rfl⟩ := mem_ribbonsOver_iff.1
      ((DecoratedCobordism.figure_seam hg X.graph hsupp hfst).le ⟨hz, hs⟩)
    exact absurd (hS p hp) hi
  obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hfst.le ⟨hz, hs⟩
  · exact hA.eq_true (b ∘ j₁) (hb.comp hg.continuous_left.continuousOn h₁)
      (fun w hw he q hq => hc _ (hsnd.ge (Or.inl ⟨w, hw, rfl⟩)) he q (h₁ hq)) _ ⟨y, hy, rfl, hi⟩
  · exact hB.eq_true (b ∘ j₂) (hb.comp hg.continuous_right.continuousOn h₂)
      (fun w hw he q hq => hc _ (hsnd.ge (Or.inr ⟨w, hw, rfl⟩)) he q (h₂ hq)) _ ⟨y, hy, rfl, hi⟩

end Gluing

section Theory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

omit [Preadditive C] [BraidedCategory C] [RigidCategory C] [MonoidalCategory C] in
/-- Constant pairs have the marks of the surface at their retracts. -/
theorem marks_small (S : DecoratedSurface C) :
    S.marks = mark small '' (surface const S).marks := by
  refine Eq.trans ?_ (image_image (mark (small (C := C))) (mark const) S.marks).symm
  exact (image_id' _).symm

omit [Preadditive C] [BraidedCategory C] [RigidCategory C] [MonoidalCategory C] in
/-- Constant pairs have the marks of the surface at their objects. -/
theorem marks_big (S : DecoratedSurface C) :
    S.marks = mark big '' (surface const S).marks := by
  refine Eq.trans ?_ (image_image (mark (big (C := C))) (mark const) S.marks).symm
  exact (image_id' _).symm

variable {S T : DecoratedSurface C}

/-- The small image of a cobordism of pairs between constant surfaces. -/
abbrev smallImage (M : DecoratedCobordism (surface const S) (surface const T)) :
    DecoratedCobordism S T :=
  cobordism (isStrictOnObjects_small C) M (marks_small S) (marks_small T)

/-- The big image of a cobordism of pairs between constant surfaces. -/
abbrev bigImage (M : DecoratedCobordism (surface const S) (surface const T)) :
    DecoratedCobordism S T :=
  cobordism (isStrictOnObjects_big C) M (marks_big S) (marks_big T)

omit [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] in
/-- The small part of a figure with equal colours. -/
theorem mapFigure_small_const {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (F : BordismFigure C X) :
    mapFigure small (mapFigure const F) = F := by
  simp only [mapFigure, image_image]
  exact Prod.ext (image_id' _) (image_id' _)

omit [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] in
/-- The big part of a figure with equal colours. -/
theorem mapFigure_big_const {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (F : BordismFigure C X) :
    mapFigure big (mapFigure const F) = F := by
  simp only [mapFigure, image_image]
  exact Prod.ext (image_id' _) (image_id' _)

omit [Preadditive C] [BraidedCategory C] in
/-- Both images of a cobordism with equal colours are the cobordism. -/
theorem isDiffeomorphic_images (M : DecoratedCobordism S T) :
    (smallImage (cobordism (isStrictOnObjects_const C) M rfl rfl)).IsDiffeomorphic M ∧
      (bigImage (cobordism (isStrictOnObjects_const C) M rfl rfl)).IsDiffeomorphic M :=
  ⟨⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans
      ((figure_graph _ _).trans ((congrArg (mapFigure small)
        (figure_graph (isStrictOnObjects_const C) M.graph)).trans (mapFigure_small_const _))), rfl⟩,
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans
      ((figure_graph _ _).trans ((congrArg (mapFigure big)
        (figure_graph (isStrictOnObjects_const C) M.graph)).trans (mapFigure_big_const _))), rfl⟩⟩

omit [Preadditive C] [BraidedCategory C] in
/-- A cobordism with equal colours is recoloured. -/
theorem isRecoloured_cobordism_const (M : DecoratedCobordism S T)
    {A : Set (MarkedPoint (RetractPair C) S.surface)} {hA : A = mark const '' S.marks}
    {B : Set (MarkedPoint (RetractPair C) T.surface)} {hB : B = mark const '' T.marks} :
    IsRecoloured (cobordism (isStrictOnObjects_const C) M hA hB).graph.figure :=
  (figure_graph (isStrictOnObjects_const C) M.graph).symm ▸ isRecoloured_mapFigure_const _

variable [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The two images have one map.** -/
theorem map_small_eq_map_big (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (M : DecoratedCobordism (surface const S) (surface const T))
    (hM : IsRecoloured M.graph.figure) : Z.map (smallImage M) = Z.map (bigImage M) := by
  have hZ := Z.isGraphTQFT.1
  have hU := Z.isGraphTQFT.2.1
  refine ModuleCat.hom_ext (LinearMap.ext_on
    (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings hU S) ?_)
  rintro _ ⟨P, rfl⟩
  rw [← sub_eq_zero]
  refine SkeinStructure.GraphBasis.IsUniversalConstruction.separates hU _ fun Q => ?_
  rw [map_sub, sub_eq_zero]
  let hc := isStrictOnObjects_const C
  let P' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (RetractPair C))
      (surface const S) := cobordism hc P (marks_empty _) rfl
  let Q' : DecoratedCobordism (surface const T)
      (DecoratedSurface.empty : DecoratedSurface (RetractPair C)) :=
    cobordism hc Q rfl (marks_empty _)
  obtain ⟨X₁, hX₁⟩ := DecoratedCobordism.exists_isGluing P' M
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing X₁ Q'
  have hP := isDiffeomorphic_images P
  have hQ := isDiffeomorphic_images Q
  have key : ∀ {O A B O' : ModuleCat.{v} k} {p p' : O ⟶ A} {m : A ⟶ B} {q q' : B ⟶ O'}
      {x₁ : O ⟶ B} {x : O ⟶ O'}, x = x₁ ≫ q → x₁ = p ≫ m → p = p' → q = q' →
        x = (p' ≫ m) ≫ q' := by
    intros; subst_vars; rfl
  have e₁ : Z.map (cobordism (isStrictOnObjects_small C) X (marks_empty _) (marks_empty _)) =
      (Z.map P ≫ Z.map (smallImage M)) ≫ Z.map Q :=
    key (hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_small C) (hA := marks_empty _)
        (hB := marks_small T) (hC := marks_empty _) hX))
      (hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_small C) (hA := marks_empty _)
        (hB := marks_small S) (hC := marks_small T) hX₁))
      (hZ.map_congr _ _ hP.1) (hZ.map_congr _ _ hQ.1)
  have e₂ : Z.map (cobordism (isStrictOnObjects_big C) X (marks_empty _) (marks_empty _)) =
      (Z.map P ≫ Z.map (bigImage M)) ≫ Z.map Q :=
    key (hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_big C) (hA := marks_empty _)
        (hB := marks_big T) (hC := marks_empty _) hX))
      (hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_big C) (hA := marks_empty _)
        (hB := marks_big S) (hC := marks_big T) hX₁))
      (hZ.map_congr _ _ hP.2) (hZ.map_congr _ _ hQ.2)
  have hm (O : DecoratedSurface C) : ∀ p ∈ (surface const O).marks, IsIso p.colour.retract.i := by
    rintro _ ⟨p, _, rfl⟩
    exact inferInstanceAs (IsIso (𝟙 p.colour))
  have h := closedValue_small_eq_big hθ hD Z X
    (((isRecoloured_cobordism_const P).glue hM (hm S) hX₁).glue
      (isRecoloured_cobordism_const Q) (hm T) hX)
  have h' := (cancel_mono Z.unit.inv).1 ((cancel_epi Z.unit.hom).1 h)
  exact congrArg (fun f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty =>
    (Z.unit.hom ≫ f).hom (1 : k)) (e₁.symm.trans (h'.trans e₂))

end Theory

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
