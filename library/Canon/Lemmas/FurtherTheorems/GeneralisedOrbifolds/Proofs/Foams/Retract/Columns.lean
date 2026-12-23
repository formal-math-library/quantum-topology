/-
Cylinders whose marked points change their colours.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CalculusMap
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.IdentityCoupons

/-!
# Cylinders whose marked points change their colours

The marked points of a surface may get other colours.  In the cylinder over the surface a vertical
ribbon over each marked point passes through one coupon, where it changes its colour.  If a functor
carries all these coupons to identities, then the Reshetikhin–Turaev map of the carried cylinder is
the identity.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.surfaceOf`: a surface with points of given colours.
* `FurtherTheorems.GeneralisedOrbifolds.IsColumns`: vertical ribbons with one coupon each.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_columns`: such ribbons exist, and they have the identity
  map when their coupons are carried to identities.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set DefectTQFT DefectTQFT.RT.Recolour
open LatticeConjectures.Skein (IsStrictOnObjects mapFigure mapFigure_image)
open SkeinStructure.GraphBasis (figure_eq_image_innerFigure figure_eq_empty)

noncomputable section

universe v u v' u'

namespace DGGPR.MarkTubes

variable {P : Type*} {S₀ : DecoratedSurface P} {n : ℕ} (T : MarkTubes S₀ n) {B : Type u}
  [Category.{v} B] {C : Type u'} [Category.{v'} C] (F : B ⥤ C)

/-- Vertical ribbons with carried colours. -/
theorem image_line_colours (X : Fin n → B) (I : Set ℝ) :
    (fun z => (z.1, z.2.1, z.2.2.1, F.obj z.2.2.2)) '' (⋃ i, T.line i (X i) I) =
      ⋃ i, T.line i (F.obj (X i)) I := by
  rw [image_iUnion]
  refine iUnion_congr fun i => Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨t, ht, a, ha, b, hb, c, rfl⟩
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩

variable [Category P] [MonoidalCategory P] [RightRigidCategory P] [MonoidalCategory B]
  [RightRigidCategory B] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Fin n → B} {A A' : Set (MarkedPoint B S₀.surface)}
  (hA : A = range fun i => T.coloured i (X i)) (hA' : A' = range fun i => T.coloured i (Y i))
  (hf : A.Finite) (hinj : InjOn MarkedPoint.pt A) (hf' : A'.Finite)
  (hinj' : InjOn MarkedPoint.pt A')
  {A₁ : Set (MarkedPoint C S₀.surface)} (hA₁ : A₁ = range fun i => T.coloured i (F.obj (X i)))
  (hf₁ : A₁.Finite) (hinj₁ : InjOn MarkedPoint.pt A₁)

/-- Coupons that are carried to identities. -/
theorem mapFigure_columnGraph (hXY : ∀ i, F.obj (Y i) = F.obj (X i))
    (e : ∀ i, RibbonDiagramB.signedObj (X i, (T.mark i).positive) ⟶
      RibbonDiagramB.signedObj (Y i, (T.mark i).positive))
    (he : ∀ i, F.mapArrow.obj (Arrow.mk (e i)) =
      Arrow.mk (𝟙 (RibbonDiagramB.signedObj (F.obj (X i), (T.mark i).positive)))) :
    mapFigure F (T.columnGraph hA hA' hf hinj hf' hinj' e).figure =
      (T.columnGraph hA₁ hA₁ hf₁ hinj₁ hf₁ hinj₁ fun _ => 𝟙 _).figure := by
  by_cases h : T.nhd.Nonempty
  · rw [figure_eq_image_innerFigure _ h, figure_eq_image_innerFigure _ h, mapFigure_image]
    congr 1
    refine ((congrArg _ (T.innerFigure_columnAssembly e)).trans (Prod.ext ?_ ?_)).trans
      (T.innerFigure_columnAssembly _).symm
    · refine (image_union _ _ _).trans ?_
      rw [image_line_colours, image_line_colours]
      simp only [hXY]
    · exact (range_comp _ _).symm.trans (congrArg range (funext fun i => Prod.ext rfl (he i)))
  · rw [figure_eq_empty _ h, figure_eq_empty _ h]
    exact Prod.ext (image_empty _) (image_empty _)

end DGGPR.MarkTubes

namespace FurtherTheorems.GeneralisedOrbifolds

variable {E : BordismB.ExtendedSurface} {ι : Type} (m : ι → MarkedPoint PUnit.{1} E.surface)

/-- Points with given colours. -/
def marksOf {B : Type*} (c : ι → B) : Set (MarkedPoint B E.surface) :=
  range fun i => ⟨(m i).pt, (m i).positive, (m i).vec, (m i).vec_ne_zero, c i⟩

/-- Points with carried colours. -/
theorem image_marksOf {B D : Type*} [Category B] [Category D] (F : B ⥤ D) (c : ι → B) :
    mark F '' marksOf m c = marksOf m fun i => F.obj (c i) :=
  (range_comp (mark F) _).symm

variable [Finite ι] (hm : Function.Injective fun i => (m i).pt)

/-- The surface with points of given colours. -/
abbrev surfaceOf {B : Type*} (c : ι → B) : DecoratedSurface B where
  toExtendedSurface := E
  marks := marksOf m c
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hm h]

/-- Discs round the points. -/
theorem exists_markTubes_surfaceOf {B : Type*} (c : ι → B) :
    ∃ (n : ℕ) (T : MarkTubes (surfaceOf m hm c) n) (N : Fin n → ι), Function.Surjective N ∧
      ∀ j, T.mark j =
        ⟨(m (N j)).pt, (m (N j)).positive, (m (N j)).vec, (m (N j)).vec_ne_zero, c (N j)⟩ := by
  obtain ⟨n, ⟨T⟩⟩ := exists_markTubes (surfaceOf m hm c)
  choose N hN using T.mark_mem
  refine ⟨n, T, N, fun i => ?_, fun j => (hN j).symm⟩
  obtain ⟨j, hj⟩ := T.exists_mark _ ⟨i, rfl⟩
  exact ⟨j, hm (congrArg (fun p : MarkedPoint B E.surface => p.pt) ((hN j).trans hj))⟩

variable {m hm} in
/-- The centres of the discs with other colours. -/
theorem marksOf_eq {B D : Type*} {c : ι → B} {n : ℕ} {T : MarkTubes (surfaceOf m hm c) n}
    {N : Fin n → ι} (hN : Function.Surjective N)
    (hT : ∀ j, T.mark j =
      ⟨(m (N j)).pt, (m (N j)).positive, (m (N j)).vec, (m (N j)).vec_ne_zero, c (N j)⟩)
    (d : ι → D) : marksOf m d = range fun j => T.coloured j (d (N j)) := by
  have h : ∀ j, T.coloured j (d (N j)) =
      ⟨(m (N j)).pt, (m (N j)).positive, (m (N j)).vec, (m (N j)).vec_ne_zero, d (N j)⟩ := fun j =>
    congrArg (fun p : MarkedPoint B E.surface =>
      (⟨p.pt, p.positive, p.vec, p.vec_ne_zero, d (N j)⟩ : MarkedPoint D E.surface)) (hT j)
  simp only [h]
  exact (hN.range_comp fun i => (⟨(m i).pt, (m i).positive, (m i).vec, (m i).vec_ne_zero, d i⟩ :
    MarkedPoint D E.surface)).symm

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]

/-- **Columns**: over each point stands a vertical ribbon with one coupon, at which it changes its
colour. -/
structure IsColumns {c c' : ι → B} (e : ∀ i, RibbonDiagramB.signedObj (c i, (m i).positive) ⟶
      RibbonDiagramB.signedObj (c' i, (m i).positive))
    (F : BordismFigure B (BordismB.cylinder E.surface).carrier) (a b : ℝ) : Prop where
  pos : 0 < a
  lt : a < b
  lt_one : b < 1
  ribbons : F.1 =
    ribbonsOver (fun z => CGP.cylinderPoint E.surface z.1 z.2) (marksOf m c) (Ioc 0 a) ∪
      ribbonsOver (fun z => CGP.cylinderPoint E.surface z.1 z.2) (marksOf m c') (Ico b 1)
  coupon i : ∃ w ∈ F.2, w.2 = Arrow.mk (e i) ∧
    CGP.cylinderPoint E.surface a (m i).pt ∈ range w.1 ∧
      CGP.cylinderPoint E.surface b (m i).pt ∈ range w.1
  arrow : ∀ w ∈ F.2, ∃ i, w.2 = Arrow.mk (e i)

variable {k : Type v'} [Field k] [IsAlgClosed k] {C : Type u'} [Category.{v'} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **Columns exist, and they have the identity map when their coupons become identities.** -/
theorem exists_columns (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ r) (c c' : ι → B)
    (e : ∀ i, RibbonDiagramB.signedObj (c i, (m i).positive) ⟶
      RibbonDiagramB.signedObj (c' i, (m i).positive)) :
    ∃ (J : CobordismGraph (S := surfaceOf m hm c) (S' := surfaceOf m hm c')
        (BordismB.cylinder E.surface)) (a b : ℝ), IsColumns m e J.figure a b ∧
      ∀ (F : B ⥤ C) (hF : IsStrictOnObjects F) (A : Set (MarkedPoint C E.surface))
        (hA : A = mark F '' marksOf m c) (hA' : A = mark F '' marksOf m c'),
        (∀ i, F.mapArrow.obj (Arrow.mk (e i)) =
          Arrow.mk (𝟙 (F.obj (RibbonDiagramB.signedObj (c i, (m i).positive))))) →
          Z.map (⟨BordismB.cylinder E.surface, graph hF J hA hA', 0⟩ :
            DecoratedCobordism (surfaceWith F (surfaceOf m hm c) A hA)
              (surfaceWith F (surfaceOf m hm c) A hA)) = 𝟙 _ := by
  obtain ⟨n, T, N, hN, hT⟩ := exists_markTubes_surfaceOf m hm c
  have hpos : ∀ j, (T.mark j).positive = (m (N j)).positive := fun j => by rw [hT j]
  have hpt : ∀ j, (T.mark j).pt = (m (N j)).pt := fun j => by rw [hT j]
  have hcast : ∀ j, ∃ f : RibbonDiagramB.signedObj (c (N j), (T.mark j).positive) ⟶
      RibbonDiagramB.signedObj (c' (N j), (T.mark j).positive),
      Arrow.mk f = Arrow.mk (e (N j)) := fun j => by
    rw [hpos j]
    exact ⟨e (N j), rfl⟩
  choose f hf using hcast
  refine ⟨T.columnGraph (marksOf_eq hN hT c) (marksOf_eq hN hT c') _ _ _ _ f, 7 / 15, 8 / 15,
    ⟨by norm_num, by norm_num, by norm_num, T.fst_figure_columnGraph _ _ _ _ _ _ f, fun i => ?_,
      fun w hw => ?_⟩, fun F hF A hA hA' he => ?_⟩
  · obtain ⟨j, rfl⟩ := hN i
    rw [← hpt j, ← hf j]
    exact T.exists_coupon_columnGraph _ _ _ _ _ _ f j
  · obtain ⟨j, hj⟩ := T.exists_arrow_of_mem_columnGraph _ _ _ _ _ _ f hw
    exact ⟨N j, hj.trans (hf j)⟩
  · have hcol : ∀ i, F.obj (c' i) = F.obj (c i) := fun i => by
      have h := hA.symm.trans hA'
      rw [image_marksOf, image_marksOf] at h
      obtain ⟨i', hi'⟩ := h.ge ⟨i, rfl⟩
      obtain rfl : i' = i := hm (congrArg (fun p : MarkedPoint C E.surface => p.pt) hi')
      exact (congrArg (fun p : MarkedPoint C E.surface => p.colour) hi').symm
    have hAC : A = range fun j => T.coloured j (F.obj (c (N j))) :=
      hA.trans ((image_marksOf m F c).trans (marksOf_eq hN hT _))
    have hs : ∀ (s : Bool) (x : B), F.obj (RibbonDiagramB.signedObj (x, s)) =
        RibbonDiagramB.signedObj (F.obj x, s) := fun s x => by
      cases s
      · exact hF.obj_dual x
      · rfl
    have : TensorCat.IsFusion k C := hθ.1.1
    have hv := Z.isLocalFunction_map (S := surfaceWith F (surfaceOf m hm c) A hA)
      (S' := surfaceWith F (surfaceOf m hm c) A hA) hθ
      (fun X => (isSimpleObject_iff_simple_of_isSemisimple k X).2) hr
    have h1 := (T.eq_of_isLocalFunction hAC _ _ hv).trans
      (Z.isGraphTQFT.1.map_id _ _ (T.isMappingCylinder_strandCylinder hAC _ _))
    have h2 : (graph hF (T.columnGraph (marksOf_eq hN hT c) (marksOf_eq hN hT c') (finite_range _)
          (surfaceOf m hm c).injOn_pt (finite_range _) (surfaceOf m hm c').injOn_pt f)
            hA hA').figure =
        (T.columnGraph hAC hAC (surfaceWith F (surfaceOf m hm c) A hA).finite_marks
          (surfaceWith F (surfaceOf m hm c) A hA).injOn_pt
          (surfaceWith F (surfaceOf m hm c) A hA).finite_marks
          (surfaceWith F (surfaceOf m hm c) A hA).injOn_pt fun _ => 𝟙 _).figure := by
      refine (figure_graph hF _).trans
        (T.mapFigure_columnGraph F _ _ _ _ _ _ hAC _ _ (fun j => hcol _) f fun j => ?_)
      rw [hf j, he (N j), hs, hpos j]
    have h3 : ∀ G G' : CobordismGraph (S := surfaceWith F (surfaceOf m hm c) A hA)
        (S' := surfaceWith F (surfaceOf m hm c) A hA) (BordismB.cylinder E.surface),
        G.figure = G'.figure → Z.map ⟨_, G, 0⟩ = Z.map ⟨_, G', 0⟩ := fun G G' h =>
      Z.isGraphTQFT.1.map_congr ⟨_, G, 0⟩ ⟨_, G', 0⟩ ⟨Diffeomorph.refl _ _ _,
        CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans h, rfl⟩
    exact (h3 _ _ h2).trans h1

end FurtherTheorems.GeneralisedOrbifolds

end
