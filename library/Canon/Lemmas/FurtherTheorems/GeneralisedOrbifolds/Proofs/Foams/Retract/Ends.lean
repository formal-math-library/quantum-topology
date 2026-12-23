/-
Maps between the spaces of a surface with two colourings.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.ColumnFigure
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Map

/-!
# Maps between the spaces of a surface with two colourings

The marked points of a surface are coloured by pairs of an object and a retract of it.  In a
Reshetikhin–Turaev theory the space of the surface with the retracts is a retract of the space of
the surface with the objects, by the maps of cylinders with columns at which the colours change.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.strandHom`: a coupon at which a strand changes its colour.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.exists_retractMaps`: the maps between the spaces.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB RibbonGraphB Set
open DefectTQFT DefectTQFT.RT.Recolour
open LatticeConjectures.Skein (IsStrictOnObjects)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- Finitely many marked points with their colours. -/
theorem exists_marks_eq {B : Type u} {E : BordismB.ExtendedSurface}
    {A : Set (MarkedPoint B E.surface)} (hA : A.Finite) (hA' : InjOn MarkedPoint.pt A) :
    ∃ (n : ℕ) (m : Fin n → MarkedPoint PUnit.{1} E.surface) (c : Fin n → B),
      (Function.Injective fun i => (m i).pt) ∧ A = marksOf m c := by
  have := hA.to_subtype
  let e := (Finite.equivFin A).symm
  refine ⟨_, fun i => ⟨(e i).1.pt, (e i).1.positive, (e i).1.vec, (e i).1.vec_ne_zero, ⟨⟩⟩,
    fun i => (e i).1.colour, fun i j h => e.injective (Subtype.ext (hA' (e i).2 (e j).2 h)), ?_⟩
  exact Subset.antisymm (fun p hp => ⟨e.symm ⟨p, hp⟩, congrArg Subtype.val
    (e.apply_symm_apply ⟨p, hp⟩)⟩) (range_subset_iff.2 fun i => (e i).2)

/-- The coupon on a strand by which its colour changes. -/
def strandHom {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B] {X Y : B}
    (f : X ⟶ Y) (g : Y ⟶ X) :
    ∀ s : Bool, RibbonDiagramB.signedObj (X, s) ⟶ RibbonDiagramB.signedObj (Y, s)
  | true => f
  | false => gᘁ

namespace RetractPair

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem IsCut.mate {X Y : RetractPair C} {g : Y ⟶ X} (hg : IsCut g) : IsCut (gᘁ) := by
  show (g.1)ᘁ = (X.retract.r)ᘁ ≫ (g.2)ᘁ ≫ (Y.retract.i)ᘁ
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, Category.assoc]
  exact congrArg _ hg

theorem IsExtended.mate {X Y : RetractPair C} {g : Y ⟶ X} (hg : IsExtended g) :
    IsExtended (gᘁ) := by
  show (g.2)ᘁ = (X.retract.i)ᘁ ≫ (g.1)ᘁ ≫ (Y.retract.r)ᘁ
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, Category.assoc]
  exact congrArg _ hg

theorem isCut_strandHom {X Y : RetractPair C} {f : X ⟶ Y} {g : Y ⟶ X} (hf : IsCut f)
    (hg : IsCut g) : ∀ s, IsCut (strandHom f g s)
  | true => hf
  | false => hg.mate

theorem isExtended_strandHom {X Y : RetractPair C} {f : X ⟶ Y} {g : Y ⟶ X} (hf : IsExtended f)
    (hg : IsExtended g) : ∀ s, IsExtended (strandHom f g s)
  | true => hf
  | false => hg.mate

end Strands

section Columns

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- Columns between two colourings of a surface. -/
theorem exists_column (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ r) (S : DecoratedSurface (RetractPair C))
    {G₁ G₂ : RetractPair C ⥤ RetractPair C} (f : ∀ X, G₁.obj X ⟶ G₂.obj X)
    (g : ∀ X, G₂.obj X ⟶ G₁.obj X) {A₁ A₂ : Set (MarkedPoint (RetractPair C) S.surface)}
    (hA₁ : A₁ = mark G₁ '' S.marks) (hA₂ : A₂ = mark G₂ '' S.marks) :
    ∃ J : DecoratedCobordism (surfaceWith G₁ S A₁ hA₁) (surfaceWith G₂ S A₂ hA₂),
      ((∀ X, IsExtended (f X)) → (∀ X, IsExtended (g X)) → IsRecoloured J.graph.figure) ∧
      ((∀ X, IsCut (f X)) → (∀ X, IsCut (g X)) → (∀ X, IsIso (G₂.obj X).retract.i) →
        IsRecolouredUpTo J.graph.figure
          (J.toBordismB.inEnd '' differingMarks (surfaceWith G₁ S A₁ hA₁))) ∧
      ((∀ X, IsCut (f X)) → (∀ X, IsCut (g X)) → (∀ X, IsIso (G₁.obj X).retract.i) →
        IsRecolouredUpTo J.graph.figure
          (J.toBordismB.outEnd '' differingMarks (surfaceWith G₂ S A₂ hA₂))) ∧
      ∀ (F : RetractPair C ⥤ C) (hF : IsStrictOnObjects F) (A : Set (MarkedPoint C S.surface))
        (hA : A = mark F '' A₁) (hA' : A = mark F '' A₂),
        (∀ X s, F.mapArrow.obj (Arrow.mk (strandHom (f X) (g X) s)) =
          Arrow.mk (𝟙 (F.obj (RibbonDiagramB.signedObj (G₁.obj X, s))))) →
          Z.map (cobordism hF J hA hA' : DecoratedCobordism
            (surfaceWith F (surfaceWith G₁ S A₁ hA₁) A hA)
            (surfaceWith F (surfaceWith G₁ S A₁ hA₁) A hA)) = 𝟙 _ := by
  obtain ⟨E, A, hfin, hinj⟩ := S
  obtain ⟨n, m, c, hm, rfl⟩ := exists_marks_eq hfin hinj
  obtain rfl : A₁ = marksOf m (G₁.obj ∘ c) := hA₁.trans (range_comp _ _).symm
  obtain rfl : A₂ = marksOf m (G₂.obj ∘ c) := hA₂.trans (range_comp _ _).symm
  obtain ⟨J, a, b, hJ, hid⟩ := exists_columns m hm hθ hr Z (G₁.obj ∘ c) (G₂.obj ∘ c)
    fun i => strandHom (f (c i)) (g (c i)) (m i).positive
  refine ⟨⟨_, J, 0⟩, fun hf hg => hJ.isRecoloured fun i => isExtended_strandHom (hf _) (hg _) _,
    fun hf hg h => ?_, fun hf hg h => ?_, fun F hF A hA hA' hf =>
      hid F hF A hA hA' fun i => hf _ _⟩
  · exact hJ.isRecolouredUpTo_inEnd (fun i => isCut_strandHom (hf _) (hg _) _) (fun i => h _)
      fun i hi => ⟨_, ⟨i, rfl⟩, rfl, hi⟩
  · exact hJ.isRecolouredUpTo_outEnd (fun i => isCut_strandHom (hf _) (hg _) _) (fun i => h _)
      fun i hi => ⟨_, ⟨i, rfl⟩, rfl, hi⟩

section Maps

variable (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (Z : RTTheory k θ r) {S S' : DecoratedSurface (RetractPair C)} {U V : DecoratedSurface C}

include hθ hr in
/-- Recoloured graphs cut along a surface with two colourings. -/
theorem map_comp_small_eq_big {A : DecoratedCobordism (surface const U) S}
    {B : DecoratedCobordism S (surface const V)}
    (hA : IsRecolouredUpTo A.graph.figure (A.toBordismB.outEnd '' differingMarks S))
    (hB : IsRecolouredUpTo B.graph.figure (B.toBordismB.inEnd '' differingMarks S))
    (hAB : IsRecoloured A.graph.figure ∨ IsRecoloured B.graph.figure) :
    Z.map (cobordism (isStrictOnObjects_small C) A (marks_small U) rfl :
        DecoratedCobordism U (surface small S)) ≫
      Z.map (cobordism (isStrictOnObjects_small C) B rfl (marks_small V) :
        DecoratedCobordism (surface small S) V) =
    Z.map (cobordism (isStrictOnObjects_big C) A (marks_big U) rfl :
        DecoratedCobordism U (surface big S)) ≫
      Z.map (cobordism (isStrictOnObjects_big C) B rfl (marks_big V) :
        DecoratedCobordism (surface big S) V) := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A B
  have hZ := Z.isGraphTQFT.1
  refine (hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_small C) (hA := marks_small U)
    (hB := rfl) (hC := marks_small V) hX)).symm.trans (Eq.trans ?_
      (hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_big C) (hA := marks_big U)
        (hB := rfl) (hC := marks_big V) hX)))
  exact map_small_eq_map_big hθ hr Z X (hA.glue hB hAB hX)

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [IsAlgClosed k] in
theorem marks_id (S : DecoratedSurface (RetractPair C)) :
    S.marks = mark (𝟭 (RetractPair C)) '' S.marks :=
  (image_id' _).symm

include hθ hr in
/-- Columns from the constant pairs of the retracts, and back. -/
theorem exists_smallColumns (S : DecoratedSurface (RetractPair C)) :
    (∃ J : DecoratedCobordism (surface const (surface small S)) S, IsRecoloured J.graph.figure ∧
      Z.map (cobordism (isStrictOnObjects_small C) J (marks_small _) rfl :
        DecoratedCobordism (surface small S) (surface small S)) = 𝟙 _) ∧
    ∃ J : DecoratedCobordism S (surface const (surface small S)), IsRecoloured J.graph.figure ∧
      Z.map (cobordism (isStrictOnObjects_small C) J rfl (marks_small _) :
        DecoratedCobordism (surface small S) (surface small S)) = 𝟙 _ := by
  let f : ∀ X : RetractPair C, (small ⋙ const).obj X ⟶ X := fun X => (𝟙 X.fst, X.retract.i)
  let g : ∀ X : RetractPair C, X ⟶ (small ⋙ const).obj X := fun X => (𝟙 X.fst, X.retract.r)
  have hf : ∀ X, IsExtended (f X) := fun X =>
    ((Category.id_comp _).trans (Category.id_comp _)).symm
  have hg : ∀ X, IsExtended (g X) := fun X =>
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm
  have hA : mark const '' (surface small S).marks = mark (small ⋙ const) '' S.marks :=
    image_image _ _ _
  obtain ⟨J, hJ, -, -, hid⟩ := exists_column hθ hr Z S (G₁ := small ⋙ const) (G₂ := 𝟭 _) f g hA
    (marks_id S)
  obtain ⟨J', hJ', -, -, hid'⟩ := exists_column hθ hr Z S (G₁ := 𝟭 _) (G₂ := small ⋙ const) g f
    (marks_id S) hA
  refine ⟨⟨J, hJ hf hg, ?_⟩, ⟨J', hJ' hg hf, ?_⟩⟩
  · refine hid small (isStrictOnObjects_small C) (surface small S).marks (marks_small _) rfl ?_
    rintro X (_ | _)
    exacts [congrArg Arrow.mk rightAdjointMate_id, rfl]
  · refine hid' small (isStrictOnObjects_small C) (surface small S).marks rfl (marks_small _) ?_
    rintro X (_ | _)
    exacts [congrArg Arrow.mk rightAdjointMate_id, rfl]

include hθ hr in
/-- Columns to the constant pairs of the objects, and back. -/
theorem exists_bigColumns (S : DecoratedSurface (RetractPair C)) :
    (∃ J : DecoratedCobordism S (surface const (surface big S)),
      IsRecolouredUpTo J.graph.figure (J.toBordismB.inEnd '' differingMarks S) ∧
      Z.map (cobordism (isStrictOnObjects_big C) J rfl (marks_big _) :
        DecoratedCobordism (surface big S) (surface big S)) = 𝟙 _) ∧
    ∃ J : DecoratedCobordism (surface const (surface big S)) S,
      IsRecolouredUpTo J.graph.figure (J.toBordismB.outEnd '' differingMarks S) ∧
      Z.map (cobordism (isStrictOnObjects_big C) J (marks_big _) rfl :
        DecoratedCobordism (surface big S) (surface big S)) = 𝟙 _ := by
  let f : ∀ X : RetractPair C, X ⟶ (big ⋙ const).obj X := fun X => (X.retract.i, 𝟙 X.snd)
  let g : ∀ X : RetractPair C, (big ⋙ const).obj X ⟶ X := fun X => (X.retract.r, 𝟙 X.snd)
  have hf : ∀ X, IsCut (f X) := fun X =>
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm
  have hg : ∀ X, IsCut (g X) := fun X => ((Category.id_comp _).trans (Category.id_comp _)).symm
  have hi : ∀ X : RetractPair C, IsIso ((big ⋙ const).obj X).retract.i := fun X =>
    inferInstanceAs (IsIso (𝟙 X.snd))
  have hA : mark const '' (surface big S).marks = mark (big ⋙ const) '' S.marks :=
    image_image _ _ _
  obtain ⟨J, -, hJ, -, hid⟩ := exists_column hθ hr Z S (G₁ := 𝟭 _) (G₂ := big ⋙ const) f g
    (marks_id S) hA
  obtain ⟨J', -, -, hJ', hid'⟩ := exists_column hθ hr Z S (G₁ := big ⋙ const) (G₂ := 𝟭 _) g f hA
    (marks_id S)
  refine ⟨⟨J, hJ hf hg hi, ?_⟩, ⟨J', hJ' hg hf hi, ?_⟩⟩
  · refine hid big (isStrictOnObjects_big C) (surface big S).marks rfl (marks_big _) ?_
    rintro X (_ | _)
    exacts [congrArg Arrow.mk rightAdjointMate_id, rfl]
  · refine hid' big (isStrictOnObjects_big C) (surface big S).marks (marks_big _) rfl ?_
    rintro X (_ | _)
    exacts [congrArg Arrow.mk rightAdjointMate_id, rfl]

include hθ hr in
/-- The spaces of the two images of a surface. -/
theorem exists_retractMaps_surface :
    ∃ (up : ∀ S : DecoratedSurface (RetractPair C),
        Z.obj (surface small S) ⟶ Z.obj (surface big S))
      (down : ∀ S : DecoratedSurface (RetractPair C),
        Z.obj (surface big S) ⟶ Z.obj (surface small S)),
      (∀ S, up S ≫ down S = 𝟙 _) ∧
      (∀ S, (∀ p ∈ S.marks, IsIso p.colour.retract.i) → down S ≫ up S = 𝟙 _) ∧
      ∀ {S S' : DecoratedSurface (RetractPair C)} (M : DecoratedCobordism S S'),
        IsRecoloured M.graph.figure →
          Z.map (cobordism (isStrictOnObjects_big C) M rfl rfl) =
            down S ≫ Z.map (cobordism (isStrictOnObjects_small C) M rfl rfl) ≫ up S' := by
  choose h₁ h₃ using exists_smallColumns hθ hr Z
  choose h₂ h₄ using exists_bigColumns hθ hr Z
  choose J₁ hJ₁ e₁ using h₁
  choose J₂ hJ₂ e₂ using h₂
  choose J₃ hJ₃ e₃ using h₃
  choose J₄ hJ₄ e₄ using h₄
  let up (S : DecoratedSurface (RetractPair C)) : Z.obj (surface small S) ⟶ Z.obj (surface big S) :=
    Z.map (cobordism (isStrictOnObjects_small C) (J₂ S) rfl (marks_small _))
  let down (S : DecoratedSurface (RetractPair C)) :
      Z.obj (surface big S) ⟶ Z.obj (surface small S) :=
    Z.map (cobordism (isStrictOnObjects_small C) (J₄ S) (marks_small _) rfl)
  have hup (S) : up S = Z.map (cobordism (isStrictOnObjects_big C) (J₁ S) (marks_big _) rfl) := by
    have h := map_comp_small_eq_big hθ hr Z ((hJ₁ S).upTo _) (hJ₂ S) (Or.inl (hJ₁ S))
    rw [e₁, e₂] at h
    exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))
  have hdown (S) :
      down S = Z.map (cobordism (isStrictOnObjects_big C) (J₃ S) rfl (marks_big _)) := by
    have h := map_comp_small_eq_big hθ hr Z (hJ₄ S) ((hJ₃ S).upTo _) (Or.inr (hJ₃ S))
    rw [e₃, e₄] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  refine ⟨up, down, fun S => ?_, fun S hS => ?_, fun {S S'} M hM => ?_⟩
  · have h := map_comp_small_eq_big hθ hr Z ((hJ₁ S).upTo _) ((hJ₃ S).upTo _) (Or.inr (hJ₃ S))
    rw [e₁, e₃] at h
    rw [hup, hdown]
    exact h.symm.trans (Category.id_comp _)
  · have h := map_comp_small_eq_big hθ hr Z (hJ₄ S) (hJ₂ S) (Or.inl ?_)
    · rw [e₄, e₂] at h
      exact h.trans (Category.id_comp _)
    · refine (hJ₄ S).isRecoloured (image_eq_empty.2 (eq_empty_of_forall_notMem ?_))
      rintro _ ⟨p, hp, -, hi⟩
      exact hi (hS p hp)
  · obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing (J₄ S) M
    have h := map_comp_small_eq_big hθ hr Z (((hJ₄ S).glue (hM.upTo _) (Or.inr hM) hX).upTo _)
      (hJ₂ S') (Or.inl ((hJ₄ S).glue (hM.upTo _) (Or.inr hM) hX))
    have hZ := Z.isGraphTQFT.1
    have g₁ := hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_small C)
      (hA := marks_small (surface big S)) (hB := rfl) (hC := rfl) hX)
    have g₂ := hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_big C)
      (hA := marks_big (surface big S)) (hB := rfl) (hC := rfl) hX)
    have key : ∀ {A A' B B' : ModuleCat.{v} k} {d : B ⟶ A} {m : A ⟶ A'} {u : A' ⟶ B'} {x : B ⟶ A'}
        {x' m' : B ⟶ B'} {i : B ⟶ B} {j : B' ⟶ B'}, x = d ≫ m → x' = i ≫ m' → x ≫ u = x' ≫ j →
        i = 𝟙 _ → j = 𝟙 _ → m' = d ≫ m ≫ u := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl h rfl rfl
      exact ((Category.id_comp _).symm.trans (Category.comp_id _).symm).trans
        (h.symm.trans (Category.assoc _ _ _))
    exact key g₁ g₂ h (e₄ S) (e₂ S')

include hθ hr in
/-- **The spaces of a surface with two colourings**: the space of the smaller colours is a retract
of the other one, and the two images of a recoloured graph differ by these maps. -/
theorem exists_retractMaps :
    ∃ (up : ∀ (S : DecoratedSurface (RetractPair C)) {A B : Set (MarkedPoint C S.surface)}
        (hA : A = mark small '' S.marks) (hB : B = mark big '' S.marks),
          Z.obj (surfaceWith small S A hA) ⟶ Z.obj (surfaceWith big S B hB))
      (down : ∀ (S : DecoratedSurface (RetractPair C)) {A B : Set (MarkedPoint C S.surface)}
        (hA : A = mark small '' S.marks) (hB : B = mark big '' S.marks),
          Z.obj (surfaceWith big S B hB) ⟶ Z.obj (surfaceWith small S A hA)),
      (∀ S {A B} (hA : A = _) (hB : B = _), up S hA hB ≫ down S hA hB = 𝟙 _ ∧
        ((∀ p ∈ S.marks, IsIso p.colour.retract.i) → down S hA hB ≫ up S hA hB = 𝟙 _)) ∧
      ∀ {S S' : DecoratedSurface (RetractPair C)} (M : DecoratedCobordism S S') {A B A' B'}
        (hA : A = _) (hB : B = _) (hA' : A' = _) (hB' : B' = _), IsRecoloured M.graph.figure →
          Z.map (cobordism (isStrictOnObjects_big C) M hB hB') =
            down S hA hB ≫ Z.map (cobordism (isStrictOnObjects_small C) M hA hA') ≫
              up S' hA' hB' := by
  obtain ⟨up, down, h₁, h₂, h₃⟩ := exists_retractMaps_surface hθ hr Z
  refine ⟨fun S A B hA hB => eqToHom (by rw [surfaceWith_eq]) ≫ up S ≫
      eqToHom (by rw [surfaceWith_eq]), fun S A B hA hB => eqToHom (by rw [surfaceWith_eq]) ≫
        down S ≫ eqToHom (by rw [surfaceWith_eq]), fun S A B hA hB => ?_,
    fun {S S'} M A B A' B' hA hB hA' hB' hM => ?_⟩
  · subst hA hB
    simpa using ⟨h₁ S, h₂ S⟩
  · subst hA hB hA' hB'
    simpa using h₃ M hM

end Maps

end Columns

end RetractPair

end FurtherTheorems.GeneralisedOrbifolds

end
