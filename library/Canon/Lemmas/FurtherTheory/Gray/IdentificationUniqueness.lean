/-
The Gray category of a defect theory is unique.
-/
import Canon.Lemmas.FurtherTheory.Gray.Identifications
import Canon.Lemmas.FurtherTheory.Gray.ZorroLaws

/-!
# Uniqueness of the Gray category of a defect theory

Two Gray categories of the same diagrams and the same theory are isomorphic, by one functor that
keeps the names of all cells. With duals, it preserves them.

## Main definitions

* `FurtherTheory.SphereValues.toOperations`, `toDualOperations`: the Gray category of a theory has
  the operations of every choice of representing diagrams.
* `FurtherTheory.SphereValues.KeepsNames`: functors between two Gray categories of a theory that
  keep the names of the cells.

## Main results

* `FurtherTheory.SphereValues.exists_isomorphism`, `exists_dualIsomorphism`: uniqueness.
-/

noncomputable section

open CategoryTheory Bicategory MonoidalCategory DefectTQFT TensorValue FurtherTheory.GrayComparison

namespace FurtherTheory.SphereValues

universe v u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {k : Type v} [Field k] {Z : DefectObj D ⥤ ModuleCat.{v} k} [Z.Braided]
  {T : GrayCategory.{v, u, u, u}} [∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g)]
  [∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)]

section Operations

variable (hglyph : glyph.IsLineOrFold) (R : DefectTQFT.GrayRealisation glyph Z T)
  (P : Presentation glyph) {a b c : A.data.D3}

/-- Horizontal composition of 3-morphisms is the value on its ball. -/
theorem map_hcomp {f g h : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    {Y Y' : StepSequence G g h} (x : Z.obj (P.sphere X X')) (y : Z.obj (P.sphere Y Y')) :
    HEq (R.hom₃ (sphere P hglyph (X.comp Y) (X'.comp Y')) (bilin Z (P.hcomp X X' Y Y').toHom x y))
      (R.hom₃ (sphere P hglyph X X') x ▷ R.hom₂ Y ≫
        R.hom₂ X' ◁ R.hom₃ (sphere P hglyph Y Y') y) := by
  obtain ⟨_, hv, h⟩ := R.hcomp_eq (sphere P hglyph X X') (sphere P hglyph Y Y')
    (sphere P hglyph (X.comp Y) (X'.comp Y')) x y
  obtain rfl := hv.2 _ (P.hcomp_isBall X X' Y Y')
  exact h

/-- The Gray product of 3-morphisms is the value on its ball. -/
theorem map_box {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'} (x : Z.obj (P.sphere X X'))
    (y : Z.obj (P.sphere Y Y')) :
    HEq (R.hom₃ (sphere P hglyph (X.box Y) (X'.box Y')) (bilin Z (P.box X X' Y Y').toHom x y))
      (T.grayProduct₂ (R.hom₃ (sphere P hglyph X X') x) (R.hom₃ (sphere P hglyph Y Y') y)) := by
  obtain ⟨_, hv, h⟩ := R.box_eq (sphere P hglyph X X') (sphere P hglyph Y Y')
    (sphere P hglyph (X.box Y) (X'.box Y')) x y
  obtain rfl := hv.2 _ (P.box_isBall X X' Y Y')
  exact h

/-- The tensorator is the value on its ball. -/
theorem map_crossing {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X : StepSequence G f f') (Y : StepSequence G g g') :
    HEq (R.hom₃ (sphere P hglyph _ _) (vec Z (P.crossing X Y).toHom))
      (T.tensorator (R.hom₂ X) (R.hom₂ Y)).hom := by
  obtain ⟨_, hv, h⟩ := R.tensorator_eq X Y (sphere P hglyph _ _)
  obtain rfl := hv.2 _ (P.crossing_isBall X Y)
  exact h

/-- The Gray category of a theory has the operations of every choice of representing diagrams. -/
def toOperations : (P.cellOperations Z).Realisation where
  G := T
  e₀ := R.obj
  e₁ := R.hom
  e₂ := R.hom₂
  e₃ := R.hom₃ (sphere P hglyph _ _)
  map_id₁ := R.hom_id
  map_comp₁ := R.hom_comp
  map_id₂ := R.hom₂_nil
  map_comp₂ := R.hom₂_comp
  map_box₂ := R.hom₂_box
  map_id₃ X := by
    obtain ⟨_, hv, h⟩ := R.id_eq (sphere P hglyph X X)
    obtain rfl := hv.2 _ (P.idBall_isBall X)
    exact h
  map_comp₃ {_ _ _ _ X Y W} x y := by
    obtain ⟨_, hv, h⟩ := R.comp_eq (sphere P hglyph X Y) (sphere P hglyph Y W)
      (sphere P hglyph X W) x y
    obtain rfl := hv.2 _ (P.vcomp_isBall X Y W)
    exact h
  map_hcomp₃ := map_hcomp hglyph R P
  map_box₃ := map_box hglyph R P
  map_tensorator := map_crossing hglyph R P

end Operations

section Duals

variable {E : T.Duals} (R : DualGrayRealisation A Z E) (P : DualPresentation A) {a b : A.data.D3}
  {f g : SurfaceWord A.data a b}

/-- The evaluation is the value on its ball. -/
theorem map_arch (X : FoldedSequence f g) :
    HEq (R.hom₃ (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _)
        (vec Z (P.evBall X).toHom))
      ((E.pivotal _ _).adj (R.hom₂ X)).counit := by
  obtain ⟨_, hv, h⟩ := R.ev_eq X (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _)
  obtain rfl := hv.2 _ (P.evBall_isBall X)
  exact h

/-- The coevaluation is the value on its ball. -/
theorem map_valley (X : FoldedSequence f g) :
    HEq (R.hom₃ (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _)
        (vec Z (P.coevBall X).toHom))
      ((E.pivotal _ _).adj (R.hom₂ X)).unit := by
  obtain ⟨_, hv, h⟩ := R.coev_eq X (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _)
  obtain rfl := hv.2 _ (P.coevBall_isBall X)
  exact h

/-- The triangulator is the value on its ball. -/
theorem map_straightening (f : SurfaceWord A.data a b) :
    HEq (R.hom₃ (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _)
        (vec Z (P.triangulatorBall f).toHom))
      (E.triangulator (R.hom f)).hom := by
  obtain ⟨_, hv, h⟩ :=
    R.triangulator_eq f (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _)
  obtain rfl := hv.2 _ (P.triangulatorBall_isBall f)
  exact h

/-- The Gray category with duals of a theory has the operations of every choice of representing
diagrams. -/
def toDualOperations : FurtherNotions.GrayDuals.Comparison (P.dualOperations Z) where
  toRealisation := toOperations FoldedLabel.isLineOrFold_glyph R.toGrayRealisation P.toPresentation
  duals := E
  map_sharp := R.hom_reverse
  map_dagger := R.hom₂_dagger
  map_ev := map_arch R P
  map_coev := map_valley R P
  map_fold := R.hom₂_coev
  map_zorro := map_zorro (O := P.dualOperations Z)
    (toOperations FoldedLabel.isLineOrFold_glyph R.toGrayRealisation P.toPresentation) E
    R.hom_reverse R.hom₂_dagger R.hom₂_coev
  map_straight := map_straight (O := P.dualOperations Z)
    (toOperations FoldedLabel.isLineOrFold_glyph R.toGrayRealisation P.toPresentation)
  map_triangulator := map_straightening R P

end Duals

section Isomorphism

variable {T' : GrayCategory.{v, u, u, u}} [∀ a b (f g : T'.Hom a b), Preadditive (f ⟶ g)]
  [∀ a b (f g : T'.Hom a b), Linear k (f ⟶ g)]

/-- The functor `F` sends each cell of a Gray category of the theory to the cell of another one with
the same name. -/
structure KeepsNames (R : DefectTQFT.GrayRealisation glyph Z T)
    (S : DefectTQFT.GrayRealisation glyph Z T') (F : T.StrictFunctor T') : Prop where
  /-- On objects. -/
  obj (a : A.data.D3) : F.obj (R.obj a) = S.obj a
  /-- On 1-morphisms. -/
  hom {a b : A.data.D3} (f : SurfaceWord A.data a b) :
    HEq ((F.mapHom _ _).obj (R.hom f)) (S.hom f)
  /-- On 2-morphisms. -/
  hom₂ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : StepSequence G f g) :
    HEq ((F.mapHom _ _).map (R.hom₂ X)) (S.hom₂ X)
  /-- On 3-morphisms. -/
  hom₃ {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    (r : SphereDiagram glyph X X') (x : Z.obj r.obj) :
    HEq ((F.mapHom _ _).map₂ (R.hom₃ r x)) (S.hom₃ r x)

/-- The comparison of two Gray categories of the same theory keeps all names. -/
theorem keepsNames_comparison (hglyph : glyph.IsLineOrFold) (P : Presentation glyph)
    (R : DefectTQFT.GrayRealisation glyph Z T) (S : DefectTQFT.GrayRealisation glyph Z T') :
    KeepsNames R S (comparison (toOperations hglyph R P) (toOperations hglyph S P)) where
  obj a := congrArg S.obj (R.obj.symm_apply_apply a)
  hom _ := mapHom_obj (toOperations hglyph R P) (toOperations hglyph S P) rfl rfl HEq.rfl
  hom₂ _ := mapHom_map (toOperations hglyph R P) (toOperations hglyph S P) rfl rfl HEq.rfl HEq.rfl
    HEq.rfl
  hom₃ r x := by
    rw [← R.hom₃_map (isTransition_toSphere P r),
      ← S.hom₃_map (isTransition_toSphere P r)]
    exact mapHom_map₂ (toOperations hglyph R P) (toOperations hglyph S P) rfl rfl HEq.rfl HEq.rfl
      HEq.rfl HEq.rfl HEq.rfl

/-- Two Gray categories of the same theory are isomorphic, by a strict linear functor that keeps the
names of all cells. -/
theorem exists_isomorphism (hglyph : glyph.IsLineOrFold)
    (R : DefectTQFT.GrayRealisation glyph Z T) (S : DefectTQFT.GrayRealisation glyph Z T') :
    ∃ F : T.StrictFunctor T', IsBijective F ∧ F.IsLinear k ∧ KeepsNames R S F := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  exact ⟨comparison (toOperations hglyph R P) (toOperations hglyph S P), comparison_isBijective _ _,
    comparison_isLinear _ _, keepsNames_comparison hglyph P R S⟩

/-- Two Gray categories with duals of the same theory are isomorphic, by a strict linear functor
that keeps the names of all cells and preserves the duals. -/
theorem exists_dualIsomorphism {E : T.Duals} {E' : T'.Duals} (R : DualGrayRealisation A Z E)
    (S : DualGrayRealisation A Z E') : ∃ F : T.StrictFunctor T', IsBijective F ∧ F.IsLinear k ∧
      KeepsNames R.toGrayRealisation S.toGrayRealisation F ∧ F.PreservesDuals E E' := by
  obtain ⟨P⟩ := nonempty_dualPresentation A
  exact ⟨comparison (toOperations _ R.toGrayRealisation P.toPresentation)
    (toOperations _ S.toGrayRealisation P.toPresentation), comparison_isBijective _ _,
    comparison_isLinear _ _, keepsNames_comparison FoldedLabel.isLineOrFold_glyph _ _ _,
    comparison_preservesDuals (toDualOperations R P) (toDualOperations S P)⟩

end Isomorphism

end FurtherTheory.SphereValues

end
