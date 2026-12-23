/-
The values of a functor on all spheres between two sequences.
-/
import Canon.DefectTQFT.Gray.DualEvaluation
import Canon.Lemmas.DefectTQFT.Gray.Realise.IndependenceValues
import Canon.Lemmas.DefectTQFT.Gray.SphereTransition
import Canon.Lemmas.FurtherTheory.Gray.BallTransfer
import Canon.Lemmas.FurtherTheory.Gray.DualBallTransfer

/-!
# The values of a functor on all representing spheres

The cylinders between the surfaces that represent the sphere of two sequences are isomorphisms. A
monoidal functor turns those to the spheres of a presentation into linear isomorphisms, under which
its value on every ball is the operation of the presentation.

## Main definitions

* `FurtherTheory.SphereValues.toSphere`: the isomorphism of a sphere with that of a presentation.
* `FurtherTheory.SphereValues.value`: the value on a sphere, compared with that of a presentation.

## Main results

* `FurtherTheory.SphereValues.value_map`: this is compatible with the cylinders.
* `FurtherTheory.SphereValues.value_product`, `value_vcomp`, `value_hcomp`, `value_box`,
  `value_crossing`, `value_arch`, `value_valley`, `value_straightening`: the values on the balls.
-/

noncomputable section

open CategoryTheory MonoidalCategory DefectTQFT TensorValue

namespace FurtherTheory.SphereValues

universe v u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {a b c : A.data.D3}

/-- A cylinder between two spheres of the same sequences is an isomorphism. -/
theorem exists_iso {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    (r r' : SphereDiagram glyph X X') : ∃ e : r.obj ≅ r'.obj, r.IsTransition r' e.hom := by
  obtain ⟨t, ht⟩ := r.exists_isTransition r'
  obtain ⟨t', ht'⟩ := r'.exists_isTransition r
  exact ⟨⟨t, t', (ht.trans ht').unique r.isTransition_id, (ht'.trans ht).unique r'.isTransition_id⟩,
    ht⟩

section Cells

variable (P : Presentation glyph)

/-- The sphere of a presentation. -/
abbrev sphere (hglyph : glyph.IsLineOrFold) {f g : SurfaceWord A.data a b}
    (X X' : StepSequence G f g) : SphereDiagram glyph X X' :=
  ⟨P.sphere X X', P.sphereChart X X', hglyph⟩

/-- The isomorphism of a sphere with that of a presentation. -/
def toSphere {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    (r : SphereDiagram glyph X X') : r.obj ≅ P.sphere X X' :=
  (exists_iso r (sphere P r.isLineOrFold X X')).choose

/-- It is the cylinder between them. -/
theorem isTransition_toSphere {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    (r : SphereDiagram glyph X X') :
    r.IsTransition (sphere P r.isLineOrFold X X') (toSphere P r).hom :=
  (exists_iso r (sphere P r.isLineOrFold X X')).choose_spec

/-- It keeps the places. -/
theorem isSphereTransfer_toSphere {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    (r : SphereDiagram glyph X X') :
    IsSphereTransfer (sphereMark glyph X X') (fun x => (r.chart.toHomeomorph x).1)
      (fun x => ((P.sphereChart X X').toHomeomorph x).1) (toSphere P r).hom :=
  (isTransition_toSphere P r).isSphereTransfer

variable {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k)

/-- The value on a sphere of two sequences is that on the sphere of the presentation. -/
def value {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    (r : SphereDiagram glyph X X') : Z.obj r.obj ≃ₗ[k] Z.obj (P.sphere X X') :=
  (Z.mapIso (toSphere P r)).toLinearEquiv

/-- The comparison with the presentation is compatible with the values on cylinders. -/
theorem value_map {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    {r r' : SphereDiagram glyph X X'} {t : r.obj ⟶ r'.obj} (ht : r.IsTransition r' t)
    (x : Z.obj r.obj) : value P Z r' (Z.map t x) = value P Z r x := by
  have h : t ≫ (toSphere P r').hom = (toSphere P r).hom :=
    (ht.trans (isTransition_toSphere P r')).unique (isTransition_toSphere P r)
  change Z.map (toSphere P r').hom (Z.map t x) = Z.map (toSphere P r).hom x
  rw [← h, Z.map_comp, ConcreteCategory.comp_apply]

variable [Z.Monoidal]

/-- The ball over a sequence gives its identity. -/
theorem value_product {f g : SurfaceWord A.data a b} {X : StepSequence G f g}
    {r : SphereDiagram glyph X X} {W : DefectBordism (DefectObj.empty D) r.obj}
    (hW : W.IsBall (productMark glyph X) ![1, 1, 1] r.chart) :
    value P Z r (vec Z W.toHom) = (P.cellOperations Z).id₃ X :=
  (vec_comp Z _ _).symm.trans (congrArg (vec Z) (idBall_comp_sphereTransfer
    r.isLineOrTurn hW (P.idBall_isBall _) (isSphereTransfer_toSphere P r)))

/-- Stacked cubes give the vertical composition. -/
theorem value_vcomp {f g : SurfaceWord A.data a b} {X Y V : StepSequence G f g}
    {r : SphereDiagram glyph X Y} {s : SphereDiagram glyph Y V} {t : SphereDiagram glyph X V}
    {W : DefectBordism (r.obj.tensor s.obj) t.obj}
    (hW : W.IsBallWithHoles (vcompMark glyph X Y V) ![1, 1, 2] t.chart r.chart 0 s.chart
      (Pi.single 2 1))
    (x : Z.obj r.obj) (y : Z.obj s.obj) : value P Z t (bilin Z W.toHom x y) =
      (P.cellOperations Z).comp₃ (value P Z r x) (value P Z s y) :=
  map_bilin_eq Z (BallTransfer.vcomp r.isLineOrTurn hW (P.vcomp_isBall _ _ _)
    (isSphereTransfer_toSphere P t) (isSphereTransfer_toSphere P r)
    (isSphereTransfer_toSphere P s)) x y

/-- Cubes side by side give the horizontal composition. -/
theorem value_hcomp {f g h : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    {Y Y' : StepSequence G g h} {r : SphereDiagram glyph X X'} {s : SphereDiagram glyph Y Y'}
    {t : SphereDiagram glyph (X.comp Y) (X'.comp Y')}
    {W : DefectBordism (r.obj.tensor s.obj) t.obj}
    (hW : W.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
      ![1, 2, 1] t.chart r.chart (Pi.single 1 1) s.chart 0)
    (x : Z.obj r.obj) (y : Z.obj s.obj) : value P Z t (bilin Z W.toHom x y) =
      (P.cellOperations Z).hcomp₃ (value P Z r x) (value P Z s y) :=
  map_bilin_eq Z (BallTransfer.hcomp r.isLineOrTurn hW (P.hcomp_isBall _ _ _ _)
    (isSphereTransfer_toSphere P t) (isSphereTransfer_toSphere P r)
    (isSphereTransfer_toSphere P s)) x y

/-- Cubes behind one another give the Gray product. -/
theorem value_box {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'} {r : SphereDiagram glyph X X'}
    {s : SphereDiagram glyph Y Y'} {t : SphereDiagram glyph (X.box Y) (X'.box Y')}
    {W : DefectBordism (r.obj.tensor s.obj) t.obj}
    (hW : W.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] t.chart r.chart
      (Pi.single 0 1 + Pi.single 1 1) s.chart 0)
    (x : Z.obj r.obj) (y : Z.obj s.obj) : value P Z t (bilin Z W.toHom x y) =
      (P.cellOperations Z).box₃ (value P Z r x) (value P Z s y) :=
  map_bilin_eq Z (BallTransfer.box r.isLineOrTurn hW (P.box_isBall _ _ _ _)
    (isSphereTransfer_toSphere P t) (isSphereTransfer_toSphere P r)
    (isSphereTransfer_toSphere P s)) x y

/-- The cube of a crossing gives the tensorator. -/
theorem value_crossing {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    {X : StepSequence G f f'} {Y : StepSequence G g g'}
    {r : SphereDiagram glyph ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
      ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))))}
    {W : DefectBordism (DefectObj.empty D) r.obj}
    (hW : W.IsBall (crossingMark glyph X Y) ![2, 2, 1] r.chart) :
    value P Z r (vec Z W.toHom) = (P.cellOperations Z).tensorator X Y :=
  (vec_comp Z _ _).symm.trans (congrArg (vec Z) (BallTransfer.crossing
    r.isLineOrTurn hW (P.crossing_isBall _ _) (isSphereTransfer_toSphere P r)))

end Cells

section Duals

variable (P : DualPresentation A) {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k)
  [Z.Monoidal] {f g : SurfaceWord A.data a b}

/-- The arch over a 2-morphism gives its evaluation. -/
theorem value_arch {X : FoldedSequence f g}
    {r : SphereDiagram FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil}
    {W : DefectBordism (DefectObj.empty D) r.obj} (hW : W.IsBall (evMark X) ![1, 1, 1] r.chart) :
    value P.toPresentation Z r (vec Z W.toHom) =
      (P.dualOperations Z).ev X :=
  (vec_comp Z _ _).symm.trans (congrArg (vec Z)
    (BallTransfer.arch hW (P.evBall_isBall X) (isSphereTransfer_toSphere P.toPresentation r)))

/-- The valley over a 2-morphism gives its coevaluation. -/
theorem value_valley {X : FoldedSequence f g}
    {r : SphereDiagram FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X)}
    {W : DefectBordism (DefectObj.empty D) r.obj} (hW : W.IsBall (coevMark X) ![1, 1, 1] r.chart) :
    value P.toPresentation Z r (vec Z W.toHom) =
      (P.dualOperations Z).coev X :=
  (vec_comp Z _ _).symm.trans (congrArg (vec Z)
    (BallTransfer.valley hW (P.coevBall_isBall X) (isSphereTransfer_toSphere P.toPresentation r)))

/-- The straightening ball of a 1-morphism gives its triangulator. -/
theorem value_straightening
    {r : SphereDiagram FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f)}
    {W : DefectBordism (DefectObj.empty D) r.obj} (hW : W.IsStraighteningBall f r.chart) :
    value P.toPresentation Z r (vec Z W.toHom) =
      (P.dualOperations Z).triangulator f :=
  (vec_comp Z _ _).symm.trans (congrArg (vec Z) (BallTransfer.straightening hW
    (P.triangulatorBall_isBall f) (isSphereTransfer_toSphere P.toPresentation r)))

end Duals

end FurtherTheory.SphereValues

end
