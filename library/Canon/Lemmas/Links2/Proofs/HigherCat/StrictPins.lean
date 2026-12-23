import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreRows
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Translation

/-!
# Strict spaces of morphisms in the pinned space

The pinned space of a bisimplicial space replaces its objects by a discrete set of marks: its
points over a row are points of the row with paths from their vertices to marks. A space of
simplices whose vertices are degenerate objects maps to it with constant paths.

## Main results

* `Published2.Links.HigherCat.toPinned`: the map to the pinned space.
* `Published2.Links.HigherCat.toPinned_map`, `toPinned_comp_ι`
* `Published2.Links.HigherCat.homToLine`, `isWeakEquivalence_homToLine`: the strict space of
  morphisms in the homotopy fibre.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen

namespace Published2.Links.HigherCat

section Marks

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {N M : ℕ}
  {Z Z' : SimplicialObject SSet.{u}} {v : Fin (N + 1) → levelPoint Y 0}

/-- The map from a simplicial space to the constant point. -/
def toConstPoint (Z : SimplicialObject SSet.{u}) :
    Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u}) where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The vertices of the points of a simplicial space over a row are the given marks. -/
def HasMarks (φ : Z ⟶ Y _⦋N⦌) (v : Fin (N + 1) → levelPoint Y 0) : Prop :=
  φ ≫ (vertexLeg Y).app (op ⦋N⦌) =
    toConstPoint Z ≫ marksPoint Y v ≫ (markLeg Y).app (op ⦋N⦌)

/-- The vertices of the point of given marks. -/
theorem marksPoint_comp_π (v : Fin (N + 1) → levelPoint Y 0) (b : SimplexCategoryᵒᵖ)
    (i : Fin (N + 1)) :
    (marksPoint Y v ≫ (markLeg Y).app (op ⦋N⦌)).app b ≫ vertexPower.π (op ⦋N⦌) _ i =
      SSet.const (((Y _⦋0⦌).map (SimplexCategory.const b.unop ⦋0⦌ 0).op).app (op ⦋0⦌) (v i)) :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ =>
    NatTrans.naturality_apply ((Y _⦋0⦌).map (SimplexCategory.const b.unop ⦋0⦌ 0).op)
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (v i))

/-- The vertices can be checked one by one. -/
theorem hasMarks_of_forall {φ : Z ⟶ Y _⦋N⦌}
    (h : ∀ b i, φ.app b ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op).app b =
      SSet.const (((Y _⦋0⦌).map (SimplexCategory.const b.unop ⦋0⦌ 0).op).app (op ⦋0⦌) (v i))) :
    HasMarks φ v := by
  refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun i => (h b i).trans ?_)
  exact ((Category.assoc _ _ _).trans ((congrArg ((toConstPoint Z).app b ≫ ·)
    (marksPoint_comp_π v b i)).trans (SSet.comp_const _ _))).symm

/-- The vertices of the parts along a map of ordinals. -/
theorem HasMarks.map {φ : Z ⟶ Y _⦋N⦌} (h : HasMarks φ v) (θ : ⦋M⦌ ⟶ ⦋N⦌) :
    HasMarks (φ ≫ Y.map θ.op) (v ∘ θ.toOrderHom) := by
  unfold HasMarks
  rw [Category.assoc, (vertexLeg Y).naturality θ.op, ← Category.assoc, h, Category.assoc,
    Category.assoc, ← (markLeg Y).naturality θ.op, ← marksPoint_map, Category.assoc]

/-- The map to the pinned space with the given marks and constant paths. -/
noncomputable def toPinned (φ : Z ⟶ Y _⦋N⦌) (h : HasMarks φ v) : Z ⟶ (pinned Y).obj (op ⦋N⦌) :=
  hoPullbackFunctor.lift h ≫ markFibreι Y v

/-- The parts of a point of the pinned space with constant paths. -/
theorem toPinned_map (φ : Z ⟶ Y _⦋N⦌) (h : HasMarks φ v) (θ : ⦋M⦌ ⟶ ⦋N⦌) :
    toPinned φ h ≫ (pinned Y).map θ.op = toPinned (φ ≫ Y.map θ.op) (h.map θ) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (markFibreMap_ι Y θ v).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  refine NatTrans.ext (funext fun b => ?_)
  exact (hoPullback.lift_map (congrArg (fun t => t.app b) h) _ _ _
    (congrArg (fun t => t.app b) ((vertexLeg Y).naturality θ.op).symm)
    (congrArg (fun t => t.app b) (marksPoint_markLeg_map Y θ v))).trans
    (hoPullback.lift_congr (p' := (φ ≫ Y.map θ.op).app b) (q' := (toConstPoint Z).app b) _ rfl
      (Category.comp_id _))

/-- The point of the row under a point of the pinned space with constant paths. -/
theorem toPinned_comp_ι (φ : Z ⟶ Y _⦋N⦌) (h : HasMarks φ v) :
    toPinned φ h ≫ (pinnedι Y).app (op ⦋N⦌) = φ := by
  refine NatTrans.ext (funext fun b => ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans ?_)
  exact hoPullback.lift_fst (congrArg (fun t => t.app b) h)

/-- The image of a point depends only on its image in the row and on the marks. -/
theorem toPinned_app_congr {v' : Fin (N + 1) → levelPoint Y 0} {φ : Z ⟶ Y _⦋N⦌}
    {φ' : Z' ⟶ Y _⦋N⦌} (h : HasMarks φ v) (h' : HasMarks φ' v') (hv : v = v')
    {b : SimplexCategoryᵒᵖ} {z : (Z.obj b) _⦋0⦌} {z' : (Z'.obj b) _⦋0⦌}
    (e : (φ.app b).app (op ⦋0⦌) z = (φ'.app b).app (op ⦋0⦌) z') :
    ((toPinned φ h).app b).app (op ⦋0⦌) z = ((toPinned φ' h').app b).app (op ⦋0⦌) z' := by
  subst hv
  refine congrArg (((markFibreι Y v).app b).app (op ⦋0⦌)) (eq_of_const_eq ?_)
  refine (SSet.const_comp z _).symm.trans (Eq.trans ?_ (SSet.const_comp z' _))
  refine (hoPullback.comp_lift (congrArg (fun t => t.app b) h) (SSet.const z)).trans
    (Eq.trans ?_ (hoPullback.comp_lift (congrArg (fun t => t.app b) h') (SSet.const z')).symm)
  exact hoPullback.lift_congr _ ((SSet.const_comp _ _).trans ((congrArg SSet.const e).trans
    (SSet.const_comp _ _).symm)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

end Marks

open Canon.MultiSimplicialSpace

section Line

variable {m : ℕ} {P : Canon.MultiSimplicialSpace.{0} (m + 1)}

/-- The ends of a morphism, in the first line. -/
theorem edgeSource_hom {p p' : P.Object} (f : (Hom p p').Object) :
    edgeSource (firstLine P) f.1 = lineObject p ∧ edgeTarget (firstLine P) f.1 = lineObject p' :=
  ⟨(vertexMap_hom f 0).symm, (vertexMap_hom f 1).symm⟩

/-- The ends of the morphisms between two objects are these objects. -/
theorem homι_comp_ends (p p' : P.Object) :
    (homι p p').app (op (Canon.MultiSimplex.zero m)) ≫
        lift ((firstLine P).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((firstLine P).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫
        lift (SSet.const (lineObject p)) (SSet.const (lineObject p')) := by
  rw [← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const]
  exact (isPullback_homι p p' (Canon.MultiSimplex.zero m)).w

/-- The strict space of morphisms in the homotopy fibre of the first line. -/
noncomputable def homToLine (p p' : P.Object) :
    (Hom p p').obj (op (Canon.MultiSimplex.zero m)) ⟶
      mapSpace (firstLine P) (lineObject p) (lineObject p') :=
  hoPullback.lift (homι_comp_ends p p')

/-- The point of a morphism in the homotopy fibre. -/
theorem homToLine_app {p p' : P.Object} (f : (Hom p p').Object) :
    (homToLine p p').app (op ⦋0⦌) f =
      mapSpace.point (firstLine P) f.1 (edgeSource_hom f).1 (edgeSource_hom f).2 := by
  unfold mapSpace.point
  refine (congrArg ((homToLine p p').app (op ⦋0⦌)) (SSet.yonedaEquiv_const f).symm).trans
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
  exact (hoPullback.comp_lift (homι_comp_ends p p') _).trans (hoPullback.lift_congr _
    (SSet.const_comp _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The strict space of morphisms of an injectively fibrant space is a homotopy fibre. -/
theorem isWeakEquivalence_homToLine (hP : Canon.IsInjectivelyFibrant P) (p p' : P.Object) :
    IsWeakEquivalence (homToLine p p') := by
  have h := fibration_source_target hP (Canon.MultiSimplex.zero m)
  have key : ∀ {f : (P.slice.obj (op ⦋1⦌)).obj (op (Canon.MultiSimplex.zero m)) ⟶ _}
    (w : (homι p p').app (op (Canon.MultiSimplex.zero m)) ≫ f =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫
        lift (SSet.const (lineObject p)) (SSet.const (lineObject p'))),
    lift (P.sourceMap.app (op (Canon.MultiSimplex.zero m)))
      (P.targetMap.app (op (Canon.MultiSimplex.zero m))) = f →
      IsWeakEquivalence (hoPullback.lift w) := by
    rintro _ w rfl
    exact isWeakEquivalence_hoPullback_lift_of_fibration_fst
      (isPullback_homι p p' (Canon.MultiSimplex.zero m))
  refine key (homι_comp_ends p p') ?_
  rw [← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const]
  rfl

end Line

section Pins

variable {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} (n + 2)} {a c : ℕ}
  {P P' : Canon.MultiSimplicialSpace.{0} (n + 1)}

/-- An object as a mark. -/
def objectMark (x : X.Object) : levelPoint (firstTwo X) 0 :=
  degenerate x ((firstTwoIndex n).obj (⦋0⦌, ⦋0⦌))

/-- The degenerate images of a mark in the second direction. -/
theorem map_objectMark (x : X.Object) (b : SimplexCategoryᵒᵖ) :
    (((firstTwo X) _⦋0⦌).map (SimplexCategory.const b.unop ⦋0⦌ 0).op).app (op ⦋0⦌) (objectMark x) =
      objectSimplex x ((Canon.MultiSimplex.cons n).obj (b.unop, Canon.MultiSimplex.zero n)) := by
  refine (map_map_app X _ _ x).trans ?_
  refine congrArg (fun r => (X.map (Quiver.Hom.op r)).app (op ⦋0⦌) x) (funext fun i => ?_)
  exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _

/-- The vertices of a space over a level of the first direction are the given objects. -/
def HasVertices (ψ : P ⟶ X.slice.obj (op ⦋a⦌)) (v : Fin (a + 1) → X.Object) : Prop :=
  ∀ k i, ψ.app (op k) ≫ (X.slice.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op).app (op k) =
    SSet.const (objectSimplex (v i) k)

/-- The simplices with given vertices. -/
theorem hasVertices_chainι (v : Fin (a + 1) → X.Object) :
    HasVertices (chainι (a := ⦋a⦌) v) v := fun k i =>
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun s =>
    (mem_chainSubcomplex_iff (a := ⦋a⦌) v k s.1).1 s.2 i)

/-- The morphisms between two objects. -/
theorem hasVertices_homι (x y : X.Object) : HasVertices (a := 1) (homι x y) ![x, y] := fun k i => by
  have h := (isPullback_homι x y k).w
  fin_cases i
  · refine (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
      (homι x y).app (op k) ≫ (X.slice.map θ.op).app (op k))
        (SimplexCategory.δ_one_eq_const).symm).trans ?_
    simpa [sourceMap] using congrArg (· ≫ fst _ _) h
  · refine (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ =>
      (homι x y).app (op k) ≫ (X.slice.map θ.op).app (op k))
        (SimplexCategory.δ_zero_eq_const).symm).trans ?_
    simpa [targetMap] using congrArg (· ≫ snd _ _) h

/-- The first line of a space over a level, as a simplicial space over the row. -/
def rowMap (ψ : P ⟶ X.slice.obj (op ⦋a⦌)) : firstLine P ⟶ (firstTwo X) _⦋a⦌ where
  app b := ψ.app (op ((Canon.MultiSimplex.cons n).obj (b.unop, Canon.MultiSimplex.zero n)))
  naturality _ _ _ := ψ.naturality _

/-- Given objects as vertices are given marks. -/
theorem HasVertices.hasMarks {ψ : P ⟶ X.slice.obj (op ⦋a⦌)} {v : Fin (a + 1) → X.Object}
    (h : HasVertices ψ v) : HasMarks (rowMap ψ) (objectMark ∘ v) := by
  refine hasMarks_of_forall fun b i => ?_
  refine (congrArg (ψ.app _ ≫ ·) (firstTwo_map (X := X)
    (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) b.unop)).trans ((h _ i).trans ?_)
  exact congrArg SSet.const (map_objectMark (v i) b).symm

end Pins

end Published2.Links.HigherCat
