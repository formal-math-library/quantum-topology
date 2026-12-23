import Canon.Lemmas.InfinityCat.CatElements.StageExtension
import Canon.Lemmas.InfinityCat.CatElements.StageChains

/-!
# Diagrams on stages with trivial transport

An element of a constant diagram with value `X` over a simplex is a family of maps from the
chains of stages at its vertices to `X` that does not see extension by paths.  A simplex of `X`
gives one that only sees the starts of the stages.

## Main definitions and results

* `InfinityCat.startOperator`: the starts of a chain of stages, as an operator.
* `InfinityCat.stageDiagrams X`: the simplicial set of these families.
* `InfinityCat.toStageDiagrams X`: the families that a simplex gives.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

variable {e e' d d' : SimplexCategoryᵒᵖ}

/-- The starts of a chain of stages, as an operator. -/
def startOperator {j : Idx.{u} e} (v : (StageChains j).obj d) : e ⟶ d :=
  Quiver.Hom.op (X := d.unop) (Y := e.unop)
    (SimplexCategory.Hom.mk ⟨fun l => (v.obj l).start.as.down,
      fun _ _ h => (leOfHom (v.map (homOfLE h))).1⟩)

theorem startOperator_map {j : Idx.{u} e} (v : (StageChains j).obj d) (θ : d ⟶ d') :
    startOperator ((StageChains j).map θ v) = startOperator v ≫ θ :=
  rfl

theorem startOperator_push (φ : e ⟶ e') {j : Idx.{u} e'} (v : (StageChains j).obj d) :
    startOperator (StageChains.push (idxMap φ) v) = φ ≫ startOperator v :=
  rfl

theorem startOperator_comp {i j : Idx.{u} e} (v : (StageChains i).obj d)
    (w : (Chains i j).obj d) : startOperator (StageChains.comp v w) = startOperator v :=
  rfl

variable (X : SSet.{u})

/-- The families of maps from the chains of stages that do not see extension by paths. -/
def StageDiagram (e : SimplexCategoryᵒᵖ) : Type u :=
  {D : ∀ j : Idx.{u} e, StageChains j ⟶ X //
    ∀ (i j : Idx.{u} e) (d : SimplexCategoryᵒᵖ) (v : (StageChains i).obj d)
      (w : (Chains i j).obj d), (D j).app d (StageChains.comp v w) = (D i).app d v}

variable {X}

theorem StageDiagram.ext' {D D' : StageDiagram X e}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (j : Idx.{u} e) (v : (StageChains j).obj d),
      (D.1 j).app d v = (D'.1 j).app d v) : D = D' :=
  Subtype.ext (funext fun j => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ (h d j))

theorem StageDiagram.congr (D : StageDiagram X e) {j j' : Idx.{u} e}
    {v : (StageChains j).obj d} {v' : (StageChains j').obj d}
    (h : (⟨j, v⟩ : Σ k : Idx.{u} e, (StageChains k).obj d) = ⟨j', v'⟩) :
    (D.1 j).app d v = (D.1 j').app d v' := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  rfl

/-- The image of a family under a simplicial operator. -/
def StageDiagram.map (φ : e ⟶ e') (D : StageDiagram X e) : StageDiagram X e' :=
  ⟨fun j => nerveMap (Stage.functor (idxMap φ) (SimplicialThickening.mk j)) ≫ D.1 (idxMap φ j),
    fun i j d v w => by
      change (D.1 _).app d (StageChains.push (idxMap φ) (StageChains.comp v w)) = _
      rw [StageChains.push_comp]
      exact D.2 _ _ d _ _⟩

theorem StageDiagram.map_app (φ : e ⟶ e') (D : StageDiagram X e) (j : Idx.{u} e')
    (v : (StageChains j).obj d) :
    ((D.map φ).1 j).app d v = (D.1 (idxMap φ j)).app d (StageChains.push (idxMap φ) v) :=
  rfl

variable (X)

/-- The simplicial set of families of maps from the chains of stages that do not see extension
by paths. -/
def stageDiagrams : SSet.{u} where
  obj e := StageDiagram X e
  map φ := ↾(StageDiagram.map φ)
  map_id e := by
    ext D
    exact StageDiagram.ext' fun d j v =>
      D.congr (StageChains.sigma_push_eq (idxMap (𝟙 e)) v fun _ _ => rfl)
  map_comp {e e' e''} φ ψ := by
    ext D
    exact StageDiagram.ext' fun d j v =>
      D.congr (StageChains.sigma_push_push (idxMap ψ) (idxMap φ) v)

/-- The family that a simplex gives: it only sees the starts. -/
def toStageDiagrams : X ⟶ stageDiagrams X where
  app e := ↾fun x =>
    (⟨fun _ => { app := fun d => ↾fun v => X.map (startOperator v) x
                 naturality := fun d d' θ => by
                   ext v
                   exact Functor.map_comp_apply X (startOperator v) θ x },
      fun _ _ _ _ _ => rfl⟩ : StageDiagram X e)
  naturality e e' φ := by
    ext x
    exact StageDiagram.ext' fun d j v =>
      (Functor.map_comp_apply X φ (startOperator v) x).symm

theorem toStageDiagrams_app (x : X.obj e) (j : Idx.{u} e) (v : (StageChains j).obj d) :
    (((toStageDiagrams X).app e x : StageDiagram X e).1 j).app d v =
      X.map (startOperator v) x :=
  rfl

end InfinityCat
