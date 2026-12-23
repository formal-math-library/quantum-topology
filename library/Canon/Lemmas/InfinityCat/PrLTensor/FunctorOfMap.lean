import Canon.InfinityCat.PrLModules
import Canon.Lemmas.InfinityCat.CatTransfer.EdgeEnds
import Canon.Lemmas.InfinityCat.ModuleCategory.ConnectedMaps

/-!
# The symmetric monoidal functor of a map of commutative algebras

A commutative algebra among presentable infinity-categories classifies a symmetric monoidal
infinity-category, a fibration over `N(Fin_*)`, and a map of algebras classifies a functor over
`N(Fin_*)` between these.

See more: Lurie, *Higher algebra*, Remark 4.8.1.9.

## Main definitions

* `InfinityCat.PrLTensor.edgeDiagram`: the diagram on `N(Fin_*) × Δ¹` of a map of algebras.
* `InfinityCat.PrLTensor.IsFunctorOfMap`: the map of algebras is the functor.

## Main results

* `InfinityCat.PrLTensor.IsFunctorOfMap.areNaturallyEquivalentOver`: the underlying functors.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open FurtherTheory

noncomputable section

namespace InfinityCat.PrLTensor

variable {a b : (commutativeAlgebras proj.{w, u}) _⦋0⦌}

/-- The diagram of infinity-categories on `N(Fin_*) × Δ¹` of a map of commutative algebras. -/
def edgeDiagram (h : Edge a b) :
    SSet.uliftFunctor.{u + 1, u}.obj (NFin.{u} ⊗ Δ[1]) ⟶ CatInfty.{u} :=
  mapDiagram (𝟙 _) (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm h.edge.1))

/-- The diagram of a map of algebras, from its transformation over the small `N(Fin_*)`. -/
theorem edgeDiagram_eq (h : Edge a b)
    {t : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⊗ Δ[1] ⟶ PrLTensor.{w, u}}
    (ht : NFin.ofULift ▷ Δ[1] ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm h.edge.1) = t) :
    edgeDiagram h = (LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌).inv ≫ t ≫ inclusion ≫
      CatInftyTimes.product := by
  subst ht
  rfl

/-- The diagram of a map of algebras starts at that of its source. -/
theorem source_edgeDiagram (h : Edge a b) :
    algebraDiagram a = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ edgeDiagram h :=
  congrArg diagram (CatTransfer.homVertexEquiv_symm_ends
    (h.map (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u}).ι)).1.symm

/-- The diagram of a map of algebras ends at that of its target. -/
theorem target_edgeDiagram (h : Edge a b) :
    algebraDiagram b = SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ edgeDiagram h :=
  congrArg diagram (CatTransfer.homVertexEquiv_symm_ends
    (h.map (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u}).ι)).2.symm

/-- Let the commutative algebras `a` and `b` classify `X` and `Y` over `N(Fin_*)`, by `c` and `d`.
The map `h` from `a` to `b` *is* the functor `g` from `X` to `Y` if the fibration on
`N(Fin_*) × Δ¹` that it classifies maps to `Y`, keeping coCartesian edges, by `g` at the start and
by the identity at the end. -/
def IsFunctorOfMap (h : Edge a b) {X Y : SSet.{u}} (c : catElements (algebraDiagram a) ⟶ X)
    (d : catElements (algebraDiagram b) ⟶ Y) (q : Y ⟶ NFin.{u}) (g : X ⟶ Y) : Prop :=
  ConnectsMaps (source_edgeDiagram h) (target_edgeDiagram h) q (c ≫ g) d

/-- The functor underlying an edge is that of an equal edge between equal vertices. -/
theorem functor_ofEq {x y x' y' : CatInfty.{u} _⦋0⦌} (e : Edge x y) (hx : x = x') (hy : y = y') :
    (CatInfty.functor (e.ofEq hx hy)).hom =
      eqToHom (congrArg (fun v => (CatInfty.obj v).obj) hx.symm) ≫ (CatInfty.functor e).hom ≫
        eqToHom (congrArg (fun v => (CatInfty.obj v).obj) hy) := by
  subst hx hy
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The infinity-category underlying an algebra is the value of its diagram at `{*, 1}`. -/
theorem app_forgetAlgebra (a : (commutativeAlgebras proj.{w, u}) _⦋0⦌) :
    forgetAlgebra.app _ a = (algebraDiagram a).app _ ⟨NFin.pt 1⟩ :=
  congrArg (fun x => (inclusion ≫ CatInftyTimes.product).app _ x)
    ((congrArg _ (Equiv.apply_symm_apply _ a.1).symm).trans (evalVertex_homVertexEquiv _ _))

/-- The functor underlying a map of algebras is that of its diagram at `{*, 1}`. -/
theorem functor_eq_algebraFunctor (h : Edge a b)
    {e : Edge ((algebraDiagram a).app _ ⟨NFin.pt 1⟩) ((algebraDiagram b).app _ ⟨NFin.pt 1⟩)}
    (he : e.edge = (h.map forgetAlgebra).edge) : (CatInfty.functor e).hom = algebraFunctor h := by
  obtain rfl : e = (h.map forgetAlgebra).ofEq (app_forgetAlgebra a) (app_forgetAlgebra b) :=
    Edge.ext he
  exact functor_ofEq _ _ _

/-- A map of algebras has the functor that it is underneath. -/
theorem IsFunctorOfMap.areNaturallyEquivalentOver {h : Edge a b} {X Y : SSet.{u}}
    {c : catElements (algebraDiagram a) ⟶ X} {d : catElements (algebraDiagram b) ⟶ Y}
    {q : Y ⟶ NFin.{u}} {g : X ⟶ Y} (hq : IsCoCartesianFibration q)
    (hg : IsFunctorOfMap h c d q g) : AreNaturallyEquivalentOver q
      (algebraFunctor h ≫ regularComparison b d) (regularComparison a c ≫ g) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let S := SSet.yonedaEquiv.symm h.edge.1
  have hS : MonoidalClosed.curry (MonoidalClosed.uncurry S) ≫ evalVertex _ (NFin.pt 1) =
      lift (SSet.const (NFin.pt 1)) (𝟙 _) ≫ MonoidalClosed.uncurry S := by
    rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
      ← Category.id_comp (MonoidalClosed.curry _), ← lift_whiskerLeft_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  have he : (h.map forgetAlgebra).edge =
      (edgeDiagram h).app _ ⟨SSet.yonedaEquiv (lift (SSet.const (NFin.pt 1)) (𝟙 Δ[1]))⟩ := by
    refine congrArg ((inclusion ≫ CatInftyTimes.product).app (op ⦋1⦌)) ?_
    have h' := congrArg SSet.yonedaEquiv hS
    rw [MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at h'
    exact h'
  have key := ConnectsMaps.areNaturallyEquivalentOver hq hg (NFin.pt 1)
    ((h.map forgetAlgebra).ofEq (app_forgetAlgebra a) (app_forgetAlgebra b)) he
  rw [functor_eq_algebraFunctor h rfl] at key
  exact CatTransfer.areNaturallyEquivalentOver_symm hq key

end InfinityCat.PrLTensor
