import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.SpacesProduct
import Canon.Lemmas.FurtherNotions.YonedaRigid.SpaceFibrations

/-!
# Maps acting on the points of the values of a simplicial functor

A simplicial functor `T` to Kan complexes lets the maps `x ⟶ y` act on a point `t` of `T x`, which
gives a map from the mapping object to `T y`.  Up to homotopy it depends only on the path component
of `t`.

## Main definitions and results

* `FurtherNotions.YonedaRigid.evalVertex`: the value of a family of maps at a vertex.
* `FurtherNotions.YonedaRigid.orbit`: the action on a point, with `mk_orbit_eq`.
-/

universe w

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
open CartesianMonoidalCategory (fst snd lift comp_lift)
open InfinityCat.SpacesProduct (Kan)
open HigherCat (HomotopyClass)

noncomputable section

namespace FurtherNotions.YonedaRigid

/-- The value of a family of maps on a family of points. -/
def evalMap (A B : SSet.{w}) : sHom A B ⊗ A ⟶ B where
  app d := ↾fun q => q.1.app d (𝟙 d) q.2
  naturality d d' θ := by
    ext q
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (q.1.naturality θ (𝟙 d)) q.2)
    exact congrArg (fun φ => q.1.app d' φ (A.map θ q.2))
      ((Category.comp_id θ).trans (Category.id_comp θ).symm)

/-- The value of a family of maps at a vertex. -/
def evalVertex {A : SSet.{w}} (a : A _⦋0⦌) (B : SSet.{w}) : sHom A B ⟶ B :=
  lift (𝟙 _) (SSet.const a) ≫ evalMap A B

/-- The value at a vertex commutes with composition. -/
theorem postMap_evalVertex {A : SSet.{w}} (a : A _⦋0⦌) {B Z : SSet.{w}} (p : B ⟶ Z) :
    postMap A p ≫ evalVertex a Z = evalVertex a B ≫ p := by
  ext d f
  rfl

/-- The value at a vertex after composition with a map is the value at its image. -/
theorem sPrecomp_evalVertex {A A' : SSet.{w}} (g : A ⟶ A') (a : A _⦋0⦌) (B : SSet.{w}) :
    sPrecomp g B ≫ evalVertex a B = evalVertex (g.app _ a) B := by
  ext d f
  change f.app d (𝟙 d) (g.app d (A.map _ a)) = f.app d (𝟙 d) (A'.map _ _)
  rw [NatTrans.naturality_apply]

/-- The values at homotopic points are homotopic. -/
theorem mk_evalVertex_eq {A : SSet.{w}} {t t' : Δ[0] ⟶ A} (H : SSet.Homotopy t t') (B : SSet.{w}) :
    HomotopyClass.mk (evalVertex (SSet.yonedaEquiv t) B) =
      HomotopyClass.mk (evalVertex (SSet.yonedaEquiv t') B) := by
  have key : ∀ s : Δ[0] ⟶ A,
      stdSimplex.isTerminalObj₀.from (sHom A B) ≫ s = SSet.const (SSet.yonedaEquiv s) := fun s => by
    rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from (sHom A B)) (SSet.yonedaEquiv s)]
    exact congrArg _ (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm)
  refine HomotopyClass.mk_eq_of_homotopy
    { h := lift (fst _ _) (stdSimplex.isTerminalObj₀.from _ ▷ Δ[1] ≫ H.h) ≫ evalMap A B
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
  · rw [← Category.assoc, comp_lift, ι₀_fst, ι₀_comp_assoc, H.h₀, key]
    rfl
  · rw [← Category.assoc, comp_lift, ι₁_fst, ι₁_comp_assoc, H.h₁, key]
    rfl
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Points of a function complex that are homotopic as maps are homotopic. -/
theorem nonempty_homotopy_of_mk_eq {A B : SSet.{w}} [KanComplex B] {g g' : A ⟶ B}
    (h : HomotopyClass.mk g = HomotopyClass.mk g') {j j' : Δ[0] ⟶ sHom A B}
    (hj : SSet.yonedaEquiv j = InfinityCat.MapEdge.mapVertex g)
    (hj' : SSet.yonedaEquiv j' = InfinityCat.MapEdge.mapVertex g') :
    Nonempty (SSet.Homotopy j j') := by
  obtain ⟨H⟩ := HigherCat.nonempty_homotopy_of_mk_eq h
  let e := InfinityCat.MapEdge.mapEdge H.h H.h₀ H.h₁
  have key : ∀ s : Δ[0] ⟶ sHom A B, s = SSet.const (SSet.yonedaEquiv s) := fun s =>
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  exact ⟨{ h := snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
           h₀ := (InfinityCat.ι₀_snd_edge e _).trans (hj ▸ (key j).symm)
           h₁ := (InfinityCat.ι₁_snd_edge e _).trans (hj' ▸ (key j').symm)
           rel := by
            ext _ ⟨⟨_, hx⟩, _⟩
            simp at hx }⟩

variable {C : Type (w + 1)} [Category.{w} C] [SimplicialCategory C]

/-- The maps out of an object act on a point of the value of a simplicial functor. -/
def orbit (T : EnrichedFunctor SSet.{w} C Kan.{w}) {x : C} (t : (T.obj x).obj _⦋0⦌) (y : C) :
    sHom x y ⟶ (T.obj y).obj :=
  T.map x y ≫ evalVertex t (T.obj y).obj

/-- Homotopic points have homotopic actions. -/
theorem mk_orbit_eq (T : EnrichedFunctor SSet.{w} C Kan.{w}) {x : C} {t t' : Δ[0] ⟶ (T.obj x).obj}
    (H : SSet.Homotopy t t') (y : C) :
    HomotopyClass.mk (orbit T (SSet.yonedaEquiv t) y) =
      HomotopyClass.mk (orbit T (SSet.yonedaEquiv t') y) :=
  HomotopyClass.mk_comp_congr_right (T.map x y) (mk_evalVertex_eq H _)

end FurtherNotions.YonedaRigid
