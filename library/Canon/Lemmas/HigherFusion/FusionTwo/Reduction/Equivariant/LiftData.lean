/-
Lifts of module 2-functors to equivariant objects: the data.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModuleMerge

/-!
# Lifts to equivariant objects

A module 2-functor `S` into a module 2-category with a weak action lifts to equivariant objects
when it comes with module transformations `S ⟶ S ⋙ F g` whose components are equivalences and
module modifications that merge two of them into one, coherently for three.

* `HigherFusion.Reduction.ModuleMerge.LiftData`: the data.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction.ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M} {K : Type} [Mul K]
  {N : Type u₂} [Bicategory.{w₂, v₂} N] {B : ModuleTwoCategory MC N}

/-- The data of a lift of a module 2-functor to equivariant objects. -/
structure LiftData (W : ModuleMerge A K) (S : ModuleTwoFunctor B A) where
  /-- The module transformations. -/
  P (g : K) : ModuleTwoFunctor.Transformation S (S.comp (W.F g))
  /-- Their components are equivalences. -/
  P_isEquivalence (g : K) (X : N) : Bicategory.IsEquivalence ((P g).trans.app X)
  /-- The merging cells. -/
  μ {g h u : K} (p : g * h = u) (X : N) :
    W.mergeData.prodPath ⟨S.obj X, fun i => (P i).trans.app X⟩ p ≅ (P u).trans.app X
  /-- The merging cells are natural. -/
  μ_natural {g h u : K} (p : g * h = u) {X Y : N} (f : X ⟶ Y) :
    SquareComm
      (W.mergeData.prodSquare (X := ⟨S.obj X, fun i => (P i).trans.app X⟩)
        (Y := ⟨S.obj Y, fun i => (P i).trans.app Y⟩) p
        ⟨S.map f, fun i => (P i).trans.naturality f⟩)
      ((P u).trans.naturality f) (μ p X).hom (μ p Y).hom
  /-- The merging cells commute with the comparisons. -/
  μ_module {g h u : K} (p : g * h = u) (c : C) (X : N) :
    SquareComm
      (W.mergeData.prodSquare
        (X := (W.endo c).pointedObj ⟨S.obj X, fun i => (P i).trans.app X⟩)
        (Y := ⟨S.obj (B.actObj c X), fun i => (P i).trans.app (B.actObj c X)⟩) p
        ⟨S.χApp c X, fun i => (P i).comparison c X ≪≫ (α_ _ _ _).symm⟩)
      ((P u).comparison c X ≪≫ (α_ _ _ _).symm)
      ((λ_ _).symm ≪≫ (W.endo c).pathLift ⟨S.obj X, fun i => (P i).trans.app X⟩ p ≪≫
        whiskerRightIso ((actLeft A c).map₂Iso (μ p X)) ((W.F u).χApp c (S.obj X))).hom
      (μ p (B.actObj c X)).hom
  /-- The two ways of merging three agree. -/
  coherence {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n)
      (X : N) :
    wayFirst (W.F l).toPseudofunctor (μ p X) (μ r X) =
      waySecond (W.α p q r s (S.obj X)) ((W.m q).trans.naturality ((P g).trans.app X)) (μ q X)
        (μ s X)

namespace LiftData

variable {W : ModuleMerge A K} {S : ModuleTwoFunctor B A} (L : W.LiftData S)

/-- The image of an object. -/
def obj (X : N) : W.mergeData.Equivariant where
  obj := S.obj X
  pt i := (L.P i).trans.app X
  pt_isEquivalence i := L.P_isEquivalence i X
  μ p := L.μ p X
  coherence p q r s := L.coherence p q r s X

/-- The image of a 1-morphism. -/
def map {X Y : N} (f : X ⟶ Y) : L.obj X ⟶ L.obj Y :=
  ⟨⟨S.map f, fun i => (L.P i).trans.naturality f⟩, fun _ _ _ p => L.μ_natural p f⟩

/-- The comparison with acting. -/
def χHom (c : C) (X : N) : (W.endo c).obj (L.obj X) ⟶ L.obj (B.actObj c X) :=
  ⟨⟨S.χApp c X, fun i => (L.P i).comparison c X ≪≫ (α_ _ _ _).symm⟩,
    fun _ _ _ p => L.μ_module p c X⟩

end LiftData

end HigherFusion.Reduction.ModuleMerge
