/-
A functor of steps between the sides of a based manifold read in a theory of bends.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BendTheory

/-!
# Functors of steps read in a theory of bends

The boundary of a side of a based three-manifold is a based surface, and the side and the other part
of the manifold give a pair of handlebodies with that boundary. A functor of steps is read in a theory
of bends when its objects are subobjects of those of these pairs, on which based diffeomorphisms act
by their restrictions to the boundaries and the isomorphism of a bend is that of a circle and a dual
circle in the ball of the bend which bound discs there, the one in the new side and the other one
outside it.

## Main definitions

* `FurtherProofs.FloerNaturality.dyingLoops`: the loops of a surface that die in a set.
* `FurtherProofs.FloerNaturality.BoundsIn`: circles that bound a disc in a set.
* `FurtherProofs.FloerNaturality.SideReading`: functors of steps read in a theory of bends.
-/

noncomputable section

open CategoryTheory Set Metric Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F : BasedSurface} {M : Type*} [TopologicalSpace M]

/-- The loops of a surface that die in a set which holds its image. -/
def dyingLoops (i : C(F, M)) {A : Set M} (h : ∀ x, i x ∈ A) : Body F :=
  (FundamentalGroup.map ⟨fun x => (⟨i x, h x⟩ : A), by fun_prop⟩ F.point).ker

/-- The image of a closed curve of a surface bounds a disc in a set. -/
def BoundsIn (i : C(F, M)) (γ : SimpleClosedCurve (𝓡 2) F) (A : Set M) : Prop :=
  ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) A ∧
    ∀ t : ℝ, D (Circle.exp (2 * Real.pi * t)) = i (γ t)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C]

/-- A functor of steps read in a theory of bends. -/
structure SideReading (S : SideFunctor X C) (T : BendTheory C) where
  /-- The boundary of a side. -/
  surface : BasedSide X → BasedSurface
  /-- The inclusion of the boundary. -/
  incl (V : BasedSide X) : C(surface V, X.carrier)
  isSmoothEmbedding (V : BasedSide X) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (incl V)
  range_incl (V : BasedSide X) : range (incl V) = frontier V.carrier
  incl_point (V : BasedSide X) : incl V (surface V).point = X.basepoint
  /-- The pair of handlebodies of a side and the rest of the manifold. -/
  pair (V : BasedSide X) : T.Pair (surface V)
  lower_pair (V : BasedSide X) (h : ∀ x, incl V x ∈ closure V.carrier) :
    T.lower (pair V) = dyingLoops (incl V) h
  upper_pair (V : BasedSide X) (h : ∀ x, incl V x ∈ V.carrierᶜ) :
    T.upper (pair V) = dyingLoops (incl V) h
  /-- The object of a side in that of its pair. -/
  hom (V : BasedSide X) : S.obj V ⟶ T.obj (pair V)
  mono_hom (V : BasedSide X) : Mono (hom V)
  exists_diffeo {U V : BasedSide X} (d : BasedDiffeomorphism X X)
    (h : d.toDiffeomorph '' U.carrier = V.carrier) :
    ∃ g : Diffeo (surface U) (surface V), ∀ x, incl V (g x) = d (incl U x)
  move_pair {U V : BasedSide X} (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' U.carrier = V.carrier) (g : Diffeo (surface U) (surface V))
    (hg : ∀ x, incl V (g x) = d (incl U x)) : T.move g (pair U) = pair V
  carry_hom {U V : BasedSide X} (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (h : d.toDiffeomorph '' U.carrier = V.carrier) (g : Diffeo (surface U) (surface V))
    (hg : ∀ x, incl V (g x) = d (incl U x)) :
    (S.carry d hd h).hom ≫ hom V = hom U ≫ (T.map g (move_pair d hd h g hg)).hom
  exists_bend {U V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3} {φ : S.obj U ≅ S.obj V}
    (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source) (hφ : S.IsBend ψ φ) :
    ∃ (K : Cut (surface V)) (e : K.Dual) (h : Diffeo (surface U) K.base)
      (hP : T.bend K e (T.move h (pair U)) = pair V),
      BoundsIn (incl V) K.curve (closure V.carrier ∩ ψ.symm '' closedBall 0 128) ∧
      BoundsIn (incl V) e.curve (V.carrierᶜ ∩ ψ.symm '' closedBall 0 128) ∧
      (∀ x y, incl U x = incl V y → incl U x ∉ ψ.symm '' closedBall 0 128 →
        h x = K.cap.toFun y) ∧
      φ.hom ≫ hom V = hom U ≫ (T.map h rfl ≪≫ T.bendIso K e (T.move h (pair U)) ≪≫
        eqToIso (congrArg T.obj hP)).hom

end FurtherProofs.FloerNaturality

end
