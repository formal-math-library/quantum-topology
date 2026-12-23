/-
Functors of steps which are natural for diffeomorphisms.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor

/-!
# Natural functors of steps

A functor of steps is natural when the isomorphisms of a bend depend only on a neighbourhood of its
ball and are carried along by diffeomorphisms, and when a diffeomorphism joined to the identity by
diffeomorphisms which all keep a side acts trivially on that side.

## Main definitions

* `FurtherTheory.FloerNaturality.SideFunctor.IsNatural`.
-/

noncomputable section

open CategoryTheory FloerAnalysis
open scoped Manifold ContDiff

universe u v

namespace FurtherTheory.FloerNaturality.SideFunctor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] (S : SideFunctor X C)

/-- Diffeomorphisms joined to the identity by diffeomorphisms that keep a side act trivially on it,
and the isomorphisms of bends are natural for smaller charts and for diffeomorphisms. -/
structure IsNatural : Prop where
  carry_of_keep {U : BasedSide X} {Ψ : ℝ → BasedDiffeomorphism X X}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.carrier => Ψ q.1 q.2)
    (h0 : ∀ x, Ψ 0 x = x) (hU : ∀ t, (Ψ t).toDiffeomorph '' U.carrier = U.carrier)
    (hd : (Ψ 1).IsIsotopicToId) : S.carry (Ψ 1) hd (hU 1) = Iso.refl (S.obj U)
  isBend_restr {U V : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3} {φ : S.obj U ≅ S.obj V}
    (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source) (hφ : S.IsBend ψ φ)
    {O : Set X.carrier} (hO : IsOpen O) (h : IsBendIn (ψ.restr O) U.carrier V.carrier) :
    S.IsBend (ψ.restr O) φ
  isBend_carry {U V U' V' : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}
    {φ : S.obj U ≅ S.obj V} (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source)
    (hφ : S.IsBend ψ φ) (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
    (hU : d.toDiffeomorph '' U'.carrier = U.carrier)
    (hV : d.toDiffeomorph '' V'.carrier = V.carrier) :
    S.IsBend (d.toDiffeomorph.toHomeomorph.transOpenPartialHomeomorph ψ)
      (S.carry d hd hU ≪≫ φ ≪≫ (S.carry d hd hV).symm)

end FurtherTheory.FloerNaturality.SideFunctor

end
