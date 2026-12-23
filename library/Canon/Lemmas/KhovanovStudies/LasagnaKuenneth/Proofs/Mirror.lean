/-
The Künneth clause of the product of the mirrored theory.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Proofs.Links

/-!
# The Künneth clause of the mirrored product

Over a field the products of degrees `a` and `c - a` of the mirrored theory of foam homology give
the homology of degree `c` of the union of two separated links.

## Main results

* `KhovanovStudies.LasagnaKuenneth.bijective_toModule_mirrorMul`: **the clause.**
-/

open Knot FoamCat Lasagna Lasagna.GlTwo FloerLinks FurtherProofs.LasagnaAlgebra
open KhovanovStudies.LasagnaAlgebra
open scoped Manifold ContDiff DirectSum TensorProduct

noncomputable section

namespace KhovanovStudies.LasagnaKuenneth

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {k : Type} [Field k]

variable (hone : Ball.HasOneMovieMap N k) (hD : Ball.HasMovieDegree N k)
  (hM : Ball.HasLinkMaps N k) (hμ : IsMovieNatural (diagramMul N k)) (hN : 2 ≤ N)
  (hblind : ∀ n, SphereBlind (Ball.linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (Ball.linkFunctor hM n))

include hμ hM in
/-- The Künneth theorem degree by degree, the union given up to equality. -/
theorem bijective_toModule_sideMul_of_eq {A B : SpaceLink} (h : IsSeparated A B)
    {U : Link (𝓡 3) R3 (A.1 + B.1)} (e : U = (A.join B h).2) (c : ℤ) {W : Type} [AddCommGroup W]
    [Module k W] (ι : W →ₗ[k] LinkKhR N k U) (hι : Function.Injective ι)
    (hιc : LinearMap.range ι = Ball.column U c)
    (g : ∀ a, ↥(Ball.column (N := N) (k := k) A.2 a) →ₗ[k]
      ↥(Ball.column (N := N) (k := k) B.2 (c - a)) →ₗ[k] W)
    (hg : ∀ a x y, ι (g a x y) = linkCast e.symm (sideMul hone hD h x.1 y.1)) :
    Function.Bijective (DirectSum.toModule k ℤ W fun a => TensorProduct.lift (g a)) := by
  subst e
  exact bijective_toModule_sideMul hone hD hμ hM h c ι hι hιc g hg

set_option maxHeartbeats 1000000 in
-- the columns of the mirrored theory unfold slowly
/-- **The Künneth clause of the product of the mirrored theory.** -/
theorem bijective_toModule_mirrorMul {L K : SpaceLink} (h : IsSeparated L K) (c : ℤ) :
    Function.Bijective
      (DirectSum.toModule k ℤ ((mirrorTheory hM hN hblind hturn).space (L.join K h) c) fun a =>
        TensorProduct.lift (mirrorMul hone hD hM hμ hN hblind hturn h (add_sub_cancel a c)) :
        (⨁ a : ℤ, (mirrorTheory hM hN hblind hturn).space L a ⊗[k]
            (mirrorTheory hM hN hblind hturn).space K (c - a)) →ₗ[k]
          (mirrorTheory hM hN hblind hturn).space (L.join K h) c) :=
  bijective_toModule_sideMul_of_eq (A := mirrorSpaceLink L) (B := mirrorSpaceLink K) hone hD hM hμ
    (isSeparated_mirror h) (mirror_join h) c (classMap hM hN hblind hturn (L.join K h) c)
    (classMap_injective hM hN hblind hturn _ _) (Submodule.range_subtype _)
    (fun a => mirrorMul hone hD hM hμ hN hblind hturn h (add_sub_cancel a c))
    fun a x y => classMap_mirrorMul hone hD hM hμ hN hblind hturn h (add_sub_cancel a c) x y

end KhovanovStudies.LasagnaKuenneth
