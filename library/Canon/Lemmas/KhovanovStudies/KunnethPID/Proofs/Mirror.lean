/-
The Künneth clauses of the product of the mirrored theory over a principal ideal domain.
-/
import Canon.Lemmas.KhovanovStudies.KunnethPID.Proofs.Links
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Mirror.MirrorProduct

/-!
# The Künneth clauses of the mirrored product

Over a principal ideal domain the products of degrees `a` and `c - a` of the mirrored theory of
foam homology are injective into the homology of degree `c` of the union of two separated links,
and give all of it when the homology of one of the two links is flat.

## Main results

* `KhovanovStudies.KunnethPID.injective_toModule_mirrorMul`: **they are injective.**
* `KhovanovStudies.KunnethPID.surjective_toModule_mirrorMul`: **they are surjective under flatness.**
-/

open Knot FoamCat Lasagna Lasagna.GlTwo FloerLinks
open FurtherProofs.LasagnaAlgebra (IsMovieNatural diagramMul mirrorSpaceLink)
open KhovanovStudies.LasagnaAlgebra (isSeparated_mirror mirror_join)
open KhovanovStudies.RingMachine (column linkCast mirrorTheory classMap classMap_injective mirrorMul
  sideMul eval_sideMul sideMul_mem_column)
open scoped Manifold ContDiff DirectSum TensorProduct

noncomputable section

namespace KhovanovStudies.KunnethPID

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {k : Type} [CommRing k]

/-- Casting there and back is the identity. -/
theorem linkCast_linkCast {n : ℕ} {A B : Link (𝓡 3) R3 n} (e : A = B) (x : LinkKhR N k B) :
    linkCast e (linkCast e.symm x) = x := by
  subst e; rfl

/-- An embedding onto a column stays one after casting. -/
theorem injective_range_linkCast_comp {n : ℕ} {A B : Link (𝓡 3) R3 n} (e : A = B) {c : ℤ}
    {W : Type} [AddCommGroup W] [Module k W] {f : W →ₗ[k] LinkKhR N k A}
    (hf : Function.Injective f) (hr : LinearMap.range f = column A c) :
    Function.Injective ((linkCast e).comp f) ∧
      LinearMap.range ((linkCast e).comp f) = column B c := by
  subst e; exact ⟨hf, hr⟩

variable [IsDomain k] [IsPrincipalIdealRing k] (hone : Ball.HasOneMovieMap N k)
  (hD : Ball.HasMovieDegree N k) (hM : Ball.HasLinkMaps N k)
  (hμ : IsMovieNatural (diagramMul N k)) (hN : 2 ≤ N)
  (hblind : ∀ n, SphereBlind (Ball.linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (Ball.linkFunctor hM n))

set_option maxHeartbeats 1000000 in
-- the columns of the mirrored theory unfold slowly
/-- **The products of one total degree are injective.** -/
theorem injective_toModule_mirrorMul {L K : SpaceLink} (h : IsSeparated L K) (c : ℤ) :
    Function.Injective
      (DirectSum.toModule k ℤ ((mirrorTheory hM hN hblind hturn).space (L.join K h) c) fun a =>
        TensorProduct.lift (mirrorMul hone hD hM hμ hN hblind hturn h (add_sub_cancel a c)) :
        (⨁ a : ℤ, (mirrorTheory hM hN hblind hturn).space L a ⊗[k]
            (mirrorTheory hM hN hblind hturn).space K (c - a)) →ₗ[k]
          (mirrorTheory hM hN hblind hturn).space (L.join K h) c) :=
  injective_toModule_linkProduct (L := mirrorSpaceLink L) (K := mirrorSpaceLink K) hone hD
    (isSeparated_mirror h) (sideMul hone hD (isSeparated_mirror h))
    (fun hab σ x y => eval_sideMul hone hD hμ hM (isSeparated_mirror h) hab σ x y) c
    ((linkCast (mirror_join h)).comp (classMap hM hN hblind hturn (L.join K h) c))
    (fun a => mirrorMul hone hD hM hμ hN hblind hturn h (add_sub_cancel a c))
    fun _ _ _ => linkCast_linkCast (mirror_join h) _

set_option maxHeartbeats 1000000 in
-- the columns of the mirrored theory unfold slowly
/-- **They give all of their degree when the homology of one of the two links is flat.** -/
theorem surjective_toModule_mirrorMul {L K : SpaceLink} (h : IsSeparated L K) (c : ℤ)
    (hflat : (∀ a, Module.Flat k ((mirrorTheory hM hN hblind hturn).space L a)) ∨
      ∀ a, Module.Flat k ((mirrorTheory hM hN hblind hturn).space K a)) :
    Function.Surjective
      (DirectSum.toModule k ℤ ((mirrorTheory hM hN hblind hturn).space (L.join K h) c) fun a =>
        TensorProduct.lift (mirrorMul hone hD hM hμ hN hblind hturn h (add_sub_cancel a c)) :
        (⨁ a : ℤ, (mirrorTheory hM hN hblind hturn).space L a ⊗[k]
            (mirrorTheory hM hN hblind hturn).space K (c - a)) →ₗ[k]
          (mirrorTheory hM hN hblind hturn).space (L.join K h) c) :=
  have hι := injective_range_linkCast_comp (mirror_join h)
    (classMap_injective hM hN hblind hturn (L.join K h) c) (Submodule.range_subtype _)
  surjective_toModule_linkProduct (L := mirrorSpaceLink L) (K := mirrorSpaceLink K) hone hD
    (isSeparated_mirror h) (sideMul hone hD (isSeparated_mirror h))
    (fun hab σ x y => eval_sideMul hone hD hμ hM (isSeparated_mirror h) hab σ x y) c
    ((linkCast (mirror_join h)).comp (classMap hM hN hblind hturn (L.join K h) c))
    (fun a => mirrorMul hone hD hM hμ hN hblind hturn h (add_sub_cancel a c))
    (fun _ _ _ => linkCast_linkCast (mirror_join h) _) hι.1 hι.2
    (fun _ _ _ hx _ hy => sideMul_mem_column hone hD hM hμ _ hx hy) hflat

end KhovanovStudies.KunnethPID

end
