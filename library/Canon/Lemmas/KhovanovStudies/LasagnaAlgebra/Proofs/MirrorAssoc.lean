/-
Associativity of the product of the mirrored theory.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.LinkAssoc
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.MirrorProduct

/-!
# Associativity in the mirrored theory

The mirror of a product between the two groupings of three separated links is one between the two
groupings of their mirrors, so the product of the mirrored theory is associative.

* `KhovanovStudies.LasagnaAlgebra.map_mirrorMul_assoc`: **the product is associative.**
-/

open Knot FoamCat Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open FurtherProofs.LasagnaAlgebra
open scoped Manifold

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [Field k] (hone : HasOneMovieMap N k) (hD : HasMovieDegree N k)
  (hM : HasLinkMaps N k) (hμ : IsMovieNatural (diagramMul N k))

/-- A class cast along an equality of links is the class. -/
theorem linkCast_heq {n : ℕ} {A B : Link (𝓡 3) R3 n} (e : A = B) (x : LinkKhR N k A) :
    HEq (linkCast e x) x := by
  subst e; rfl

include hμ in
/-- Associativity, the unions and the classes given up to equality. -/
theorem linkMap_sideMul_assoc_of_eq {L K M U V S T : SpaceLink} {hLK : IsSeparated L K}
    {hKM : IsSeparated K M} (eU : U = L.join K hLK) (eV : V = K.join M hKM)
    {h₁ : IsSeparated U M} {h₂ : IsSeparated L V} (eS : S = U.join M h₁) (eT : T = L.join V h₂)
    {C : LinkCobordism S.2 T.2} (hC : IsProductOver C) {x : LinkKhR N k L.2}
    {y : LinkKhR N k K.2} {z : LinkKhR N k M.2} {u : LinkKhR N k U.2} {v : LinkKhR N k V.2}
    {s : LinkKhR N k S.2} {t : LinkKhR N k T.2} (hu : HEq u (sideMul hone hD hLK x y))
    (hv : HEq v (sideMul hone hD hKM y z)) (hs : HEq s (sideMul hone hD h₁ u z))
    (ht : HEq t (sideMul hone hD h₂ x v)) :
    linkMap hM C s = t := by
  subst eU eV eS eT
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq ht
  exact linkMap_sideMul_assoc hone hD hM hμ hLK hKM h₁ h₂ hC x y z

/-- The mirror of a product is a product. -/
theorem isProductOver_mirrorCobordism {L M : SpaceLink} {C : LinkCobordism L.2 M.2}
    (hC : IsProductOver C) :
    IsProductOver (L := mirrorSpaceLink L) (M := mirrorSpaceLink M) (mirrorCobordism C) :=
  fun t x => by rw [mem_mirrorCobordism, hC, mem_carrier_mirror]

variable (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

/-- **The product of the mirrored theory is associative.** -/
theorem map_mirrorMul_assoc {L K M : SpaceLink} (hLK : IsSeparated L K) (hKM : IsSeparated K M)
    (h₁ : IsSeparated (L.join K hLK) M) (h₂ : IsSeparated L (K.join M hKM))
    {C : LinkCobordism ((L.join K hLK).join M h₁).2 (L.join (K.join M hKM) h₂).2}
    (hC : IsProductOver C) {a b c ab bc d : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
    (h₃ : ab + c = d) (h₄ : a + bc = d) (x : (mirrorTheory hM hN hblind hturn).space L a)
    (y : (mirrorTheory hM hN hblind hturn).space K b)
    (z : (mirrorTheory hM hN hblind hturn).space M c) :
    (mirrorTheory hM hN hblind hturn).map C d (mirrorMul hone hD hM hμ hN hblind hturn h₁ h₃
        (mirrorMul hone hD hM hμ hN hblind hturn hLK hab x y) z) =
      mirrorMul hone hD hM hμ hN hblind hturn h₂ h₄ x
        (mirrorMul hone hD hM hμ hN hblind hturn hKM hbc y z) :=
  Subtype.ext (linkMap_sideMul_assoc_of_eq hone hD hM hμ
    (hLK := isSeparated_mirror hLK) (hKM := isSeparated_mirror hKM)
    (U := mirrorSpaceLink (L.join K hLK)) (V := mirrorSpaceLink (K.join M hKM))
    (h₁ := isSeparated_mirror h₁) (h₂ := isSeparated_mirror h₂)
    (S := mirrorSpaceLink ((L.join K hLK).join M h₁))
    (T := mirrorSpaceLink (L.join (K.join M hKM) h₂))
    (congrArg (Sigma.mk (L.1 + K.1)) (mirror_join hLK))
    (congrArg (Sigma.mk (K.1 + M.1)) (mirror_join hKM))
    (congrArg (Sigma.mk ((L.join K hLK).1 + M.1)) (mirror_join h₁))
    (congrArg (Sigma.mk (L.1 + (K.join M hKM).1)) (mirror_join h₂))
    (isProductOver_mirrorCobordism hC)
    (x := classMap hM hN hblind hturn L a x) (y := classMap hM hN hblind hturn K b y)
    (z := classMap hM hN hblind hturn M c z)
    (linkCast_heq (mirror_join hLK).symm _) (linkCast_heq (mirror_join hKM).symm _)
    (linkCast_heq (mirror_join h₁).symm _) (linkCast_heq (mirror_join h₂).symm _))

end KhovanovStudies.LasagnaAlgebra

end
