/-
The product of separated links as a split product of the mirrored theory.
-/
import Canon.Lemmas.FloerLinks.Algebra.Degree
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.MirrorAssoc
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.MirrorUnit
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Proofs.Mirror

/-!
# The split product of the mirrored theory

The product of foam homology of separated links makes the mirrored theory a theory with a split
product, and this product adds both degrees.

* `KhovanovStudies.LasagnaAlgebra.mirrorSplitProduct`: **the split product.**
* `KhovanovStudies.LasagnaAlgebra.addsSplitDegrees_mirrorSplitProduct`: **degrees add.**
-/

open Knot FoamCat Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball
open FurtherProofs.LasagnaAlgebra
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [Field k] (hone : HasOneMovieMap N k) (hD : HasMovieDegree N k)
  (hM : HasLinkMaps N k) (hμ : IsMovieNatural (diagramMul N k)) (hN : 2 ≤ N)
  (hblind : ∀ n, SphereBlind (linkFunctor hM n)) (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

set_option maxHeartbeats 800000 in
-- the classes of the mirrored theory unfold slowly
/-- **The split product of the mirrored theory.** -/
def mirrorSplitProduct : LasagnaMachine.SplitProduct (mirrorTheory hM hN hblind hturn) where
  mul h _ _ _ e := mirrorMul hone hD hM hμ hN hblind hturn h e
  one := mirrorOne hone hD hM hN hblind hturn
  one_spans' := mirrorOne_spans hone hD hM hN hblind hturn
  mul_natural' h h' _ _ _ _ hS hS' hT _ _ _ hc x y :=
    map_mirrorMul hone hD hM hμ hN hblind hturn h h' hS hS' hT hc x y
  mul_bijective' h c :=
    LasagnaKuenneth.bijective_toModule_mirrorMul hone hD hM hμ hN hblind hturn h c
  one_mul' hL h _ hc C hC y := mirrorMul_one hone hD hM hμ hN hblind hturn hL h hc C hC y
  mul_assoc' hLK hKM h₁ h₂ _ hC _ _ _ _ _ _ hab hbc h₃ h₄ x y z :=
    map_mirrorMul_assoc hone hD hM hμ hN hblind hturn hLK hKM h₁ h₂ hC hab hbc h₃ h₄ x y z
  mul_comm' h h' _ _ _ _ hSL hSK hS _ _ _ hab hba x y :=
    map_mirrorMul_turn hone hD hM hμ hN hblind hturn h h' hSL hSK hS hab hba x y

include hμ in
/-- **The split product adds both degrees.** -/
theorem addsSplitDegrees_mirrorSplitProduct :
    (mirrorGrading hM hN hblind hturn).AddsSplitDegrees
      (mirrorSplitProduct hone hD hM hμ hN hblind hturn) :=
  ⟨fun L hL => mirrorOne_mem_exactPart hone hD hM hN hblind hturn L hL,
    fun hLK _ _ _ hc _ _ _ _ hx hy =>
      mirrorMul_mem_exactPart hone hD hM hμ hN hblind hturn hLK hc hx hy⟩

end KhovanovStudies.LasagnaAlgebra

end
