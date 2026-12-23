/-
Series of Jacobi diagrams attached to links that are given by the Kontsevich integral.
-/
import Canon.Kontsevich.FramedLink
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Published2.LinkInvariant
import Canon.RozanskyWitten.Proofs.RWKKT.Links.RingValue

/-!
# Series of links and the Kontsevich integral

The comparison of the configuration space integrals with the Kontsevich integral is about series `Z`
that give to every link in `ℝ³` a series of Jacobi diagrams on its components.  Such a series agrees
with the Kontsevich integral in the proofs when it has the value of every Morse link isotopic to the
given one.  This is the official Kontsevich integral of the link with all framings zero.  Some steps
only need that the series is a link invariant.

## Main results

* `Published2.Links.Kontsevich.agreesWithKontsevich_iff`: agreement with the Kontsevich integral.
* `Published2.Links.Kontsevich.isIsotopyInvariant_iff`: series that are link invariants.
-/

open ConjectureProofs.RWKKT
open scoped Manifold

namespace Published2.Links.Kontsevich

/-- **Agreement with the Kontsevich integral.**  A series of links agrees with the Kontsevich
integral in the proofs exactly when its value on every link is the official integral of this link
with all framings zero, read as a series of Jacobi diagrams. -/
theorem agreesWithKontsevich_iff (Z : LinkSeries) :
    AgreesWithKontsevich Z ↔ ∀ (k : ℕ) (C : _root_.Kontsevich.Link3 k),
      Z k C = circleSeries (_root_.Kontsevich.framedLinkIntegral ⟨C, 0⟩) := by
  refine ⟨fun h k C => h k C _ (_root_.Kontsevich.framedLinkIntegral.morsePosition ⟨C, 0⟩).2.1
    (_root_.Kontsevich.framedLinkIntegral.morsePosition ⟨C, 0⟩).2.2, fun h k C D hCD hD => ?_⟩
  rw [h, _root_.Kontsevich.framedLinkIntegral]
  exact congrArg circleSeries (_root_.Kontsevich.finalFramedIntegral_eq_of_isotopic_of_isMorse
    (_root_.Kontsevich.framedLinkIntegral.morsePosition ⟨C, 0⟩).2.2 hD
    ((_root_.Kontsevich.framedLinkIntegral.morsePosition ⟨C, 0⟩).2.1.symm.trans hCD) 0)

/-- **Invariance under isotopies.**  A series of links is an invariant in the proofs exactly when
for every number of components it is officially a link invariant. -/
theorem isIsotopyInvariant_iff (Z : LinkSeries) :
    IsIsotopyInvariant Z ↔ ∀ k : ℕ, IsLinkInvariant (Z k) :=
  Iff.rfl

end Published2.Links.Kontsevich
