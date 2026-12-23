/-
Bigraded homotopy equivalences as homotopy equivalences of chain complexes of modules.
-/
import Canon.Models.FurtherNotions.BigradedChainComplex

/-!
# Bigraded homotopy equivalences and chain complexes of modules

The elements of one Maslov grading in a bigraded complex over `F[v]` are a module over `F[v]`, and
these modules form a chain complex.  Bigraded homotopy equivalences are the homotopy equivalences of
Mathlib between these chain complexes that keep the Alexander grading.

## Main results

* `FurtherNotions.bigradedHomotopyEquivalent_iff_homotopyEquiv`: this theorem.
-/

open CategoryTheory BorderedKnot

namespace FurtherNotions

open BigradedChainComplex

/-- **Bigraded homotopy equivalences are homotopy equivalences of chain complexes.**  Two bigraded
complexes over `F[v]` are homotopy equivalent exactly when there is a homotopy equivalence, in the
sense of Mathlib, between their chain complexes of modules over `F[v]`, whose chain maps and
homotopies keep the Alexander grading. -/
theorem bigradedHomotopyEquivalent_iff_homotopyEquiv {w : ℚ} {C C' : BigradedVComplex w}
    (hC : C.IsComplex) (hC' : C'.IsComplex) :
    BigradedHomotopyEquivalent C C' ↔
      ∃ e : HomotopyEquiv (chainComplex C hC) (chainComplex C' hC'),
        (∀ i, KeepsAlexander (e.hom.f i)) ∧ (∀ i, KeepsAlexander (e.inv.f i)) ∧
        (∀ i j, KeepsAlexander (e.homotopyHomInvId.hom i j)) ∧
        ∀ i j, KeepsAlexander (e.homotopyInvHomId.hom i j) := by
  simpa only [and_assoc] using homotopyEquivalent_iff hC hC'

end FurtherNotions
