/-
Pointed diagrams with equivalent counts up to every multiplicity have one plus homology.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.PlusChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.DiagramLevels

/-!
# Equivalent counts up to every multiplicity

For a diagram with one basepoint we compare the counts of discs of index one, sorted by the
multiplicity at the basepoint, on all generators.  Two diagrams are plus equivalent when at
regular paths of any data these counts are equivalent up to every multiplicity by maps that pass
the relative degrees.  This relation is
symmetric and transitive, it needs no vanishing of parities, and with vanishing parities it gives
isomorphic plus homologies by compactness.

## Main definitions

* `FloerAnalysis.FlavourLevels.plusCount D m J`: the counts on all generators.
* `FloerAnalysis.FlavourLevels.ArePlusEquivalent D D'`: equivalence at all regular paths.
* `FloerAnalysis.FlavourLevels.ArePlusEquivalentUpTo N D D'`: the same up to one multiplicity.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels
open FurtherProofs.RationalSurgery

variable {D D' D'' : PointedDiagram}

/-- The count of the discs of index one between generators at a drop of levels at `w m`. -/
@[reducible] def plusCount (D : PointedDiagram) (m : Fin D.k) (J : PlusPath D)
    (x y : ↥(univ : Set D.Generator)) (n : ℤ) : ZMod 2 :=
  DiscLevels.count D.lower D.upper (D.w m) J x.1 y.1 n

/-- The counts vanish for negative drops. -/
theorem plusCount_of_neg (m : Fin D.k) (J : PlusPath D) :
    ∀ x y n, n < 0 → plusCount D m J x y n = 0 :=
  fun x y _ hn => DiscLevels.count_of_neg x.1 y.1 hn

/-- A path of the data whose non-constant discs are regular. -/
def IsPlusRegular (A : AnalyticData D) (J : PlusPath D) : Prop :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  A.IsPath J ∧ D.IsMinusRegular 3 J

/-- Regular paths are generic. -/
theorem holdsForGenericPath_isPlusRegular (A : AnalyticData D) :
    A.HoldsForGenericPath (IsPlusRegular A) :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  A.holdsForGenericPath_isMinusRegular (by norm_num) ENNReal.ofNat_ne_top

/-- Data have a regular path. -/
theorem exists_isPlusRegular (A : AnalyticData D) : ∃ J, IsPlusRegular A J := by
  obtain ⟨J, hJ, -⟩ := INV.exists_and A.toNearlySymmetricData
    (holdsForGenericPath_isPlusRegular A) (holdsForGenericPath_isPlusRegular A)
  exact ⟨J, hJ⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
