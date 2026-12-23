/-
The kernel criterion for the classes of one diagram.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeDelta
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.DiagramTower
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.DeltaLevels

/-!
# A class of a diagram and the surgery cone

For a set of generators of a diagram whose relative grading has no indeterminacy and whose counts
square to zero, `HF⁺` has the relatively graded homology of a surgery cone as soon as, for
arbitrarily large `n`, the kernel of `U ^ n` has that of a window of the cone.

## Main results

* `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_homologyDegree_of_delta`: increasing labels.
* `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_homologyDegree_of_delta_neg`: decreasing ones.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.ConeTails
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower
open scoped Manifold ContDiff Polynomial

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} [Finite D.Generator]
  {J : D.StructurePath} {S : Set D.Generator}
  (M₁ : {M : D.Generator → ℤ // D.IsRelativeGrading S M})
  (h0 : D.gradingIndeterminacy S = 0)
  (hsq : ∀ v, levelDifferential (fun x y : S => levelCount SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
      (y.1 : D.SymProduct)) Flavour.plus.levels
    (levelDifferential (fun x y : S => levelCount SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
      (y.1 : D.SymProduct)) Flavour.plus.levels v) = 0)
  {G : Type} {C : KnotComplex G} (hC : HasFlipEquivalence C) {s : ℤ → ℤ}

omit [Finite D.Generator] in
include h0 in
/-- Without indeterminacy the pieces are those of the degree. -/
theorem homologyDegree_eq_homologyPiece (k : ℤ) :
    D.homologyDegree J .plus S M₁ k =
      homologyPiece (lowerLevel (ZMod 2) S Flavour.plus.levels)
        (levelDifferential (fun x y : S => levelCount SymmetricProductSpace.mk
          (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.plus.levels)
        (levelDegree fun x : S => M₁.1 x) k := by
  rw [AnalyticDiagram.homologyDegree, h0]
  exact homologyPiece_levelResidue_zero _ k

/-- **The criterion for a class of a diagram, increasing labels.** -/
theorem hasRelativelyGradedEquiv_homologyDegree_of_delta
    (h : ∀ N₁ : ℕ, ∃ n ≥ N₁, ∃ M N, IsWindow C s 1 M N ∧
      ∃ PW : IsPlusComplex (windowEnd (coneU C s) (window C s 1 M N))
        (windowEnd (coneDifferential C hC s 1) (window C s 1 M N))
        (fun x : window C s 1 M N => shiftGrading C s (coneShift s 1) x),
        HasRelativelyGradedEquiv (R := ZMod 2)
          (deltaPiece (isPlusComplex_levels (isGradedBy_levelCount J M₁.2 h0) hsq).commute
            (levelDegree fun x : S => M₁.1 x) n)
          (deltaPiece PW.commute
            (fun x : window C s 1 M N => shiftGrading C s (coneShift s 1) x) n)) :
    HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C hC s 1)
      (D.homologyDegree J .plus S M₁) := by
  rw [funext (homologyDegree_eq_homologyPiece M₁ h0)]
  exact hasRelativelyGradedEquiv_coneHomologyDegree_of_delta hC
    (isPlusComplex_levels (isGradedBy_levelCount J M₁.2 h0) hsq)
    (isPlusType_levels (isGradedBy_levelCount J M₁.2 h0) hsq) h

/-- **The criterion for a class of a diagram, decreasing labels.** -/
theorem hasRelativelyGradedEquiv_homologyDegree_of_delta_neg
    (h : ∀ N₁ : ℕ, ∃ n ≥ N₁, ∃ M N, IsWindow C (fun k => s (-k)) (-1) M N ∧
      ∃ PW : IsPlusComplex
        (windowEnd (coneU C fun k => s (-k)) (window C (fun k => s (-k)) (-1) M N))
        (windowEnd (coneDifferential C hC (fun k => s (-k)) (-1))
          (window C (fun k => s (-k)) (-1) M N))
        (fun x : window C (fun k => s (-k)) (-1) M N =>
          shiftGrading C (fun k => s (-k)) (reverseShift s) x),
        HasRelativelyGradedEquiv (R := ZMod 2)
          (deltaPiece (isPlusComplex_levels (isGradedBy_levelCount J M₁.2 h0) hsq).commute
            (levelDegree fun x : S => M₁.1 x) n)
          (deltaPiece PW.commute (fun x : window C (fun k => s (-k)) (-1) M N =>
            shiftGrading C (fun k => s (-k)) (reverseShift s) x) n)) :
    HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C hC s 1)
      (D.homologyDegree J .plus S M₁) := by
  rw [funext (homologyDegree_eq_homologyPiece M₁ h0)]
  exact hasRelativelyGradedEquiv_coneHomologyDegree_of_delta_neg hC
    (isPlusComplex_levels (isGradedBy_levelCount J M₁.2 h0) hsq)
    (isPlusType_levels (isGradedBy_levelCount J M₁.2 h0) hsq) h

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
