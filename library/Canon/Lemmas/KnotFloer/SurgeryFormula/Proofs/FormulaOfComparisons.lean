/-
The surgery formulas from the comparisons of the classes.
-/
import Canon.FloerAnalysis.ExtraBasepoints.Proofs
import Canon.FloerAnalysis.MinusComplex.Proofs
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.Geometry
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.KnotComplexInvariance

/-!
# The formulas from the comparisons of the classes

The invariance of the minus complex and the effect of extra basepoints give every knot one model
of its complex.  So the formulas for integral and rational surgeries follow from the comparisons
of the classes alone.

## Main results

* `KnotFloer.SurgeryFormula.exists_knotComplex_model`: the model of the complex of a knot.
* `KnotFloer.SurgeryFormula.integerSurgery_of_classComparisons`,
  `rationalSurgery_of_classComparisons`: the formulas.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set Function Manifold Manifold3 HeegaardFloer FloerAnalysis
open Metric (sphere)

noncomputable section

namespace KnotFloer.SurgeryFormula

variable (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **A model of the complex of a knot.** -/
theorem exists_knotComplex_model :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        0 < D.genus → IsSecondBasepoint K' D z →
        HoldsForKnotComplex K' D z fun C =>
          FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
              (maslovPiece C.maslov) (alexanderLevel id fun x _ => (C.alexander x : ℚ))
              C.differential (maslovPiece M₀) (alexanderLevel id A₀) δ₀ ∧
            GridConcordance.IsHatKnotComplex K' (knotColumn C) ∧ HasSphereColumn C ∧
              HasSphereRow C :=
  exists_knotComplex_invariant
    (fun K D z hK hD data D' hk' z' hK' hD' data' =>
      hatComplex_equivalent_tensor_vPower_proved K D z hK hD data D' hk' z' hK' hD' data')
    exists_minusComplex_invariant_proved K

variable {K} {T : Knot.Tube K} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The integer formula from the comparisons of the classes.** -/
theorem integerSurgery_of_classComparisons (hz : T.IsZeroFramed) {n : ℤ} (hn : n ≠ 0)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n) (fun _ => 1) o)
    (hlev : HasClassComparisons T 1 n (fun i k => (i : ℤ) + n * k) o) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : ZMod n.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → HoldsForKnotComplex K D₀ z₀ fun C =>
          ∃ hC : HasFlipEquivalence C,
            IsTotalPlusHomology o (coneHomology C hC id n) ∧
            ∀ i : ℤ, IsSpinPlusHomology o (t (i : ZMod n.natAbs))
              (coneHomologyDegree C hC (fun k => i + n * k) 1) :=
  integerSurgery_of_levels (exists_knotComplex_model K) hz hn hY hlev

/-- **The rational formula from the comparisons of the classes.** -/
theorem rationalSurgery_of_classComparisons (hz : T.IsZeroFramed) {p q : ℤ} (hp : p ≠ 0)
    (hq : 1 ≤ q) (hpq : Int.gcd p q = 1)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) o)
    (hlev : HasClassComparisons T q.toNat p (fun i k => ((i : ℤ) + p * k) / q) o) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → HoldsForKnotComplex K D₀ z₀ fun C =>
          ∃ hC : HasFlipEquivalence C,
            IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X]
              (⨁ i : Fin p.natAbs, coneHomology C hC (fun k => ((i : ℤ) + p * k) / q) 1)) ∧
            ∀ i : Fin p.natAbs, IsSpinPlusHomology o (t i)
              (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1) :=
  rationalSurgery_of_levels (exists_knotComplex_model K) hz hp hq hpq hY hlev

end KnotFloer.SurgeryFormula

end
