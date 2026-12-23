/-
The surgery formulas from the comparisons of the classes.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.ExtraBasepoints.Proofs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MinusComplex.Proofs
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.KnotComplexInvariance

/-!
# The formulas from the comparisons of the classes

The invariance of the minus complex and the effect of extra basepoints give every knot one model
of its complex.  So the formulas for integral and rational surgeries follow from the comparisons
of the classes alone.

## Main results

* `KnotFloer.SurgeryFormula.exists_knotComplex_model`: the model of the complex of a knot.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set Function Manifold Manifold3 HeegaardFloer FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis
open Metric (sphere)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

variable (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **A model of the complex of a knot.** -/
theorem exists_knotComplex_model :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
        0 < D.genus → IsSecondBasepoint K' D z →
        SurgeryFormula.HoldsForKnotComplex K' D z fun C =>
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

/-- **The rational formula from the comparisons of the classes.** -/
theorem rationalSurgery_of_classComparisons (hz : T.IsZeroFramed) {p q : ℤ} (hp : p ≠ 0)
    (hq : 1 ≤ q) (hpq : Int.gcd p q = 1)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) o)
    (hlev : HasClassComparisons T q.toNat p (fun i k => ((i : ℤ) + p * k) / q) o) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → SurgeryFormula.HoldsForKnotComplex K D₀ z₀ fun C =>
          ∃ hC : HasFlipEquivalence C,
            IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X]
              (⨁ i : Fin p.natAbs, coneHomology C hC (fun k => ((i : ℤ) + p * k) / q) 1)) ∧
            ∀ i : Fin p.natAbs, IsSpinPlusHomology o (t i)
              (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1) :=
  rationalSurgery_of_levels (exists_knotComplex_model K) hz hp hq hpq hY hlev

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
