/-
Orientations of operators on weighted spaces over the cylinder on the 3-sphere contain framings.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.SobolevSections.Classes
import Canon.Lemmas.InstantonFloer.Framing

/-!
# Orientations contain framings

An orientation of an operator is the class of a framing.  If the operator carries zero to zero, the
framing is an element of its class.

## Main results

* `SingularInstanton.SobolevData.nonempty_of_mem_orientations`: orientations are not empty.
-/

open scoped Quaternion Topology
open Filter MeasureTheory

noncomputable section

namespace SingularInstanton

/-- The linearised operator of a path carries zero to zero. -/
theorem linearizedOperator_map_zero (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (A : ℝ → Form) :
    linearizedOperator V G f A 0 = 0 := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ V <;>
    simp [linearizedOperator, restrict, hx, timeDeriv, perturbedHessian, extendedHessian, covDiv,
      starOne, starTwo, covCurl, covDeriv, frameDeriv, Ring.lie_def]

/-- The linearised operator over a cobordism carries zero to zero. -/
theorem cobordismOperator_map_zero (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form)
    (A : PairPath) : cobordismOperator W G P A 0 = 0 := by
  have h (μ : Fin 4) : raise G 0 μ = 0 := by
    funext t x
    simp [raise]
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ W t <;>
    simp [cobordismOperator, restrict, hx, divergence, h, selfDualPart, starElectric, electric,
      covCurl, covDeriv, frameDeriv, Ring.lie_def]

namespace SobolevData

variable {S : SobolevData} {D : PairPath → PairPath}

/-- The zero section has no length. -/
theorem normSq_zero {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (hN : IsPointwiseNorm N) (ε : ℝ) :
    S.normSq N ε 0 = 0 := by
  obtain ⟨q, hq⟩ := hN
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p hp
  rw [hq, show ((ofClass 0 p.1).1 (toQuaternion p.2),
    fun a => (ofClass 0 p.1).2 a (toQuaternion p.2)) = 0 from (valueAt_ofClass 0 p).trans hp]
  simp

/-- The zero section is square integrable. -/
theorem zero_mem_squareIntegrable {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (hN : IsPointwiseNorm N) (ε : ℝ) :
    (0 : SectionClass) ∈ S.squareIntegrable N ε := by
  refine ⟨?_, by rw [normSq_zero hN]; exact ENNReal.zero_lt_top⟩
  filter_upwards [AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p hp
  rw [hp]
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The zero section is an image of itself. -/
theorem isImage_zero_zero (hD : D 0 = 0) (ε : ℝ) : S.IsImage D ε 0 0 := by
  have h0 : (0 : PairPath) ∈ S.testSections :=
    ⟨contDiffOn_const, fun _ => contDiffOn_const, fun _ _ => ⟨rfl, fun _ => rfl⟩, ∅,
      isCompact_empty, fun _ h => h.elim, fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
  refine ⟨zero_mem_squareIntegrable S.isPointwiseNorm_norm ε,
    zero_mem_squareIntegrable S.isPointwiseNorm_valueNorm ε, fun _ => 0, fun _ => h0, ?_, ?_⟩
  · simp [normSq_zero S.isPointwiseNorm_norm]
  · simp [hD, normSq_zero S.isPointwiseNorm_valueNorm]

/-- **Orientations contain framings.** -/
theorem nonempty_of_mem_orientations (hD : D 0 = 0) {o : Set (Border PairPath PairPath)}
    (ho : o ∈ S.orientations D) : o.Nonempty := by
  classical
  obtain ⟨b, hb, rfl⟩ := ho
  refine ⟨b, hb, ?_⟩
  filter_upwards [hb.2] with ε h
  have h0 := S.isImage_zero_zero hD ε
  refine relSign_self h ⟨0, h0⟩ h0.2.1 ?_
  rw [extend]
  split_ifs with h1
  exacts [h1.unique h1.choose_spec.1 h0, rfl]

end SobolevData

end SingularInstanton

end
