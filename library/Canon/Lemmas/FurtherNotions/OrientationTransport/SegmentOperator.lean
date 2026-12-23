/-
The path of operators of a configuration.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.SpectralFlow
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow
import Canon.Lemmas.SpectralFlow.StretchedFamily
import Canon.SeibergWitten.Linearization

/-!
# The path of operators of a configuration

On a closed three-manifold with a frame and for a smooth field without zeros the operators
`T_(tψ,A)`, `0 ≤ t ≤ 1`, of a configuration `(ψ, A)` are a continuous path of self-adjoint operators
from `L²_1` to `L²`.  The sign of the configuration, which is defined as `-1` to the power of the
spectral flow, is the orientation transport along this path, which is defined with the determinant
lines of the operators.

## Main results

* `FurtherNotions.tripleGerm_segmentOperator`: the operators of the path.
* `FurtherNotions.isOrientationTransport_segmentOperator_iff`: the sign is the orientation transport.
-/

open Set MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

open OrientationTransport SeibergWitten SpectralFlow

attribute [local instance] fact_one_le_four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- The operator `T_(tψ,A)` of the configuration `c = (ψ, A)` at the parameter `t`, from triples of
class `L²_1` to square integrable triples. -/
def segmentOperator (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) (t : ℝ) :
    ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) :=
  linearizationL hE he hu (t • spinorPart (frameVolume e) (configurationFour hE he c) +
    formPart (frameVolume e) (configurationFour hE he c))

/-- The point `(t ψ, A)` of the segment of the configuration `c = (ψ, A)`. -/
theorem coeFn_segment (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (c : Configuration he) (t : ℝ) :
    (t • spinorPart (frameVolume e) (configurationFour hE he c) +
      formPart (frameVolume e) (configurationFour hE he c) :
        Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 4 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => (t • (c.1 x).1.1, (c.1 x).1.2) := by
  filter_upwards [coeFn_smul_spinorPart_add_formPart (frameVolume e)
    (configurationFour hE he c) t, coeFn_jetValueFour hE he c] with x hx hc
  rw [hx, configurationFour, hc]

/-- The operators of the path are the linearisations of the configurations `(t ψ, A)`. -/
theorem tripleGerm_segmentOperator (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) (t : ℝ) (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    tripleGerm (frameVolume e) (segmentOperator hE he hu c t J) =
      linearization he u (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2) J :=
  tripleGerm_linearizationL hE he hu _ (coeFn_segment hE he c t) J

/-- The path of a reducible configuration is constant. -/
theorem segmentOperator_eq_of_reducible (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c : Configuration he} (hc : ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) (t : ℝ) :
    segmentOperator hE he hu c t = segmentOperator hE he hu c 0 := by
  refine congrArg (linearizationL hE he hu) (Lp.ext ?_)
  filter_upwards [hc, coeFn_segment hE he c t, coeFn_segment hE he c 0] with x hx h1 h2
  rw [h1, h2, hx, smul_zero, smul_zero]

/-- **The sign of a configuration is the orientation transport** along the path of the operators
`T_(tψ,A)`, `0 ≤ t ≤ 1`. -/
theorem isOrientationTransport_segmentOperator_iff (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) {ε : ℤ} :
    IsOrientationTransport (tripleIncl he) (segmentOperator hE he hu c) zero_le_one ε ↔
      ε = monopoleSign he u c := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  have hF : Continuous (segmentOperator hE he hu c) :=
    (continuous_linearizationL hE he hu).comp (by fun_prop)
  have hreg : ∀ t, CompactResolvent (tripleIncl he) (segmentOperator hE he hu c t) := fun t =>
    compactResolvent_linearizationL hE he hu _
  obtain ⟨m, hm⟩ := CompactResolvent.exists_isSpectralFlow zero_le_one hF.continuousOn
    (fun t _ => hreg t) LinearMap.id Function.injective_id fun _ _ μ => (Submodule.map_id _).symm
  have hm' : IsSpectralFlow (linearizationPath he u c) 0 1 m :=
    hm.map_of_eigenspace_eq (tripleGerm (frameVolume e)) (injective_tripleGerm _) fun t μ =>
      eigenspace_linearizationOperator_eq_map hE he hu _ (coeFn_segment hE he c t) μ
  rw [isOrientationTransport_iff zero_le_one hF.continuousOn (fun t _ => hreg t) hm]
  have hsign : monopoleSign he u c = m.negOnePow := by
    unfold monopoleSign
    split_ifs with h
    · obtain ⟨-, -, k, hk, hev⟩ := h
      rw [hm'.unique hk, Int.negOnePow_even _ hev]
      rfl
    · have hodd : Odd m := Int.not_even_iff_odd.1 fun hev => h ⟨‹_›, hu, m, hm', hev⟩
      rw [Int.negOnePow_odd _ hodd]
      rfl
  rw [hsign]

end FurtherNotions
