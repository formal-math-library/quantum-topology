/-
The spectral flow of a flat connection on Seifert blocks at one metric.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Value
import Canon.Lemmas.Gauge.TwistedSignature.FlowExistence
import Canon.Lemmas.Gauge.TwistedSignature.SectionRealisation
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Parameters
import Canon.Lemmas.Manifold3.SeifertBlocks.ContactForm

/-!
# The flow at one metric

The stretched metrics of the connection form, extended by that of the parameter `1` to the
parameter `0`, have realisations of their twisted operators on smooth sections. If the segments of
the chain cost what they should in the limit of the stretching, then for small parameters the class
of the spectral flow is congruent modulo four to the value of the class of the fibre data. The
operator of the connection itself is assumed to be
injective.

## Main definitions and results

* `Gauge.SeifertFlow.stretchMetric`, `Gauge.SeifertFlow.SectionsAt`: the metrics and the spaces.
* `Gauge.SeifertFlow.exists_metric_flow_modEq`: the flow at one metric.
-/

open MeasureTheory Filter Topology Gauge.SeifertLeadingTerm
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)

/-- The metric with the fibres stretched by `ε`, and by `1` for `ε = 0`. -/
def stretchMetric (ε : ℝ) :
    Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x) :=
  if hε : ε ≠ 0 then B.contactMetric (fun i => hβ i) hε
  else B.contactMetric (fun i => hβ i) one_ne_zero

/-- The smooth sections of pairs of forms for the stretched metrics. -/
abbrev SectionsAt (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (ε : ℝ) :=
  (pairCharts (stretchMetric B hβ ε) o W).SmoothSection

instance (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (ε : ℝ) : NormedAddCommGroup (SectionsAt B hβ W ε) :=
  (pairCharts (stretchMetric B hβ ε) o W).normedAddCommGroup volume

instance (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (ε : ℝ) : InnerProductSpace ℝ (SectionsAt B hβ W ε) :=
  (pairCharts (stretchMetric B hβ ε) o W).innerProductSpace volume

/-- **The flow at one metric.** -/
theorem exists_metric_flow_modEq {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {d : ℕ × (Fin 3 → ℕ)} (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    {u : Fin 3 → ℕ} (hu : ∀ i, d.2 i = 2 * u i + d.1)
    {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsPantsFrame α β a b (lineInt α fun i => ((u i : ℤ) + d.1, -(u i : ℤ))) G)
    (hD : IsFibreConstant α β (lineInt α fun i => ((u i : ℤ) + d.1, -(u i : ℤ)))
      (fun _ => (d.1 : ℝ) / 2) D)
    {f : skewHermitianForms (𝓡 3) M} (hA : HasReading B G D f.1) (hf : f = connectionMatrixForm A)
    (hker : ∀ g, SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A g o) {0} = 0)
    (hseg : SegmentFlows B (𝓝[>] (0 : ℝ))
      (fun ε => pairRealisation (stretchMetric B hβ ε) o MatrixValues) f u d.1) :
    ∃ (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x)) (i : ZMod 8), IsSpectralFlow g o A i ∧
      (i.val : ℤ) ≡ flowValue (fun i => (β i).toNat) (fun i => -α i) d [ZMOD 4] := by
  obtain ⟨hd1, hd2, -⟩ : d.1 ∈ Finset.range 2 ∧ (∀ i, 0 < d.2 i ∧ d.2 i < (β i).toNat) ∧ True := by
    simp only [classes, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_range] at hd
    exact ⟨Finset.mem_range.2 hd.1.1, fun i => ⟨(hd.2.1 i).1, hd.1.2 i⟩, trivial⟩
  have hv : ∀ i, ¬ β i ∣ (2 * u i + d.1 : ℤ) := fun i hdvd => by
    obtain ⟨h0, hlt⟩ := hd2 i
    rw [hu i] at h0 hlt
    have := Int.le_of_dvd (by omega) hdvd
    omega
  have h := SegmentFlows.modEq_four hseg hβ
    (fun ε => pairRealisation (stretchMetric B hβ ε) o ℍ[ℝ])
    (fun ε => pairRealisation (stretchMetric B hβ ε) o ℝ) hf
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd1)) hv hG hD hA
  obtain ⟨ε, hε⟩ := h.exists
  obtain ⟨i, hi⟩ := exists_isSpectralFlow
    (pairRealisation (stretchMetric B hβ ε) o ℍ[ℝ]) A
  obtain ⟨n, hn, rfl⟩ := hi
  refine ⟨stretchMetric B hβ ε, _, ⟨n, hn, rfl⟩, ?_⟩
  rw [hker, Nat.cast_zero, sub_zero]
  refine ((ZMod.val_intCast n (n := 8) ▸ Int.mod_modEq n 8).of_dvd (by norm_num)).trans
    ((hε n hn).trans (congrArg (· % 4) ?_))
  have hb : ∀ i, ((β i).toNat : ℤ) = β i := fun i => Int.toNat_of_nonneg (by linarith [hβ i])
  have hbq : ∀ i, (((β i).toNat : ℕ) : ℚ) = β i := fun i => by exact_mod_cast hb i
  simp only [flowValue, eulerSum, hbq, hb, hu, Int.cast_neg]
  push_cast
  rfl

end Gauge.SeifertFlow

end
