/-
Solutions in a slice tend to zero on ends which are invariant under translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Decay
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Inequality
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Solutions in a slice far out

Let the ends of a framed four-manifold be invariant under translations.  Let `A` be a connection
which is bounded on the ends, with its self-dual curvature, and let `A + w` be a solution of the
perturbed equation of anti-self-duality in the slice of `A`, where `w` lies in `L⁴`.  Then `w` tends
to zero at infinity.

## Main results

* `FurtherProofs.PropertyP.HasTranslations.tendsto_cocompact_of_sliceEquation`: the limit.
* `FurtherProofs.PropertyP.HasTranslations.exists_norm_le_of_sliceEquation`: the form is bounded.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion ZeroAtInfty
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q} {τ : M → ℝ}
  {A : Fin 4 → M → ℍ[ℝ]} {w : M → FormSpace} {K L R : ℝ}

/-- **Solutions in a slice tend to zero** on ends with translations. -/
theorem HasTranslations.tendsto_cocompact_of_sliceEquation (h : HasTranslations e τ)
    (hτ : Continuous τ) (hc : ∀ r, IsCompact {x | τ x ≤ r}) (hA : IsConnection I q A)
    (hK : ∀ x, R ≤ τ x → ‖deformationPotential he A x‖ ≤ K)
    (hL : ∀ x, R ≤ τ x → ‖selfDualForm (selfDualCurvature he A) x‖ ≤ L)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwA : IsConnection I q (components w))
    (hw4 : MemLp w 4 (frameVolume e)) (h0 : ∀ x, R ≤ τ x → sliceEquation he P A w x = 0) :
    Tendsto w (cocompact M) (𝓝 0) :=
  h.tendsto_cocompact_of_memLp he hτ hc isDiracSymbol_deformationSymbol hw hw4 fun x hx =>
    norm_sum_deformationSymbol_le hA hw hwA (h0 x hx) (hK x hx) (hL x hx)

/-- **Solutions in a slice are bounded** on manifolds whose ends have translations. -/
theorem HasTranslations.exists_norm_le_of_sliceEquation (h : HasTranslations e τ)
    (hτ : Continuous τ) (hc : ∀ r, IsCompact {x | τ x ≤ r}) (hA : IsConnection I q A)
    (hK : ∀ x, R ≤ τ x → ‖deformationPotential he A x‖ ≤ K)
    (hL : ∀ x, R ≤ τ x → ‖selfDualForm (selfDualCurvature he A) x‖ ≤ L)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwA : IsConnection I q (components w))
    (hw4 : MemLp w 4 (frameVolume e)) (h0 : ∀ x, R ≤ τ x → sliceEquation he P A w x = 0) :
    ∃ B, ∀ x, ‖w x‖ ≤ B := by
  let f : C₀(M, FormSpace) :=
    ⟨⟨w, hw.continuous⟩, h.tendsto_cocompact_of_sliceEquation hτ hc hA hK hL hw hwA hw4 h0⟩
  obtain ⟨B, hB⟩ := f.isBounded_range.exists_norm_le
  exact ⟨B, fun x => hB _ (mem_range_self x)⟩

end FurtherProofs.PropertyP
