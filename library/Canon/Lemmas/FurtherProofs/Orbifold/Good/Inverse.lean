/-
The linearised equation with finitely many terms as parameters has a bounded right inverse.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Inverse
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Fredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Obstructions

/-!
# Right inverses of the linearised equation

Let an instanton be regular together with finitely many terms.  Then the linearised equation is onto
if multiples of these terms are added, with a bounded right inverse.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.exists_preimage`: the right inverse.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm.IsInstanton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N]
  [IsNearlyDouble I N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [SecondCountableTopology N] [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {B : ℝ × N → FormSpace}

/-- **The linearised equation is onto with finitely many parameters**, and has a bounded right
inverse. -/
theorem exists_preimage (hS : S.IsRegular) (hB : S.IsInstanton B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C) {𝓢 : Set (SliceTerm F)} [Fintype 𝓢]
    (hB𝓢 : S.IsRegularWith 𝓢 B) {q : 𝓢 → Lp (ImaginaryForm 4) 2 T.cylinder.volume}
    (hq : ∀ Q, ∀ᵐ x ∂T.cylinder.volume, toForm (q Q x) = Q.1.line.toFun B x) :
    ∃ K > 0, ∀ y, ∃ J, ∃ r : 𝓢 → ℝ,
      S.line.sliceDeriv hB.isConnection hb hC 0 J + ∑ Q, r Q • q Q = y ∧
        ‖J‖ ≤ K * ‖y‖ ∧ ∀ Q, |r Q| ≤ K * ‖y‖ := by
  refine (hB.isFredholm_sliceDeriv hS hb hC).exists_preimage fun p hp hpq => ?_
  obtain ⟨ψ, hψ, hpψ⟩ := exists_isObstruction hB.isConnection hb hC hp
  have hψ0 : ψ = 0 := hB𝓢 ψ hψ fun Q hQ => by
    rw [← hpq ⟨Q, hQ⟩, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hpψ, hq ⟨Q, hQ⟩] with x h2 h3
    rw [← h2, ← h3, toForm.inner_map_map]
  refine Lp.ext ?_
  filter_upwards [hpψ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h1 h2
  rw [h2]
  exact toForm.injective (by rw [h1, hψ0, Pi.zero_apply, Pi.zero_apply, map_zero])

end FurtherProofs.Orbifold.SliceTerm.IsInstanton
