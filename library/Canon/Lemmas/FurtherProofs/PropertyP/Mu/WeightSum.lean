/-
Combinations of the weights of transports.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Weights

/-!
# Combinations of weights

The weights of the transports along given paths form a vector space, and the weighted sum of the
transports is linear in them.

## Main results

* `FurtherProofs.PropertyP.IsTransportWeight.add_sum_smul`
* `FurtherProofs.PropertyP.transportSum_add_sum_smul`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ : M} {κ ν : Type*} [Fintype ν]
  {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ} {u : ν → κ → M → ℝ}

/-- Combinations of weights. -/
theorem IsTransportWeight.add_sum_smul (hw : IsTransportWeight γ w)
    (hu : ∀ k, IsTransportWeight γ (u k)) (c : ν → ℝ) :
    IsTransportWeight γ (w + ∑ k, c k • u k) := by
  have hadd : ∀ {w w' : κ → M → ℝ}, IsTransportWeight γ w → IsTransportWeight γ w' →
      IsTransportWeight γ (w + w') := fun hw hw' =>
    ⟨fun k => (hw.contMDiff k).add (hw'.contMDiff k), fun k =>
      (tsupport_add _ _).trans (union_subset (hw.tsupport_subset k) (hw'.tsupport_subset k))⟩
  exact hadd hw (Finset.sum_induction _ (IsTransportWeight γ) (fun _ _ => hadd)
    ⟨fun _ => contMDiff_const, fun k => by simp⟩ fun k _ => (hu k).smul fun _ => c k)

/-- The sum of transports with a combination of weights. -/
theorem transportSum_add_sum_smul [Fintype κ] {A : ι → M → ℍ[ℝ]} (c : ν → ℝ) (x : M) :
    transportSum q γ (w + ∑ k, c k • u k) A x =
      transportSum q γ w A x + ∑ k, c k • transportSum q γ (u k) A x := by
  simp only [transportSum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, add_smul,
    Finset.sum_add_distrib, smul_eq_mul, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

end FurtherProofs.PropertyP
