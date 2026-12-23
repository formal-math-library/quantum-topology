/-
Functions of a connection and a point which are sums of transports.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Section

/-!
# Sums of transports as functions

A function of a connection and a point is called a transport function if it is a sum of transports
from a base point with smooth weights.  These functions form a module over the smooth functions.

## Main definitions

* `FurtherProofs.PropertyP.IsTransportFunction e q x₀ s`: the transport functions.
-/

open scoped ContDiff Quaternion Manifold
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] (e : ι → (x : M) → TangentSpace I x)
  {G : Type*} [Group G] [MulAction G M] (q : G → ℍ[ℝ]) (x₀ : M)

/-- The function `s` of a connection and a point is a sum of transports from `x₀` with smooth
weights. -/
def IsTransportFunction (s : (ι → M → ℍ[ℝ]) → M → ℍ[ℝ]) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (γ : κ → PathSystem e G x₀) (w : κ → M → ℝ),
    IsTransportWeight γ w ∧ ∀ A, IsConnection I q A → ∀ x, s A x = transportSum q γ w A x

namespace IsTransportFunction

variable {e q x₀} {s s' : (ι → M → ℍ[ℝ]) → M → ℍ[ℝ]}

theorem zero : IsTransportFunction e q x₀ fun _ _ => 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, ⟨fun k => k.elim, fun k => k.elim⟩,
    fun A _ x => by simp [transportSum]⟩

theorem add (hs : IsTransportFunction e q x₀ s) (hs' : IsTransportFunction e q x₀ s') :
    IsTransportFunction e q x₀ fun A x => s A x + s' A x := by
  obtain ⟨κ, _, γ, w, hw, h⟩ := hs
  obtain ⟨κ', _, γ', w', hw', h'⟩ := hs'
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim γ γ', Sum.elim w w', ⟨?_, ?_⟩, fun A hA x => ?_⟩
  · rintro (k | k)
    exacts [hw.contMDiff k, hw'.contMDiff k]
  · rintro (k | k)
    exacts [hw.tsupport_subset k, hw'.tsupport_subset k]
  · simp [h A hA, h' A hA, transportSum]

theorem sum {κ : Type*} {s : κ → (ι → M → ℍ[ℝ]) → M → ℍ[ℝ]} (t : Finset κ)
    (hs : ∀ k ∈ t, IsTransportFunction e q x₀ (s k)) :
    IsTransportFunction e q x₀ fun A x => ∑ k ∈ t, s k A x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert a t ha h =>
    simp only [Finset.sum_insert ha]
    exact (hs a (Finset.mem_insert_self a t)).add
      (h fun k hk => hs k (Finset.mem_insert_of_mem hk))

theorem smul (hs : IsTransportFunction e q x₀ s) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    IsTransportFunction e q x₀ fun A x => f x • s A x := by
  obtain ⟨κ, _, γ, w, hw, h⟩ := hs
  refine ⟨κ, inferInstance, γ, fun k x => f x * w k x, ⟨fun k => hf.mul (hw.contMDiff k),
    fun k => (tsupport_mul_subset_right).trans (hw.tsupport_subset k)⟩, fun A hA x => ?_⟩
  simp only [h A hA, transportSum, Finset.smul_sum, smul_smul]

end IsTransportFunction

end FurtherProofs.PropertyP
