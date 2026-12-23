/-
The spectral flow of an isometry on the eigenspaces of involutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.Restriction

/-!
# Flows on the eigenspaces of involutions

An orthogonal involution `Θ` which commutes with an operator with compact resolvent reduces it to
its eigenspaces.  If an isometry anticommutes with `Θ`, it exchanges them, and the flow of another
isometry on each of them is one half.  On a direct sum of reducing subspaces the flows add.

## Main definitions

* `FurtherProofs.PropertyP.IsInvolution j T Θ`: the involution commutes with the operator.
* `FurtherProofs.PropertyP.signPart s Θ`: the projection onto the eigenspace of the sign `s`.

## Main results

* `FurtherProofs.PropertyP.IsInvolution.boundedFlow_eq_two_mul`: the flow on an eigenspace.
* `FurtherProofs.PropertyP.boundedFlow_sum`: the flow on a direct sum.
-/

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow SpectralFlow.CompactResolvent FarTopology.InstantonClosed

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The orthogonal involution `Θ` preserves the domain of `T` and commutes with `T`. -/
structure IsInvolution (j T : X →L[ℝ] 𝓗) (Θ : 𝓗 →L[ℝ] 𝓗) : Prop where
  apply_apply (v : 𝓗) : Θ (Θ v) = v
  symm : Θ ∈ symmOps 𝓗
  map (a : X) : ∃ b, j b = Θ (j a) ∧ T b = Θ (T a)

/-- The projection onto the eigenspace of an involution for the sign `s`. -/
def signPart (s : ℝ) (Θ : 𝓗 →L[ℝ] 𝓗) : 𝓗 →L[ℝ] 𝓗 :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ 𝓗 + s • Θ)

theorem signPart_apply (s : ℝ) (Θ : 𝓗 →L[ℝ] 𝓗) (v : 𝓗) :
    signPart s Θ v = (1 / 2 : ℝ) • (v + s • Θ v) := rfl

variable {j T : X →L[ℝ] 𝓗} {P K N Θ : 𝓗 →L[ℝ] 𝓗} {U V : 𝓗 ≃ₗᵢ[ℝ] 𝓗} {s : ℝ}

theorem IsInvolution.reduces (h : IsInvolution j T Θ) (hs : s * s = 1) :
    Reduces j T (signPart s Θ) where
  idem v := by
    have h1 : v + s • Θ v + s • (Θ v + s • v) = (2 : ℝ) • (v + s • Θ v) := by
      rw [smul_add s, smul_smul, hs]
      module
    simp only [signPart_apply, map_smul, map_add, h.apply_apply, smul_comm s, ← smul_add, h1]
    module
  symm v w := by
    simp only [signPart_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, h.symm v w]
  map a := by
    obtain ⟨b, h1, h2⟩ := h.map a
    exact ⟨(1 / 2 : ℝ) • (a + s • b), by simp [signPart_apply, h1], by simp [signPart_apply, h2]⟩

/-- The range of the projection is the eigenspace. -/
theorem IsInvolution.apply_signPart (h : IsInvolution j T Θ) (hs : s * s = 1) (v : 𝓗) :
    Θ (signPart s Θ v) = s • signPart s Θ v := by
  have h1 : s • (v + s • Θ v) = Θ v + s • v := by
    rw [smul_add, smul_smul, hs]
    module
  simp only [signPart_apply, map_smul, map_add, h.apply_apply, smul_comm s, h1]

/-- The projection commutes with the maps which commute with the involution. -/
theorem signPart_map {F : Type*} [FunLike F 𝓗 𝓗] [LinearMapClass F ℝ 𝓗 𝓗] (W : F)
    (h : ∀ v, Θ (W v) = W (Θ v)) (v : 𝓗) : signPart s Θ (W v) = W (signPart s Θ v) := by
  simp only [signPart_apply, map_smul, map_add, h]

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- **The flow on an eigenspace** is one half if an isometry exchanges the eigenspaces. -/
theorem IsInvolution.boundedFlow_eq_two_mul (hΘ : IsInvolution j T Θ) (hs : s * s = 1)
    (h : Reduces j T P) (hT : CompactResolvent j T) (hU : Intertwines j T j T U K)
    (hPU : ∀ v, P (U v) = U (P v)) (hΘU : ∀ v, Θ (U v) = U (Θ v))
    (hV : Intertwines j T j T V N) (hΘV : ∀ v, Θ (V v) = -V (Θ v)) (hUV : ∀ v, U (V v) = V (U v))
    (hPΘ : ∀ v, P (Θ v) = Θ (P v)) (hPV : ∀ v, P (V v) = V (P v)) :
    boundedFlow j T 0 (P ∘L K) = 2 * boundedFlow j T 0 (signPart s Θ ∘L P ∘L K) := by
  refine h.boundedFlow_comp_eq_two_mul (hΘ.reduces hs) hT hU hPU (signPart_map U hΘU) hV
    (fun v => ?_) hUV (fun v => (signPart_map P (fun v => (hPΘ v).symm) v).symm) hPV
  simp only [signPart_apply, hΘV, map_smul, map_add, map_sub]
  module

/-- **The flow on a direct sum of reducing subspaces.** -/
theorem boundedFlow_sum {ι : Type*} {Q : ι → 𝓗 →L[ℝ] 𝓗} (S : Finset ι)
    (hQ : ∀ i ∈ S, Reduces j T (Q i)) (horth : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ v, Q i (Q k v) = 0)
    (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗) (hQK : ∀ i ∈ S, ∀ v, Q i (K v) = K (Q i v)) :
    boundedFlow j T 0 (∑ i ∈ S, Q i ∘L K) = ∑ i ∈ S, boundedFlow j T 0 (Q i ∘L K) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using boundedFlow_self hT zero_mem_symmOps
  | insert i S hi ih =>
    have hS : ∀ k ∈ S, k ∈ insert i S := fun k hk => Finset.mem_insert_of_mem hk
    have h0 := Finset.mem_insert_self i S
    have h1 : Q i ∘L (∑ k ∈ insert i S, Q k ∘L K) = Q i ∘L K := ContinuousLinearMap.ext fun v => by
      rw [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
      exact (Finset.sum_eq_single_of_mem i h0 fun k hk hki => horth i h0 k hk hki.symm _).trans
        ((hQ i h0).idem _)
    have h2 : ∑ k ∈ insert i S, Q k ∘L K ∈ symmOps 𝓗 := fun v w => by
      simp only [FunLike.coe_sum, Finset.sum_apply, sum_inner, inner_sum]
      exact Finset.sum_congr rfl fun k hk => by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, (hQ k hk).symm, hK,
          hQK k hk]
    refine ((hQ i h0).boundedFlow_eq_add hT h2 fun v => ?_).trans ?_
    · refine (DFunLike.congr_fun h1 v).trans (Eq.symm ?_)
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine (Finset.sum_eq_single_of_mem i h0 fun k hk hki => ?_).trans ?_
      · rw [ContinuousLinearMap.comp_apply, ← hQK i h0, horth k hk i h0 hki]
      · rw [ContinuousLinearMap.comp_apply, ← hQK i h0, (hQ i h0).idem]
        rfl
    · rw [h1, Finset.sum_insert hi, Finset.sum_insert hi, add_sub_cancel_left, ih
        (fun k hk => hQ k (hS k hk)) (fun k hk l hl => horth k (hS k hk) l (hS l hl))
        fun k hk => hQK k (hS k hk)]

end FurtherProofs.PropertyP
