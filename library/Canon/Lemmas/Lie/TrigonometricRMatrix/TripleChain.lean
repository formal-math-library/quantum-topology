import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleSteps

/-!
# The chains of a triple on source roots

For a root of `Δ₁` with given coefficients the iterates of the additive extension of the triple
stay in `Δ₁` for `k` steps exactly when the moved coefficients stay supported on the first set of
labels.

## Main results

* `LieAlgebra.BelavinDrinfeld.mapsPow_labelSum`: an iterate through coefficients.
* `LieAlgebra.BelavinDrinfeld.forall_mapsPow_iff`: the equivalence.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {B : LinearMap.BilinForm ℂ g}
  {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)}

theorem maps_labelSum {c : Option b.support → ℤ} (hc : ∀ o ∉ T.source, c o = 0) :
    T.Maps (labelSum b θ c) (labelSum b θ (T.pushCoeff c)) :=
  ⟨fun γ ↦ c γ, T.sum_source hc _, labelSum_pushCoeff T c⟩

theorem mapsPow_labelSum {c : Option b.support → ℤ} {k : ℕ}
    (hc : ∀ i < k, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0) :
    T.MapsPow k (labelSum b θ c) (labelSum b θ (T.pushCoeff^[k] c)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine ⟨_, ih fun i hi ↦ hc i (hi.trans (Nat.lt_succ_self k)), ?_⟩
    rw [Function.iterate_succ_apply']
    exact maps_labelSum (hc k (Nat.lt_succ_self k))

variable (hθ)
include hθ

theorem eq_of_mapsPow {c : Option b.support → ℤ} {k : ℕ}
    (hc : ∀ i < k, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0) {y : Dual ℂ H}
    (hy : T.MapsPow k (labelSum b θ c) y) : y = labelSum b θ (T.pushCoeff^[k] c) := by
  induction k generalizing y with
  | zero => exact hy.symm
  | succ k ih =>
    obtain ⟨z, hz, d, hd, rfl⟩ := hy
    have hck := hc k (Nat.lt_succ_self k)
    rw [ih (fun i hi ↦ hc i (hi.trans (Nat.lt_succ_self k))) hz, labelSum_def (hθ := hθ),
        T.sum_source hck] at hd
    have hs := (linearIndependent_extendedSimpleRoot hθ
      T.exists_notMem_source).fintypeLinearCombination_injective
        (a₁ := fun γ ↦ ((T.pushCoeff^[k] c) γ : ℂ)) (a₂ := fun γ ↦ (d γ : ℂ)) (by
          simpa only [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul] using hd)
    rw [Function.iterate_succ_apply', labelSum_pushCoeff]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Int.cast_injective (congrFun hs γ)]

/-- The iterates stay in `Δ₁` exactly when the coefficients stay on the first set. -/
theorem forall_mapsPow_iff {E F : Option b.support → g}
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
    {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target}
    (hϑ : IsTripleIsomorphism T E F ϑ) {c : Option b.support → ℤ}
    (hc : ∀ o ∉ T.source, c o = 0) (hnn : ∀ o, 0 ≤ c o) {β : H.root}
    (hβ : labelSum b θ c = (rootSystem H).root β) (k : ℕ) :
    (∀ i < k, ∃ x, T.MapsPow i ((rootSystem H).root β) x ∧ IsSourceRoot hθ T.source x) ↔
      ∀ i < k, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0 := by
  classical
  have hnn' : ∀ i o, 0 ≤ (T.pushCoeff^[i] c) o := by
    intro i
    induction i with
    | zero => exact hnn
    | succ i ih =>
      intro o
      rw [Function.iterate_succ_apply']
      by_cases h : o ∈ T.target
      · simp [BelavinDrinfeldTriple.pushCoeff, h, ih]
      · rw [T.pushCoeff_of_notMem _ h]
  have hsum : ∀ i, (∀ j < i, ∀ o ∉ T.source, (T.pushCoeff^[j] c) o = 0) →
      ∑ o, (T.pushCoeff^[i] c) o = ∑ o, c o := by
    intro i
    induction i with
    | zero => exact fun _ ↦ rfl
    | succ i ih =>
      intro h
      rw [Function.iterate_succ_apply', T.sum_pushCoeff_eq (h i (Nat.lt_succ_self i)),
        ih fun j hj ↦ h j (hj.trans (Nat.lt_succ_self i))]
  -- roots along a chain that stays on the first set
  have hroot : ∀ i, (∀ j < i, ∀ o ∉ T.source, (T.pushCoeff^[j] c) o = 0) →
      ∃ δ : H.root, (rootSystem H).root δ = labelSum b θ (T.pushCoeff^[i] c) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ ⟨β, hβ.symm⟩
    | succ i ih =>
      intro h
      obtain ⟨δ, hδ⟩ := ih fun j hj ↦ h j (hj.trans (Nat.lt_succ_self i))
      have hci := h i (Nat.lt_succ_self i)
      obtain ⟨δ', hδ'⟩ := hϑ.exists_maps hEF (x := (rootSystem H).root δ)
        ⟨⟨δ, rfl⟩, fun γ ↦ ((T.pushCoeff^[i] c) γ).toNat, by
          rw [hδ, labelSum_def (hθ := hθ), T.sum_source hci]
          exact Finset.sum_congr rfl fun γ _ ↦ by
            rw [← natCast_zsmul, Int.toNat_of_nonneg (hnn' i γ)]⟩
      refine ⟨δ', ?_⟩
      obtain ⟨d, hd, hd'⟩ := hδ'
      rw [hd', Function.iterate_succ_apply', labelSum_pushCoeff]
      rw [hδ, labelSum_def (hθ := hθ), T.sum_source hci] at hd
      have hs := (linearIndependent_extendedSimpleRoot hθ
        T.exists_notMem_source).fintypeLinearCombination_injective
          (a₁ := fun γ ↦ ((T.pushCoeff^[i] c) γ : ℂ)) (a₂ := fun γ ↦ (d γ : ℂ)) (by
            simpa only [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul] using hd)
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [Int.cast_injective (congrFun hs γ)]
  constructor
  · intro h i hi
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have hprev : ∀ j < i, ∀ o ∉ T.source, (T.pushCoeff^[j] c) o = 0 := fun j hj ↦
        ih j hj (hj.trans hi)
      obtain ⟨x, hx, ⟨⟨δ, rfl⟩, d, hd⟩⟩ := h i hi
      rw [← hβ] at hx
      have hx' := eq_of_mapsPow hθ hprev hx
      obtain ⟨d', hd'⟩ : ∃ d' : Option b.support → ℤ, d' = fun o ↦
          if ho : o ∈ T.source then (d ⟨o, ho⟩ : ℤ) else 0 := ⟨_, rfl⟩
      have hd0 : ∀ o ∉ T.source, d' o = 0 := fun o ho ↦ by rw [hd']; exact dif_neg ho
      have hd1 : ∀ o, 0 ≤ d' o := fun o ↦ by rw [hd']; dsimp only; split <;> simp
      have hdls : labelSum b θ d' = (rootSystem H).root δ := by
        rw [hd, labelSum_def (hθ := hθ), T.sum_source hd0]
        exact Finset.sum_congr rfl fun γ _ ↦ by simp [hd']
      obtain ⟨w, hw, hw0⟩ := δ.1.exists_ne_zero
      have hwd : w ∈ rootSpace H (labelSum b θ d' : H → ℂ) := by rw [hdls]; exact hw
      have hdlt := sum_lt_period hθ T.exists_notMem_source hd0 hwd hw0
      obtain ⟨z, hz, hz0⟩ := β.1.exists_ne_zero
      have hclt := sum_lt_period hθ T.exists_notMem_source hc (c := c) (x := z)
        (by rw [hβ]; exact hz) hz0
      have h0 : labelSum b θ (T.pushCoeff^[i] c + -d') = 0 := by
        rw [labelSum_add, labelSum_neg, hdls, ← hx', add_neg_cancel]
      obtain ⟨a, -, ha, hca⟩ := exists_eq_mul_of_labelSum_eq_zero hθ h0
      set m := (T.pushCoeff^[i] c + -d') none
      have hm : ∑ o, c o - ∑ o, d' o = m * extendedPeriod b θ := by
        rw [extendedPeriod_cast hθ, ← ha, Finset.mul_sum, ← hsum i hprev,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun o _ ↦ (sub_eq_add_neg _ _).trans (hca o)
      have hm0 : m = 0 := by
        have h1 : 0 ≤ ∑ o, d' o := Finset.sum_nonneg fun o _ ↦ hd1 o
        have h2 : 0 ≤ ∑ o, c o := Finset.sum_nonneg fun o _ ↦ hnn o
        have h3 : m < 1 := by nlinarith
        have h4 : -1 < m := by nlinarith
        omega
      intro o ho
      have h5 := hca o
      rw [Pi.add_apply, Pi.neg_apply, hm0, zero_mul, hd0 o ho, neg_zero, add_zero] at h5
      exact h5
  · intro h i hi
    have hprev : ∀ j < i, ∀ o ∉ T.source, (T.pushCoeff^[j] c) o = 0 := fun j hj ↦
      h j (hj.trans hi)
    refine ⟨labelSum b θ (T.pushCoeff^[i] c), hβ ▸ mapsPow_labelSum hprev, ?_,
      fun γ ↦ ((T.pushCoeff^[i] c) γ).toNat, ?_⟩
    · obtain ⟨δ, hδ⟩ := hroot i hprev
      exact ⟨δ, hδ.symm⟩
    · rw [labelSum_def (hθ := hθ), T.sum_source (h i hi)]
      exact Finset.sum_congr rfl fun γ _ ↦ by
        rw [← natCast_zsmul, Int.toNat_of_nonneg (hnn' i γ)]

end LieAlgebra.BelavinDrinfeld

end
