/-
The components on blocks of legs give the product of the anomaly with the series.
-/
import Canon.Lemmas.Jacobi.Invariance.DisconnectedLine
import Canon.Lemmas.Jacobi.Invariance.InsertBlock
import Mathlib.Data.Finset.Sigma

/-!
# Components on blocks of legs

A function of the diagrams with a component on a block of neighbouring legs which is the product
of the anomaly of the component with a function of the rest, whose sum over the gaps is a
constant times the configuration space integral, sums to the constant times the product of the
anomaly with the series of configuration space integrals.

## Main results

* `Jacobi.Invariance.sum_anomalous_blocks`.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.Invariance

open Diagram

variable {t s : ℕ}

/-- The part of the series with `t` trivalent vertices and `s` legs. -/
def knotPart (γ : ℝ → Convergence.Space) (t s : ℕ) : ClosedSpace ℝ :=
  (circleNamingCount t s : ℝ)⁻¹ •
    ∑ D ∈ loopFree t s, D.knotConfigurationIntegral γ • D.closedClass ℝ

theorem knotConfigurationTerm_eq_sum_knotPart (γ : ℝ → Convergence.Space) (n : ℕ) :
    knotConfigurationTerm ℝ γ n = ∑ s ∈ Finset.range (2 * n + 1), knotPart γ (2 * n - s) s := by
  simp only [knotConfigurationTerm, knotPart, Algebra.algebraMap_self, RingHom.id_apply,
    finsum_mem_isLoopFree]

/-- Only connected diagrams contribute to the anomaly. -/
theorem anomalyPart_eq_sum_connected (t m : ℕ) :
    anomalyPart ℝ t m = (lineNamingCount t : ℝ)⁻¹ •
      ∑ D ∈ connectedLoopFree t (m + 2), D.anomalyIntegral • D.closedClass ℝ := by
  classical
  simp only [anomalyPart, finsum_mem_isLoopFree, Algebra.algebraMap_self, RingHom.id_apply]
  refine congrArg _ (Finset.sum_subset (Finset.filter_subset _ _) fun D hD hD' => ?_).symm
  rw [anomalyIntegral_eq_zero_of_not_connected
    fun h => hD' (Finset.mem_filter.2 ⟨hD, h⟩), zero_smul]

theorem anomalyPart_eq_zero_of_not_even {t m : ℕ} (h : ¬Even (t + (m + 2))) :
    anomalyPart ℝ t m = 0 := by
  rw [anomalyPart_eq_sum_connected, Finset.sum_eq_zero fun D _ => absurd (even_card_vertices D) h,
    smul_zero]

/-- A sum over the gaps between the legs. -/
theorem sum_gaps (γ : ℝ → Convergence.Space) (w : ℝ) (J : Diagram (Fin t) (Fin s) → ℝ)
    (hJ : ∀ D, D.IsLoopFree → 0 < s →
      ∑ g : Fin s, J (rotateLegs g D) = w * D.knotConfigurationIntegral γ)
    (hJ₀ : ∀ D, D.IsLoopFree → s = 0 → J D = w * D.knotConfigurationIntegral γ) :
    (lineNamingCount t : ℝ)⁻¹ • ∑ D ∈ loopFree t s, J D • D.closedClass ℝ =
      w • knotPart γ t s := by
  rw [knotPart, circleNamingCount, ← lineNamingCount, smul_smul]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Finset.sum_congr rfl fun D hD => by rw [hJ₀ D (mem_loopFree.1 hD) rfl, mul_smul],
      ← Finset.smul_sum, smul_smul]
    congr 1
    simp [mul_comm]
  · have hsum := sum_rotateLegs J (fun D => w * D.knotConfigurationIntegral γ)
      fun D hD => hJ D hD hs
    simp only [mul_smul, ← Finset.smul_sum] at hsum
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hsum
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [← inv_smul_smul₀ hs' (∑ D ∈ loopFree t s, J D • D.closedClass ℝ), hsum, smul_smul,
      smul_smul, max_eq_right (show 1 ≤ s from hs)]
    congr 1
    push_cast
    rw [mul_inv]
    ring

variable (γ : ℝ → Convergence.Space) (w : ℝ)
  (F : ∀ {t s : ℕ}, Diagram (Fin t) (Fin s) → Finset (Fin t) → Fin s → ℕ → ℝ)
  (J : ∀ {t s : ℕ}, Diagram (Fin t) (Fin s) → ℝ)

open Classical in
/-- The components on blocks of `m + 2` legs, with `t₁` trivalent vertices. -/
theorem sum_blocks_eq_mul {t₁ m : ℕ} (ht : t₁ ≤ t) (hm : m + 2 ≤ s)
    (hF : ∀ (e : Fin t₁ ⊕ Fin (t - t₁) ≃ Fin t) (j : Fin s)
      (D₁ : Diagram (Fin t₁) (Fin (m + 2))) (D₂ : Diagram (Fin (t - t₁)) (Fin (s - (m + 2)))),
      D₁.Connected → D₁.IsLoopFree → D₂.IsLoopFree →
      F (insertBlock e (blockEquiv j (Nat.add_sub_of_le hm)) D₁ D₂)
        (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j m =
          D₁.anomalyIntegral * J D₂)
    (hJ : ∀ D : Diagram (Fin (t - t₁)) (Fin (s - (m + 2))), D.IsLoopFree → 0 < s - (m + 2) →
      ∑ g, J (rotateLegs g D) = w * D.knotConfigurationIntegral γ)
    (hJ₀ : ∀ D : Diagram (Fin (t - t₁)) (Fin (s - (m + 2))), D.IsLoopFree → s - (m + 2) = 0 →
      J D = w * D.knotConfigurationIntegral γ) :
    (circleNamingCount t s : ℝ)⁻¹ • (∑ D ∈ loopFree t s, ∑ A ∈ Finset.univ.powersetCard t₁,
      ∑ j : Fin s, if IsComponent D (blockSet A j (m + 2)) then F D A j m • D.closedClass ℝ
        else 0) =
      w • (anomalyPart ℝ t₁ m * knotPart γ (t - t₁) (s - (m + 2))) := by
  rw [sum_blocks (Nat.add_sub_of_le ht) (Nat.add_sub_of_le hm)
      (fun D A j => F D A j m • D.closedClass ℝ)
      (fun D₁ D₂ => (D₁.anomalyIntegral • D₁.closedClass ℝ) * (J D₂ • D₂.closedClass ℝ))
      fun e j D₁ D₂ h h₁ h₂ => by
        rw [hF e j D₁ D₂ h h₁ h₂, smul_mul_smul_comm,
          closedClass_insertBlock ℝ e _ (isRotated_blockEquiv j _)],
    ← Finset.sum_mul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← mul_smul_comm w,
    ← sum_gaps γ w (fun D => J D) hJ hJ₀, anomalyPart_eq_sum_connected, smul_mul_smul_comm]
  congr 1
  have hs : 1 ≤ s := by omega
  have hch : (t.choose t₁ * t₁.factorial * (t - t₁).factorial : ℝ) = t.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht
  rw [circleNamingCount, lineNamingCount, lineNamingCount, max_eq_right hs]
  push_cast
  rw [← hch, show (6 : ℝ) ^ t = 6 ^ t₁ * 6 ^ (t - t₁) by rw [← pow_add, Nat.add_sub_of_le ht]]
  have : (t₁.factorial : ℝ) ≠ 0 := by exact_mod_cast t₁.factorial_ne_zero
  have : ((t - t₁).factorial : ℝ) ≠ 0 := by exact_mod_cast (t - t₁).factorial_ne_zero
  have : (t.choose t₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
  have : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  field_simp

open Classical in
/-- The components on blocks of legs give the product of the anomaly with the series. -/
theorem sum_anomalous_blocks
    (hF : ∀ {t s t₁ t₂ m s₂ : ℕ} (hs : m + 2 + s₂ = s) (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (j : Fin s)
      (D₁ : Diagram (Fin t₁) (Fin (m + 2))) (D₂ : Diagram (Fin t₂) (Fin s₂)),
      D₁.Connected → D₁.IsLoopFree → D₂.IsLoopFree →
      F (insertBlock e (blockEquiv j hs) D₁ D₂)
        (Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)) j m =
          D₁.anomalyIntegral * J D₂)
    (hJ : ∀ {t s : ℕ} (D : Diagram (Fin t) (Fin s)), D.IsLoopFree → 0 < s →
      ∑ g, J (rotateLegs g D) = w * D.knotConfigurationIntegral γ)
    (hJ₀ : ∀ {t : ℕ} (D : Diagram (Fin t) (Fin 0)), D.IsLoopFree →
      J D = w * D.knotConfigurationIntegral γ)
    (n : ℕ) :
    (∑ s ∈ Finset.range (2 * n + 1), (circleNamingCount (2 * n - s) s : ℝ)⁻¹ •
      ∑ D ∈ loopFree (2 * n - s) s, ∑ m ∈ Finset.range (s - 1),
        ∑ A : Finset (Fin (2 * n - s)), ∑ j : Fin s,
          if IsComponent D (blockSet A j (m + 2)) then F D A j m • D.closedClass ℝ else 0) =
      w • ∑ i ∈ Finset.range (n + 1),
        bottTaubesAnomalyTerm ℝ i * knotConfigurationTerm ℝ γ (n - i) := by
  trans w • ∑ x ∈ (Finset.range (2 * n + 1)).sigma fun s =>
      Finset.range (s - 1) ×ˢ Finset.range (2 * n - s + 1),
    anomalyPart ℝ x.2.2 x.2.1 * knotPart γ (2 * n - x.1 - x.2.2) (x.1 - (x.2.1 + 2))
  · rw [Finset.smul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_product, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hsplit : ∀ D : Diagram (Fin (2 * n - s)) (Fin s),
        (∑ A : Finset (Fin (2 * n - s)), ∑ j : Fin s,
          if IsComponent D (blockSet A j (m + 2)) then F D A j m • D.closedClass ℝ else 0) =
        ∑ t₁ ∈ Finset.range (2 * n - s + 1), ∑ A ∈ Finset.univ.powersetCard t₁, ∑ j : Fin s,
          if IsComponent D (blockSet A j (m + 2)) then F D A j m • D.closedClass ℝ else 0 := by
      intro D
      rw [← Finset.powerset_univ, Finset.sum_powerset, Finset.card_fin]
    rw [Finset.sum_congr rfl fun D _ => hsplit D, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
    exact sum_blocks_eq_mul γ w F J (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₁))
      (show m + 2 ≤ s by omega)
      (fun e j D₁ D₂ => hF (Nat.add_sub_of_le (show m + 2 ≤ s by omega)) e j D₁ D₂)
      (fun D hD hpos => hJ D hD hpos) fun D hD hzero => by
        revert D
        rw [hzero]
        exact fun D hD => hJ₀ D hD
  · congr 1
    trans ∑ y ∈ (Finset.range (n + 1)).sigma fun i =>
        Finset.range (2 * i - 1) ×ˢ Finset.range (2 * (n - i) + 1),
      anomalyPart ℝ (2 * y.1 - (y.2.1 + 2)) y.2.1 * knotPart γ (2 * (n - y.1) - y.2.2) y.2.2
    · rw [← Finset.sum_filter_of_ne (p := fun x : Σ _ : ℕ, ℕ × ℕ => Even (x.2.2 + (x.2.1 + 2)))
        fun x _ hx => by
          by_contra h
          exact hx (by rw [anomalyPart_eq_zero_of_not_even h, zero_mul])]
      refine Finset.sum_nbij' (fun x => ⟨(x.2.2 + (x.2.1 + 2)) / 2, x.2.1, x.1 - (x.2.1 + 2)⟩)
        (fun y => ⟨y.2.1 + 2 + y.2.2, y.2.1, 2 * y.1 - (y.2.1 + 2)⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
          Finset.mem_range, Nat.even_iff] at hx ⊢
        omega
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
          Finset.mem_range, Nat.even_iff] at hy ⊢
        omega
      · rintro ⟨s, m, t₁⟩ hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
          Finset.mem_range, Nat.even_iff] at hx
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
        omega
      · rintro ⟨i, m, s₂⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hy
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
        omega
      · rintro ⟨s, m, t₁⟩ hx
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, Finset.mem_range,
          Nat.even_iff] at hx
        dsimp only
        congr 2 <;> omega
    · rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bottTaubesAnomalyTerm, knotConfigurationTerm_eq_sum_knotPart, Finset.sum_mul_sum,
        Finset.sum_product]

end Jacobi.Invariance
