/-
Infinitesimal deformations of a group of matrices that keep all traces.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Killing
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Infinitesimal deformations that keep the traces

An infinitesimal deformation of a group `Γ` of real unimodular `2 × 2` matrices is given by a map
`x` with `x (γ δ) = γ x(δ) + x(γ) δ`, the derivative of `γ` along the deformation.  If the traces of
the hyperbolic elements of `Γ` stay constant and `Γ` spans all matrices, then the deformation is a
conjugation: `x γ = K γ - γ K` for one matrix `K`.

## Main statements

* `FurtherNotions.WeilPetersson.exists_eq_commutator_of_derivation`: derivations of matrices are inner.
* `FurtherNotions.WeilPetersson.exists_eq_commutator`: deformations that keep all traces.
* `FurtherNotions.WeilPetersson.trace_eq_zero`: it is enough that the hyperbolic traces are kept.
-/

open Matrix
open scoped MatrixGroups

namespace FurtherNotions.WeilPetersson

/-- A derivation of the algebra of matrices is inner. -/
theorem exists_eq_commutator_of_derivation
    (φ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ a b, φ (a * b) = φ a * b + a * φ b) :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ, ∀ a, φ a = K * a - a * K := by
  refine ⟨∑ i, φ (single i 0 1) * single 0 i 1, fun a => ?_⟩
  have h1 : ∀ i, a * φ (single i 0 1) = φ (a * single i 0 1) - φ a * single i 0 1 := fun i => by
    rw [h, add_sub_cancel_left]
  have h2 : ∑ i : Fin 2, single i (0 : Fin 2) (1 : ℝ) * single 0 i 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply]
  have h3 : ∀ i, a * single i (0 : Fin 2) (1 : ℝ) = ∑ k, a k i • single k 0 1 := fun i => by
    ext k j
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply]
  have h4 : ∀ i, single (0 : Fin 2) i (1 : ℝ) * a = ∑ k, a i k • single 0 k 1 := fun i => by
    ext k j
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply]
  have h5 : ∑ i, φ (a * single i 0 1) * single 0 i 1 =
      (∑ i, φ (single i 0 1) * single 0 i 1) * a := by
    simp only [h3, Finset.sum_mul, Matrix.mul_assoc, h4, map_sum, map_smul, Matrix.mul_sum,
      Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_comm
  rw [← h5, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, h1, Matrix.sub_mul, Finset.sum_sub_distrib]
  rw [sub_sub_cancel]
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum, h2, Matrix.mul_one]

/-- The trace form is not degenerate. -/
theorem eq_zero_of_forall_trace_mul {Γ : Set (Matrix (Fin 2) (Fin 2) ℝ)}
    (hΓ : Submodule.span ℝ Γ = ⊤) {w : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ γ ∈ Γ, Matrix.trace (w * γ) = 0) : w = 0 := by
  have hall : ∀ a, Matrix.trace (w * a) = 0 := fun a => by
    have ha : a ∈ Submodule.span ℝ Γ := hΓ ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha => exact h a ha
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mul_add, Matrix.trace_add, ha, hb, add_zero]
    | smul t a _ ha => rw [Matrix.mul_smul, Matrix.trace_smul, ha, smul_zero]
  ext i j
  simpa [Matrix.trace_mul_single] using hall (single j i 1)

/-- **Deformations that keep all traces are conjugations.** -/
theorem exists_eq_commutator {Γ : Subgroup SL(2, ℝ)}
    (hΓ : Submodule.span ℝ ((fun γ : SL(2, ℝ) => (γ : Matrix (Fin 2) (Fin 2) ℝ)) '' Γ) = ⊤)
    {x : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hx : ∀ γ ∈ Γ, ∀ δ ∈ Γ, x (γ * δ) = x γ * δ + γ * x δ)
    (h0 : ∀ γ ∈ Γ, Matrix.trace (x γ) = 0) :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ, ∀ γ ∈ Γ, x γ = K * γ - γ * K := by
  let L : (Γ →₀ ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    Finsupp.linearCombination ℝ fun γ : Γ => ((γ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  let X : (Γ →₀ ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    Finsupp.linearCombination ℝ fun γ : Γ => x γ
  have hL : LinearMap.range L = ⊤ := by
    rw [Finsupp.range_linearCombination, ← hΓ]
    congr 1
    ext m
    simp
  have hker : ∀ f, L f = 0 → X f = 0 := fun f hf => by
    refine eq_zero_of_forall_trace_mul hΓ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    have key : ∀ f : Γ →₀ ℝ, Matrix.trace (X f * (δ : Matrix (Fin 2) (Fin 2) ℝ)) +
        Matrix.trace (L f * x δ) = 0 := fun f => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        rw [map_add, map_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
        linarith
      | single γ t =>
        have h := h0 _ (Γ.mul_mem γ.2 hδ)
        rw [hx _ γ.2 _ hδ, Matrix.trace_add] at h
        simp only [X, L, Finsupp.linearCombination_single, Matrix.smul_mul, Matrix.trace_smul,
          ← smul_add, h, smul_zero]
    simpa [hf] using key f
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective hL
  have hφ : ∀ γ ∈ Γ, (X ∘ₗ s) γ = x γ := fun γ hγ => by
    have h1 : L (s γ - Finsupp.single ⟨γ, hγ⟩ 1) = 0 := by
      rw [map_sub, show L (s γ) = γ from LinearMap.congr_fun hs _]
      simp [L]
    have h2 := hker _ h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.trans (by simp [X])
  have hspan : ∀ a : Matrix (Fin 2) (Fin 2) ℝ, a ∈ Submodule.span ℝ
      ((fun γ : SL(2, ℝ) => (γ : Matrix (Fin 2) (Fin 2) ℝ)) '' Γ) := fun a => hΓ ▸ Submodule.mem_top
  obtain ⟨K, hK⟩ := exists_eq_commutator_of_derivation (X ∘ₗ s) fun a b => by
    induction hspan a using Submodule.span_induction with
    | zero => simp
    | add a a' _ _ ha ha' => simp only [Matrix.add_mul, map_add, ha, ha']; abel
    | smul t a _ ha => simp only [Matrix.smul_mul, map_smul, ha, smul_add]
    | mem a ha =>
      obtain ⟨γ, hγ, rfl⟩ := ha
      induction hspan b using Submodule.span_induction with
      | zero => simp
      | add b b' _ _ hb hb' => simp only [Matrix.mul_add, map_add, hb, hb']; abel
      | smul t b _ hb => simp only [Matrix.mul_smul, map_smul, hb, smul_add]
      | mem b hb =>
        obtain ⟨δ, hδ, rfl⟩ := hb
        have := hφ _ (Γ.mul_mem hγ hδ)
        rw [SpecialLinearGroup.coe_mul] at this
        rw [this, hφ γ hγ, hφ δ hδ, hx γ hγ δ hδ]
  exact ⟨K, fun γ hγ => by rw [← hφ γ hγ, hK]⟩

/-- A sequence with `t (n + 2) = τ t (n + 1) - t n` grows without bound. -/
theorem exists_two_lt_abs {τ : ℝ} (hτ : 2 < |τ|) {t : ℕ → ℝ}
    (h : ∀ n, t (n + 2) + t n = τ * t (n + 1)) (h0 : t 0 ≠ 0) (h1 : |t 0| ≤ |t 1|) :
    ∃ n, 2 < |t n| ∧ 2 < |t (n + 1)| := by
  have hstep : ∀ n, |t n| ≤ |t (n + 1)| ∧ (|τ| - 1) ^ n * |t 0| ≤ |t (n + 1)| := fun n => by
    induction n with
    | zero => exact ⟨h1, by simpa using h1⟩
    | succ n ih =>
      have e : |τ| * |t (n + 1)| ≤ |t (n + 2)| + |t n| := by
        rw [← abs_mul, ← h]
        exact abs_add_le _ _
      have e2 : (|τ| - 1) * |t (n + 1)| ≤ |t (n + 2)| := by linarith [ih.1]
      refine ⟨le_trans ?_ e2, le_trans ?_ e2⟩
      · nlinarith [abs_nonneg (t (n + 1))]
      · rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.2 (by linarith)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / |t 0|) (show 1 < |τ| - 1 by linarith)
  rw [div_lt_iff₀ (abs_pos.2 h0)] at hn
  exact ⟨n + 1, hn.trans_le (hstep n).2, (hn.trans_le (hstep n).2).trans_le (hstep (n + 1)).1⟩

/-- The square of a unimodular matrix. -/
theorem mul_self_eq (δ : SL(2, ℝ)) : (δ : Matrix (Fin 2) (Fin 2) ℝ) * δ =
    Matrix.trace (δ : Matrix (Fin 2) (Fin 2) ℝ) • (δ : Matrix (Fin 2) (Fin 2) ℝ) - 1 := by
  have h := δ.det_coe
  rw [det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.trace_fin_two] <;>
    first
      | ring1
      | linear_combination -h

/-- **It is enough that the hyperbolic traces are kept.** -/
theorem trace_eq_zero {Γ : Subgroup SL(2, ℝ)} {x : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hx : ∀ γ ∈ Γ, ∀ δ ∈ Γ, x (γ * δ) = x γ * δ + γ * x δ)
    (hdet : ∀ γ ∈ Γ, Matrix.trace (((γ⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * x γ) = 0)
    (h0 : ∀ γ ∈ Γ, 2 < |Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℝ)| → Matrix.trace (x γ) = 0)
    {δ : SL(2, ℝ)} (hδ : δ ∈ Γ) (hδ2 : 2 < |Matrix.trace (δ : Matrix (Fin 2) (Fin 2) ℝ)|)
    {γ : SL(2, ℝ)} (hγ : γ ∈ Γ) (hγ0 : Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0) :
    Matrix.trace (x γ) = 0 := by
  -- the derivative of the trace along a hyperbolic element satisfies the same recurrence
  have hrec : ∀ δ ∈ Γ, 2 < |Matrix.trace (δ : Matrix (Fin 2) (Fin 2) ℝ)| → ∀ m ∈ Γ,
      Matrix.trace (x (m * δ * δ)) + Matrix.trace (x m) =
        Matrix.trace (δ : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.trace (x (m * δ)) := by
    intro δ hδ hδ2 m hm
    have e1 := h0 δ hδ hδ2
    have e2 := hdet δ hδ
    rw [hx _ (Γ.mul_mem hm hδ) _ hδ, hx m hm δ hδ, SpecialLinearGroup.coe_mul]
    have hδd := δ.det_coe
    simp only [SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, det_fin_two] at *
    generalize x δ = X at *
    generalize x m = Y at *
    have h11 : X 1 1 = -X 0 0 := by linear_combination e1
    rw [h11] at e2 ⊢
    linear_combination -(Y 0 0 + Y 1 1) * hδd - (m 0 0 + m 1 1) * e2
  have key : ∀ δ ∈ Γ, 2 < |Matrix.trace (δ : Matrix (Fin 2) (Fin 2) ℝ)| →
      |Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℝ)| ≤
        |Matrix.trace ((γ * δ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)| →
      Matrix.trace (x γ) = 0 := by
    intro δ hδ hδ2 hle
    have hmem : ∀ n : ℕ, γ * δ ^ n ∈ Γ := fun n => Γ.mul_mem hγ (Γ.pow_mem hδ n)
    obtain ⟨n, hn, hn'⟩ := exists_two_lt_abs hδ2
      (t := fun n => Matrix.trace ((γ * δ ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
      (fun n => by
        have e : γ * δ ^ (n + 2) = γ * δ ^ n * δ * δ := by group
        have e' : γ * δ ^ (n + 1) = γ * δ ^ n * δ := by group
        simp only [e, e', SpecialLinearGroup.coe_mul _ δ]
        rw [Matrix.mul_assoc, mul_self_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_add_cancel])
      (by simpa using hγ0) (by simpa using hle)
    have hzero : ∀ k ≤ n, Matrix.trace (x (γ * δ ^ (n - k))) = 0 ∧
        Matrix.trace (x (γ * δ ^ (n - k + 1))) = 0 := fun k => by
      induction k with
      | zero => exact fun _ => ⟨h0 _ (hmem _) hn, h0 _ (hmem _) hn'⟩
      | succ k ih =>
        intro hk
        obtain ⟨i1, i2⟩ := ih (by omega)
        have h := hrec δ hδ hδ2 _ (hmem (n - (k + 1)))
        have e : n - k = n - (k + 1) + 1 := by omega
        rw [e] at i1 i2
        rw [mul_assoc γ, ← pow_succ, mul_assoc γ, ← pow_succ, i1, i2, mul_zero, zero_add] at h
        exact ⟨h, i1⟩
    simpa using (hzero n le_rfl).1
  by_cases hle : |Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℝ)| ≤
      |Matrix.trace ((γ * δ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)|
  · exact key δ hδ hδ2 hle
  · have e : ((δ⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.trace (δ : Matrix (Fin 2) (Fin 2) ℝ) • 1 - (δ : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.trace_fin_two]
    refine key δ⁻¹ (Γ.inv_mem hδ) ?_ ?_
    · rw [e, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
      convert hδ2 using 2
      simp
      ring
    · rw [SpecialLinearGroup.coe_mul, e, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ← SpecialLinearGroup.coe_mul]
      have h1 := abs_sub_abs_le_abs_sub (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℝ))
        (Matrix.trace ((γ * δ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ))
      rw [abs_mul] at h1
      nlinarith [abs_nonneg (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℝ))]

end FurtherNotions.WeilPetersson
