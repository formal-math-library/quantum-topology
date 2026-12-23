/-
Vectors of a given weight in the modules `V_α` at the sixth root of unity.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SlTwo.Action

/-!
# Weight vectors of `V_α` at `r = 3`

The eigenvalues of `K` at the basis vectors of `V_c` are distinct. So an eigenvector for the
eigenvalue of `v₁` is a multiple of it
(`QuantumGroup.SemiRestricted.WeightRep.eq_smul_vec_one`), and a highest weight vector of the
weight of `v₂` is zero (`QuantumGroup.SemiRestricted.WeightRep.eq_zero_of_E`).
-/

open CGP

namespace QuantumGroup.SemiRestricted.WeightRep

variable {c : ℂ}

/-- Every vector of `V_c` is a sum of multiples of the basis vectors. -/
theorem eq_sum_vec (u : (typical 3 c).obj.V) :
    ∃ x y z : ℂ, u = x • vec c 0 + y • vec c 1 + z • vec c 2 := by
  refine ⟨(u : Fin 3 → ℂ) 0, (u : Fin 3 → ℂ) 1, (u : Fin 3 → ℂ) 2, ?_⟩
  change (u : Fin 3 → ℂ) = u 0 • (Pi.single 0 1 : Fin 3 → ℂ) + u 1 • (Pi.single 1 1 : Fin 3 → ℂ) +
    u 2 • (Pi.single 2 1 : Fin 3 → ℂ)
  funext j
  fin_cases j <;> simp

/-- The coefficients of the basis vectors are unique. -/
theorem vec_coord {x y z x' y' z' : ℂ}
    (h : x • vec c 0 + y • vec c 1 + z • vec c 2 = x' • vec c 0 + y' • vec c 1 + z' • vec c 2) :
    x = x' ∧ y = y' ∧ z = z' := by
  have h' : x • (Pi.single 0 1 : Fin 3 → ℂ) + y • (Pi.single 1 1 : Fin 3 → ℂ) +
    z • (Pi.single 2 1 : Fin 3 → ℂ) = x' • (Pi.single 0 1 : Fin 3 → ℂ) +
      y' • (Pi.single 1 1 : Fin 3 → ℂ) + z' • (Pi.single 2 1 : Fin 3 → ℂ) := h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  have h2 := congrFun h' 2
  simp at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- An eigenvector of `K` has a coefficient only where the eigenvalues agree. -/
theorem K_coord {μ x y z : ℂ}
    (hu : (typical 3 c).obj.ρ (QuantumSlTwo.K _) (x • vec c 0 + y • vec c 1 + z • vec c 2) =
      (qPow 3 c * μ) • (x • vec c 0 + y • vec c 1 + z • vec c 2)) :
    (qPow 3 1 - 1 = μ ∨ x = 0) ∧ (1 = μ ∨ y = 0) ∧ (-qPow 3 1 = μ ∨ z = 0) := by
  simp only [map_add, map_smul, K_vec, smul_add, smul_smul] at hu
  obtain ⟨h0, h1, h2⟩ := vec_coord hu
  have key : ∀ {s t : ℂ}, t * (qPow 3 c * s) = qPow 3 c * μ * t → s = μ ∨ t = 0 := fun {s t} h => by
    have : qPow 3 c * ((s - μ) * t) = 0 := by linear_combination h
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (QPow.ne_zero 3 c))).imp_left
      sub_eq_zero.1
  rw [qPow_weight_zero] at h0
  rw [qPow_weight_one, ← mul_one (qPow 3 c)] at h1
  rw [qPow_weight_two] at h2
  exact ⟨key h0, key (by simpa using h1), key h2⟩

/-- The number `q` is not a root of another equation. -/
theorem qPow_three_one_ne {x : ℂ} (hx : x ^ 2 - x + 1 ≠ 0) : qPow 3 1 ≠ x := fun h =>
  hx (by rw [← h, qPow_three_one_sq]; ring)

/-- An eigenvector of `K` for the eigenvalue of `v₁` is a multiple of it. -/
theorem eq_smul_vec_one {u : (typical 3 c).obj.V}
    (hu : (typical 3 c).obj.ρ (QuantumSlTwo.K _) u = qPow 3 c • u) : ∃ y : ℂ, u = y • vec c 1 := by
  obtain ⟨x, y, z, rfl⟩ := eq_sum_vec u
  obtain ⟨h0, -, h2⟩ := K_coord (μ := 1) (by rwa [mul_one])
  refine ⟨y, ?_⟩
  rw [h0.resolve_left fun h => qPow_three_one_ne (x := 2) (by norm_num) (by linear_combination h),
    h2.resolve_left fun h => qPow_three_one_ne (x := -1) (by norm_num) (by linear_combination -h)]
  simp

/-- A vector killed by `E` with the eigenvalue of `v₂` is zero. -/
theorem eq_zero_of_E (hc : qBrace 3 (c + 1) ≠ 0) {u : (typical 3 c).obj.V}
    (hE : (typical 3 c).obj.ρ (QuantumSlTwo.E _) u = 0)
    (hu : (typical 3 c).obj.ρ (QuantumSlTwo.K _) u = (qPow 3 c * -qPow 3 1) • u) : u = 0 := by
  obtain ⟨x, y, z, rfl⟩ := eq_sum_vec u
  obtain ⟨h0, h1, -⟩ := K_coord (μ := -qPow 3 1) hu
  have hx := h0.resolve_left fun h =>
    qPow_three_one_ne (x := 1 / 2) (by norm_num) (by linear_combination h / 2)
  have hy := h1.resolve_left fun h =>
    qPow_three_one_ne (x := -1) (by norm_num) (by linear_combination h)
  rw [hx, hy] at hE ⊢
  simp only [zero_smul, zero_add, map_smul, E_vec_two, smul_smul] at hE ⊢
  have h2 := (vec_coord (c := c) (x := 0) (y := z * (qBrace 3 (c + 1) / qBrace 3 1)) (z := 0)
    (x' := 0) (y' := 0) (z' := 0) (by simpa using hE)).2.1
  rw [(mul_eq_zero.1 h2).resolve_right (div_ne_zero hc qBrace_three_one_ne_zero), zero_smul]

/-- A multiple of `v₁` is read off after `E`. -/
theorem eq_of_E_smul_vec_one {x y : ℂ} (hc : qBrace 3 (c + 2) ≠ 0)
    (h : (typical 3 c).obj.ρ (QuantumSlTwo.E _) (y • vec c 1) =
      (x * (qBrace 3 (c + 2) / qBrace 3 1)) • vec c 0) : y = x := by
  rw [map_smul, E_vec_one, smul_smul] at h
  have h2 := (vec_coord (c := c) (x := y * (qBrace 3 (c + 2) / qBrace 3 1)) (y := 0) (z := 0)
    (x' := x * (qBrace 3 (c + 2) / qBrace 3 1)) (y' := 0) (z' := 0) (by simpa using h)).1
  exact mul_right_cancel₀ (div_ne_zero hc qBrace_three_one_ne_zero) h2

end QuantumGroup.SemiRestricted.WeightRep
