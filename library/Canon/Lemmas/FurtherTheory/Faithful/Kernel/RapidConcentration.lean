/-
Holomorphic sections that concentrate exponentially in the level.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Concentration

/-!
# Sections that concentrate exponentially

If a graded family of functions that is closed under products contains, in all large degrees,
functions that concentrate on a set as much as one likes, then powers of one of them concentrate
there exponentially in the degree.

## Main result

* `FurtherTheory.Faithful.exists_isConcentrated_exp`
-/

open Filter Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type*} {U V : Set T} {ε ε' : ℝ} {F G : T → ℂ}

/-- A product of concentrated functions is concentrated, and its bound is the product of theirs. -/
theorem IsConcentrated.mul (hF : IsConcentrated U V ε F) (hG : IsConcentrated U V ε' G) :
    IsConcentrated U V (ε * ε') (F * G) := by
  obtain ⟨c, hc, h1, h2⟩ := hF
  obtain ⟨c', hc', h1', h2'⟩ := hG
  refine ⟨c * c', mul_pos hc hc', fun y hy => ?_, fun y hy => ?_⟩
  · rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (h1 y hy) (h1' y hy) hc'.le (norm_nonneg _)
  · rw [Pi.mul_apply, norm_mul, mul_mul_mul_comm]
    exact mul_le_mul (h2 y hy) (h2' y hy) (norm_nonneg _) ((norm_nonneg _).trans (h2 y hy))

/-- The powers of a concentrated function are concentrated. -/
theorem IsConcentrated.pow_mul (hF : IsConcentrated U V ε F) (hG : IsConcentrated U V ε' G) :
    ∀ j : ℕ, IsConcentrated U V (ε ^ j * ε') (F ^ j * G)
  | 0 => by simpa using hG
  | j + 1 => by
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact hF.mul (hF.pow_mul hG j)

/-- **Exponential concentration**: if a graded family closed under products has, in all large
degrees, members that concentrate as much as one likes, then in all large degrees it has members
that concentrate exponentially. -/
theorem exists_isConcentrated_exp {𝒮 : ℕ+ → Set (T → ℂ)}
    (hmul : ∀ k l, ∀ F ∈ 𝒮 k, ∀ G ∈ 𝒮 l, F * G ∈ 𝒮 (k + l))
    (h : ∀ ε > 0, ∀ᶠ k in atTop, ∃ F ∈ 𝒮 k, IsConcentrated U V ε F) :
    ∃ η > 0, ∀ᶠ k : ℕ+ in atTop, ∃ F ∈ 𝒮 k, IsConcentrated U V (Real.exp (-(η * k))) F := by
  obtain ⟨l, F, hF, hFc⟩ := (h (Real.exp (-1)) (Real.exp_pos _)).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h 1 one_pos)
  refine ⟨1 / (2 * l), by positivity, eventually_atTop.2 ⟨2 * (N + l), fun k hk => ?_⟩⟩
  have hk' : 2 * ((N : ℕ) + l) ≤ k := hk
  have hr : 0 < (N : ℕ) + (k - N) % l := by positivity
  obtain ⟨G, hG, hGc⟩ := hN ⟨N + (k - N) % l, hr⟩ (PNat.coe_le_coe _ _ |>.1 (Nat.le_add_right _ _))
  set j := ((k : ℕ) - N) / l with hj
  have hkj : (k : ℕ) = j * l + (N + (k - N) % l) := by
    have h : j * l + ((k : ℕ) - N) % l = k - N := Nat.div_add_mod' _ _
    omega
  refine ⟨F ^ j * G, pow_mul_mem hmul hF hG j k hkj, ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := hFc.pow_mul hGc j
  refine ⟨c, hc, h1, fun y hy => (h2 y hy).trans (mul_le_mul_of_nonneg_right ?_ hc.le)⟩
  rw [mul_one, ← Real.exp_nat_mul, Real.exp_le_exp]
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 l.pos
  have h3 : (k : ℝ) ≤ 2 * (j * l) := by
    have h4 : ((k : ℕ) - N) % l < l := Nat.mod_lt _ l.pos
    have h5 : (k : ℕ) ≤ 2 * (j * l) := by omega
    exact_mod_cast h5
  have h6 : 1 / (2 * (l : ℝ)) * k ≤ j := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

end FurtherTheory.Faithful

end
