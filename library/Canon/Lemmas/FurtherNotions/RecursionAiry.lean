/-
The next invariants of the Airy curve.
-/
import Canon.Lemmas.TopologicalRecursion.Residue

/-!
# The Airy curve beyond the first stable level

The bracket of the recursion in genus one with two points and in genus two with one point, and the
residues at `0` that they give on the curve `x = s²`, `y = s`.
-/

noncomputable section

namespace FurtherNotions.Recursion

open Filter TopologicalRecursion
open scoped Topology

/-- The bracket in genus one with two points. -/
theorem bracket_one_two (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) (p : Fin 1 → ℂ) (z w : ℂ) :
    bracket ω 1 p z w = ω 0 3 ![z, w, p 0] + (ω 0 2 ![z, p 0] * ω 1 1 ![w] +
      ω 1 1 ![z] * ω 0 2 ![w, p 0]) := by
  classical
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
  have h3 : (Fin.cons z (Fin.cons w p) : Fin 3 → ℂ) = ![z, w, p 0] := by
    ext i; fin_cases i <;> rfl
  have e0 : ∀ (g : ℕ) (u : ℂ) (J : Finset (Fin 1)), J = ∅ →
      ω g (J.card + 1) (Fin.cons u (subTuple p J)) = ω g 1 ![u] := by
    rintro g u J rfl
    exact congrArg _ (funext fun i => by fin_cases i; rfl)
  have e1 : ∀ (g : ℕ) (u : ℂ) (J : Finset (Fin 1)), J = Finset.univ →
      ω g (J.card + 1) (Fin.cons u (subTuple p J)) = ω g 2 ![u, p 0] := by
    rintro g u J rfl
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    · rfl
    · exact congrArg p (Subsingleton.elim _ _)
  rw [bracket, if_neg one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one, hu,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), if_pos (Or.inl ⟨rfl, rfl⟩),
    if_neg (by decide), if_neg (by decide), if_pos (Or.inr ⟨rfl, rfl⟩), zero_add, add_zero, h3,
    e1 0 z _ rfl, e0 (1 - 0) w _ (by decide), e0 1 z _ rfl, e1 (1 - 1) w _ (by decide)]

/-- The bracket in genus two with one point. -/
theorem bracket_two_one (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) (p : Fin 0 → ℂ) (z w : ℂ) :
    bracket ω 2 p z w = ω 1 2 ![z, w] + ω 1 1 ![z] * ω 1 1 ![w] := by
  classical
  have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  have h2 : (Fin.cons z (Fin.cons w p) : Fin 2 → ℂ) = ![z, w] := by
    ext i; fin_cases i <;> rfl
  have e0 : ∀ (g : ℕ) (u : ℂ) (J : Finset (Fin 0)), J = ∅ →
      ω g (J.card + 1) (Fin.cons u (subTuple p J)) = ω g 1 ![u] := by
    rintro g u J rfl
    exact congrArg _ (funext fun i => by fin_cases i; rfl)
  rw [bracket, if_neg two_ne_zero, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hu, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
    if_pos (Or.inl ⟨rfl, rfl⟩), if_neg (by decide), if_pos (Or.inr ⟨rfl, by decide⟩), h2,
    e0 1 z _ rfl, e0 (2 - 1) w _ (by decide)]
  ring

/-- The residue that gives `ω₁,₂` of the Airy curve. -/
theorem hasCircleResidue_one_two {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    HasCircleResidue (fun z => 1 / (4 * z * (p ^ 2 - z ^ 2)) * (1 / (2 * z ^ 4 * q ^ 2) +
      (1 / (z - q) ^ 2 * (1 / (16 * z ^ 4)) + 1 / (16 * z ^ 4) * (1 / (-z - q) ^ 2)))) 0
      ((5 * p ^ 4 + 3 * p ^ 2 * q ^ 2 + 5 * q ^ 4) / (32 * p ^ 6 * q ^ 6)) := by
  set c₀ : ℂ := 5 / (32 * p ^ 2 * q ^ 2) with hc₀
  set c₁ : ℂ := (5 * q ^ 2 + 3 * p ^ 2) / (32 * p ^ 4 * q ^ 4) with hc₁
  set c₂ : ℂ := (5 * p ^ 4 + 3 * p ^ 2 * q ^ 2 + 5 * q ^ 4) / (32 * p ^ 6 * q ^ 6) with hc₂
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), (p ^ 2 - z ^ 2) * (q ^ 2 - z ^ 2) ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simp [hp, hq])
  have han : AnalyticAt ℂ (fun z => z * ((c₀ - (p ^ 2 + 2 * q ^ 2) * c₁ +
      (q ^ 4 + 2 * p ^ 2 * q ^ 2) * c₂) + (c₁ - (p ^ 2 + 2 * q ^ 2) * c₂) * z ^ 2 + c₂ * z ^ 4) /
      ((p ^ 2 - z ^ 2) * (q ^ 2 - z ^ 2) ^ 2)) 0 := by
    fun_prop (disch := simp [hp, hq])
  have hres := ((((hasCircleResidue_pow_inv 0 5).const_mul c₀).add
    ((hasCircleResidue_pow_inv 0 3).const_mul c₁)).add
      ((hasCircleResidue_pow_inv 0 1).const_mul c₂)).add (hasCircleResidue_analytic han)
  have h2 := hres.congr (g := fun z => 1 / (4 * z * (p ^ 2 - z ^ 2)) * (1 / (2 * z ^ 4 * q ^ 2) +
      (1 / (z - q) ^ 2 * (1 / (16 * z ^ 4)) + 1 / (16 * z ^ 4) * (1 / (-z - q) ^ 2)))) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne] with z (hz : z ≠ 0) hz2
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 hz2
    have h5 : z - q ≠ 0 := fun e => h4 (by linear_combination (-z - q) * e)
    have h6 : -z - q ≠ 0 := fun e => h4 (by linear_combination (z - q) * e)
    rw [show (q ^ 2 - z ^ 2) ^ 2 = (z - q) ^ 2 * (-z - q) ^ 2 by ring]
    simp only [sub_zero, pow_one, hc₀, hc₁, hc₂]
    field_simp
    ring)
  simpa using h2

/-- The residue that gives `ω₂,₁` of the Airy curve. -/
theorem hasCircleResidue_two_one {p : ℂ} (hp : p ≠ 0) :
    HasCircleResidue (fun z => 1 / (4 * z * (p ^ 2 - z ^ 2)) * (105 / (256 * z ^ 8))) 0
      (105 / (1024 * p ^ 10)) := by
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), p ^ 2 - z ^ 2 ≠ 0 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne (by simp [hp])
  have han : AnalyticAt ℂ (fun z => 105 * z / (1024 * p ^ 10 * (p ^ 2 - z ^ 2))) 0 := by
    fun_prop (disch := simp [hp])
  have hpole := fun k => hasCircleResidue_pow_inv 0 k
  have hres := (((((((hpole 9).const_mul (105 / (1024 * p ^ 2))).add
    ((hpole 7).const_mul (105 / (1024 * p ^ 4)))).add
      ((hpole 5).const_mul (105 / (1024 * p ^ 6)))).add
        ((hpole 3).const_mul (105 / (1024 * p ^ 8)))).add
          ((hpole 1).const_mul (105 / (1024 * p ^ 10))))).add (hasCircleResidue_analytic han)
  have h2 := hres.congr (g := fun z => 1 / (4 * z * (p ^ 2 - z ^ 2)) * (105 / (256 * z ^ 8))) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne] with z (hz : z ≠ 0) hz2
    simp only [sub_zero, pow_one]
    field_simp
    ring)
  simpa using h2

end FurtherNotions.Recursion
