/-
The grading of the integer surgery cones by the formulas of its source.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.ConeGrading

/-!
# The degrees of the integer surgery cones

Ozsváth and Szabó grade the mapping cones `X⁺(n)` and `X⁺(-n)` by an explicit shift of the Maslov
grading on every copy of `B⁺` and then shift the copies of `A⁺` so that all maps `v` and `h` lower
the degree by one. This is `KnotFloer.coneGrading`.

## Main results

* `KnotFloer.eq_coneGrading_iff`, `KnotFloer.eq_coneGrading_neg_iff`: the grading of `X⁺(n)` and
  that of `X⁺(-n)`, for positive `n`.
-/

open Finsupp KnotFloer.SurgeryFormula KnotFloer.PlusCone FurtherTheory.SurgeryCone

namespace KnotFloer

variable {G : Type*} {C : KnotComplex G} (e : FlipEquivalence C)

/-- A grading of a cone is known from its values on the copies of `B⁺`, if it is the Maslov grading
up to a constant on every copy of `A⁺` and the differential lowers it by one. -/
theorem eq_coneGrading_iff_of_ne_zero {s : ℤ → ℤ} {step : ℤ} (hstep : step ≠ 0)
    {gr : ConeBasis C s → ℤ} :
    gr = coneGrading C s step ↔
      (∃ a : ℤ → ℤ, ∀ m p, gr (.inl ⟨m, p⟩) = (aComplex C (s m)).grading p + a m) ∧
      (∀ m q, gr (.inr (m, q)) = coneGrading C s step (.inr (m, q))) ∧
      IsHomogeneous gr gr (-1) (coneDifferential C e s step) := by
  constructor
  · rintro rfl
    exact ⟨⟨fun m => coneShift s step m + if step < 0 then 1 else 0, fun m p => add_assoc _ _ _⟩,
      fun _ _ => rfl, isHomogeneous_coneDifferential_of_ne_zero e hstep⟩
  · rintro ⟨⟨a, ha⟩, hb, hgr⟩
    funext x
    rcases x with ⟨m, p⟩ | ⟨m, q⟩
    · let p₀ : regionBasis C.alexander (aRegion (s m)) := ⟨(p.1.1, 0), le_max_left (0 : ℤ) _⟩
      let q₀ : regionBasis C.alexander bRegion := ⟨(p.1.1, 0), le_refl (0 : ℤ)⟩
      have h₁ : (verticalMap C (s m)).1 (single p₀ 1) q₀ ≠ 0 := by
        rw [verticalMap, projection_apply_single]
        simp [p₀, q₀]
      have h₂ := hgr (.inl ⟨m, p₀⟩) (.inr (m, q₀)) (mem_support_iff.2 (by
        rw [show single (Sum.inl ⟨m, p₀⟩ : ConeBasis C s) (1 : ZMod 2) =
            coneInclA C s m (single p₀ 1) by simp [coneInclA], ← readB_apply,
          coneDifferential_inclA, map_add, map_add, readB_inclA, readB_inclB,
          readB_inclB_ne fun h => hstep (by omega), zero_add, add_zero]
        exact h₁))
      have h₃ := (verticalMap C (s m)).2.2.2 p₀ q₀ (mem_support_iff.2 h₁)
      rw [hb, ha] at h₂
      rw [ha]
      simp only [coneGrading, Sum.elim_inl, Sum.elim_inr] at h₂ h₃ ⊢
      omega
    · exact hb m q

/-- **The grading of `X⁺(n)` for positive `n`.** On the copy of `B⁺` with the label `σ + l n`, for
`0 ≤ σ < n`, it is the Maslov grading with `2 l σ + n l (l - 1) - 1` added, and the copies of `A⁺`
are shifted so that all maps `v` and `h` lower the degree by one. -/
theorem eq_coneGrading_iff {n : ℤ} (hn : 0 < n) {gr : ConeBasis C id → ℤ} :
    gr = coneGrading C id n ↔
      (∃ a : ℤ → ℤ, ∀ s p, gr (.inl ⟨s, p⟩) = (aComplex C s).grading p + a s) ∧
      (∀ σ l q, 0 ≤ σ → σ < n → gr (.inr (σ + l * n, q)) =
        (bComplex C).grading q + (2 * l * σ + n * l * (l - 1) - 1)) ∧
      IsHomogeneous gr gr (-1) (coneDifferential C e id n) := by
  have h (σ l q) (h₀ : 0 ≤ σ) (h₁ : σ < n) : coneGrading C id n (.inr (σ + l * n, q)) =
      (bComplex C).grading q + (2 * l * σ + n * l * (l - 1) - 1) := by
    have := coneShift_id hn.ne' (Int.fdiv_eq_zero_of_lt h₀ h₁) l
    simp only [coneGrading, Sum.elim_inr, this, if_neg hn.not_gt]
    ring
  rw [eq_coneGrading_iff_of_ne_zero e hn.ne']
  refine and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun hb σ l q h₀ h₁ => ?_, fun hb m q => ?_⟩
  · rw [hb, h σ l q h₀ h₁]
  · have h₂ := hb (m % n) (m / n) q (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
    have h₃ := h (m % n) (m / n) q (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
    rw [← h₃, mul_comm, Int.emod_add_mul_ediv] at h₂
    exact h₂

/-- **The grading of `X⁺(-n)` for positive `n`.** On the copy of `B⁺` with the label `-(σ + l n)`,
for `0 ≤ σ < n`, it is the Maslov grading with `2 l σ + n l (l - 1)` subtracted, and the copies of
`A⁺` are shifted so that all maps `v` and `h` lower the degree by one. -/
theorem eq_coneGrading_neg_iff {n : ℤ} (hn : 0 < n) {gr : ConeBasis C id → ℤ} :
    gr = coneGrading C id (-n) ↔
      (∃ a : ℤ → ℤ, ∀ s p, gr (.inl ⟨s, p⟩) = (aComplex C s).grading p + a s) ∧
      (∀ σ l q, 0 ≤ σ → σ < n → gr (.inr (-(σ + l * n), q)) =
        (bComplex C).grading q - (2 * l * σ + n * l * (l - 1))) ∧
      IsHomogeneous gr gr (-1) (coneDifferential C e id (-n)) := by
  have h (σ l q) (h₀ : 0 ≤ σ) (h₁ : σ < n) : coneGrading C id (-n) (.inr (-(σ + l * n), q)) =
      (bComplex C).grading q - (2 * l * σ + n * l * (l - 1)) := by
    have := coneShift_id (n := -n) (σ := -σ) (by omega) (by
      rw [Int.neg_fdiv_neg]; exact Int.fdiv_eq_zero_of_lt h₀ h₁) l
    rw [show -σ + l * -n = -(σ + l * n) by ring] at this
    simp only [coneGrading, Sum.elim_inr, this, if_pos (neg_neg_of_pos hn)]
    ring
  rw [eq_coneGrading_iff_of_ne_zero e (by omega)]
  refine and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun hb σ l q h₀ h₁ => ?_, fun hb m q => ?_⟩
  · rw [hb, h σ l q h₀ h₁]
  · have h₂ := hb (-m % n) (-m / n) q (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
    have h₃ := h (-m % n) (-m / n) q (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
    rw [← h₃, mul_comm, Int.emod_add_mul_ediv, neg_neg] at h₂
    exact h₂

end KnotFloer
