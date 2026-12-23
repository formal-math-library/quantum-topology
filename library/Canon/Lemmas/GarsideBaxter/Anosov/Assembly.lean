/-
A criterion for being Borel-Anosov by chains of totally positive steps.
-/
import Canon.FockGoncharov.HigherTeichmuller.Anosov
import Canon.Lemmas.GarsideBaxter.Anosov.SingularGap

/-!
# Borel–Anosov from chains of totally positive steps

A homomorphism to `PGL_m(ℝ)` is Borel–Anosov when every element is a bounded element, times at
least linearly many steps that are totally positive in frames from a finite set, times a bounded
one.

## Main statements

* `GarsideBaxter.Anosov.isBorelAnosov_of_chains`: that criterion.
-/

open Matrix FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.Anosov

variable {m : ℕ}

/-- Lifts of one element of `PGL_m` differ by a scalar. -/
theorem exists_smul_eq_of_mk_eq {A A' : GL (Fin m) ℝ} (h : (A : RealPGL m) = (A' : RealPGL m)) :
    ∃ s : ℝ, s ≠ 0 ∧ (A : Matrix (Fin m) (Fin m) ℝ) = s • (A' : Matrix (Fin m) (Fin m) ℝ) := by
  obtain ⟨s, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 h.symm
  refine ⟨s, s.ne_zero, ?_⟩
  ext i j
  simp [Matrix.mul_diagonal, mul_comm]

/-- **Borel–Anosov from chains.**  Finitely many frames `g` and elements `Δ`; every element is one
of `Δ`, times `n` steps in `Δ` that are totally positive from frame to frame up to a scalar, times
one of `Δ`, with `n + 2` at least its word length up to a factor. -/
theorem isBorelAnosov_of_chains {Γ : Type*} [Group Γ] {X : Type*} {S : Set Γ} (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) {ρ : Γ →* RealPGL m} (T : Finset X) (Δ : Finset Γ)
    (g : X → GL (Fin m) ℝ) (L : ℕ)
    (h : ∀ γ : Γ, ∃ (n : ℕ) (δ δ' : Γ) (ε : ℕ → Γ) (t : ℕ → X),
      δ ∈ Δ ∧ δ' ∈ Δ ∧ (∀ i, t i ∈ T) ∧
      (∀ i, ε i ∈ Δ ∧ ∀ A : GL (Fin m) ℝ, (A : RealPGL m) = ρ (ε i) → ∃ s : ℝ, s ≠ 0 ∧
        (s • ((g (t i) * A * (g (t (i + 1)))⁻¹ : GL (Fin m) ℝ) :
          Matrix (Fin m) (Fin m) ℝ)).IsTotallyPositive) ∧
      γ = δ * ((List.range n).map ε).prod * δ' ∧ wordLength S γ ≤ L * (n + 2)) :
    IsBorelAnosov S ρ := by
  classical
  choose lift hlift using fun γ : Γ => QuotientGroup.mk_surjective (ρ γ)
  let ι := {p : Δ × T × T // ∃ s : ℝ, s ≠ 0 ∧ (s • ((g p.2.1 * lift p.1 * (g p.2.2)⁻¹ :
    GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)).IsTotallyPositive}
  choose scale hscale hpos using fun p : ι => p.2
  let B : (Δ × T) × Bool → GL (Fin m) ℝ := fun p =>
    bif p.2 then lift p.1.1 * (g p.1.2)⁻¹ else g p.1.2 * lift p.1.1
  obtain ⟨c, C, hc, hC, hbound⟩ := exists_log_singularValue_div_ge hpos B
  refine ⟨hS, hgen, c / (L + 1), C + 2 * c, by positivity, by positivity, fun γ A hA i hi => ?_⟩
  obtain ⟨n, δ, δ', ε, t, hδ, hδ', ht, hε, hγ, hlen⟩ := h γ
  let e : ℕ → ι := fun j => ⟨(⟨ε j, (hε j).1⟩, ⟨t j, ht j⟩, ⟨t (j + 1), ht (j + 1)⟩),
    (hε j).2 (lift (ε j)) (hlift (ε j))⟩
  have hprod : ∀ n : ℕ, ∃ (A' : GL (Fin m) ℝ) (s : ℝ), s ≠ 0 ∧
      (A' : RealPGL m) = ρ ((List.range n).map ε).prod ∧
        (A' : Matrix (Fin m) (Fin m) ℝ) = s • (((g (t 0))⁻¹ : GL (Fin m) ℝ) *
          (((List.range n).map e).map fun p => scale p • ((g p.1.2.1 * lift p.1.1 *
            (g p.1.2.2)⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)).prod *
          (g (t n) : Matrix (Fin m) (Fin m) ℝ)) := by
    intro n
    induction n with
    | zero => exact ⟨1, 1, one_ne_zero, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨A', s, hs, hA', heq⟩ := ih
      refine ⟨A' * lift (ε n), s * (scale (e n))⁻¹, mul_ne_zero hs (inv_ne_zero (hscale _)),
        ?_, ?_⟩
      · rw [List.range_succ, List.map_append, List.prod_append, map_mul, QuotientGroup.mk_mul,
          hA', hlift]
        simp
      · simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one, Units.val_mul, heq, e]
        simp [Matrix.mul_assoc, smul_smul, hscale]
  obtain ⟨A', s, hs, hA', heq⟩ := hprod n
  obtain ⟨s', hs', hAA'⟩ := exists_smul_eq_of_mk_eq (A' := lift δ * A' * lift δ')
    (show (A : RealPGL m) = _ by simp [hA, hγ, hA', hlift])
  have key : (A : Matrix (Fin m) (Fin m) ℝ) = (s' * s) •
      ((B ((⟨δ, hδ⟩, ⟨t 0, ht 0⟩), true) : Matrix (Fin m) (Fin m) ℝ) *
        (((List.range n).map e).map fun p => scale p • ((g p.1.2.1 * lift p.1.1 *
            (g p.1.2.2)⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)).prod *
        (B ((⟨δ', hδ'⟩, ⟨t n, ht n⟩), false) : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [hAA', Units.val_mul, Units.val_mul, heq]
    simp [B, Matrix.mul_assoc, smul_smul]
  have hb := hbound ((List.range n).map e) ((⟨δ, hδ⟩, ⟨t 0, ht 0⟩), true)
    ((⟨δ', hδ'⟩, ⟨t n, ht n⟩), false) (s' * s) (mul_ne_zero hs' hs) i hi
  rw [← key, List.length_map, List.length_range] at hb
  refine le_trans ?_ hb
  have hL : (wordLength S γ : ℝ) ≤ (L + 1) * (n + 2) := by
    calc (wordLength S γ : ℝ) ≤ ((L * (n + 2) : ℕ) : ℝ) := Nat.cast_le.2 hlen
      _ ≤ _ := by push_cast; nlinarith
  rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end GarsideBaxter.Anosov
