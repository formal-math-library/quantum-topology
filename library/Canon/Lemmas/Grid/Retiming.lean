/-
Changes of parameter with prescribed times.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Changes of parameter with prescribed times

## Main results

* `Grid.exists_pos_forall_le_of_periodic`
* `Grid.stair_add_const`
* `Grid.exists_retiming`
-/

open scoped ContDiff

namespace Grid

/-! ### Changes of parameter -/

/-- A positive sequence indexed by the integers that repeats after `N` terms is bounded below by
a positive number. -/
theorem exists_pos_forall_le_of_periodic {N : ℕ} (hN : 0 < N) {f : ℤ → ℝ}
    (hper : Function.Periodic f (N : ℤ)) (hpos : ∀ k, 0 < f k) : ∃ δ > 0, ∀ k, δ ≤ f k := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image (Finset.range N) (fun k : ℕ => f k)
    ⟨0, Finset.mem_range.2 hN⟩
  refine ⟨f k₀, hpos _, fun k => ?_⟩
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 : f k = f (k % N) := by
    have h2 := (hper.int_mul (k / N)) (k % N)
    rw [Int.cast_id] at h2
    rw [← h2]
    congr 1
    have := Int.emod_add_mul_ediv k N
    linarith [mul_comm (k / (N : ℤ)) (N : ℤ)]
  have h3 : k % N = ((k % N).toNat : ℤ) := (Int.toNat_of_nonneg (Int.emod_nonneg k hN'.ne')).symm
  have h4 : (k % N).toNat < N := by
    have := Int.emod_lt_of_pos k hN'
    omega
  rw [h1, h3]
  exact hk₀ _ (Finset.mem_range.2 h4)

/-- Adding a constant to a sequence adds it to the staircase function. -/
theorem stair_add_const (a : ℤ → ℝ) (c : ℝ) (s : ℝ) :
    Real.stair (fun q => a q + c) s = Real.stair a s + c := by
  simp only [Real.stair]
  ring

/-- **Retiming.**  For a strictly increasing sequence of times `τ` that advances by `2π` every
`2p` terms there is a change of parameter of the circle, a smooth function `φ` with positive
derivative and `φ (t + 2π) = φ t + 2π`, that takes the `k`-th multiple of `π / p` to `τ k`, for
every integer `k`. -/
theorem exists_retiming {p : ℕ} (hp : 0 < p) {τ : ℤ → ℝ} (hτ : StrictMono τ)
    (hper : ∀ k, τ (k + 2 * p) = τ k + 2 * Real.pi) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
      ∀ k : ℤ, φ (k * (Real.pi / p)) = τ k := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have he : 0 < Real.pi / p := div_pos Real.pi_pos hp'
  set e : ℝ := Real.pi / p with hedef
  have hpe : (p : ℝ) * e = Real.pi := by
    rw [hedef]
    field_simp
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ k, δ ≤ τ (k + 1) - τ k := by
    refine exists_pos_forall_le_of_periodic (N := 2 * p) (by omega) (fun k => ?_)
      (fun k => sub_pos.2 (hτ (by omega)))
    show τ (k + ((2 * p : ℕ) : ℤ) + 1) - τ (k + ((2 * p : ℕ) : ℤ)) = τ (k + 1) - τ k
    push_cast
    rw [show k + 2 * (p : ℤ) + 1 = k + 1 + 2 * p by ring, hper, hper]
    ring
  set m : ℝ := δ / e with hmdef
  have hm : 0 < m := div_pos hδ he
  have hme : m * e = δ := by
    rw [hmdef]
    field_simp
  set a : ℤ → ℝ := fun j => τ (j + 1) - m * ((j : ℝ) + 1) * e with hadef
  have hamono : ∀ j, 0 ≤ a (j + 1) - a j := by
    intro j
    have h1 := hδle (j + 1)
    simp only [hadef]
    push_cast
    nlinarith
  refine ⟨fun t => m * t + Real.stair a (2 * t / e - 1), ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul contDiff_id).add ((Real.contDiff_stair a).comp
      (((contDiff_const.mul contDiff_id).div_const e).sub contDiff_const))
  · intro t
    obtain ⟨q, h1, h2⟩ : ∃ q : ℤ, 2 * (q : ℝ) < 2 * t / e - 1 ∧ 2 * t / e - 1 < 2 * q + 3 := by
      refine ⟨⌈(2 * t / e - 1) / 2⌉ - 1, ?_, ?_⟩
      · have := Int.ceil_lt_add_one ((2 * t / e - 1) / 2)
        push_cast
        linarith
      · have := Int.le_ceil ((2 * t / e - 1) / 2)
        push_cast
        linarith
    have h3 := Real.hasDerivAt_stair a h1 h2
    have h4 : HasDerivAt (fun t : ℝ => 2 * t / e - 1) (2 / e) t := by
      have h := (((hasDerivAt_id t).const_mul 2).div_const e).sub_const 1
      simpa using h
    have h5' := HasDerivAt.comp t h3 h4
    have h5 : HasDerivAt (fun t => m * t + Real.stair a (2 * t / e - 1))
        (m * 1 + (a (q + 1) - a q) *
          deriv Real.smoothTransition (2 * t / e - 1 - 2 * q - 1) * (2 / e)) t :=
      ((hasDerivAt_id t).const_mul m).add h5'
    rw [h5.deriv]
    have h6 : 0 ≤ deriv Real.smoothTransition (2 * t / e - 1 - 2 * q - 1) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h7 : 0 ≤ (a (q + 1) - a q) *
        deriv Real.smoothTransition (2 * t / e - 1 - 2 * q - 1) * (2 / e) :=
      mul_nonneg (mul_nonneg (hamono q) h6) (div_pos two_pos he).le
    linarith
  · intro t
    have h1 : 2 * (t + 2 * Real.pi) / e - 1 = 2 * t / e - 1 + 2 * ((2 * p : ℤ) : ℝ) := by
      push_cast
      rw [← hpe]
      field_simp
      ring
    have h2 : (fun q : ℤ => a (q + 2 * p)) = fun q => a q + (2 * Real.pi - m * (2 * Real.pi)) := by
      funext q
      simp only [hadef]
      rw [show q + 2 * (p : ℤ) + 1 = q + 1 + 2 * p by ring, hper]
      push_cast
      rw [← hpe]
      ring
    have h3 := Real.stair_shift a (2 * p) (2 * t / e - 1)
    rw [h2, stair_add_const] at h3
    show m * (t + 2 * Real.pi) + Real.stair a (2 * (t + 2 * Real.pi) / e - 1) = _
    rw [h1, ← h3]
    ring
  · intro k
    have h1 : 2 * ((k : ℝ) * e) / e - 1 = 2 * k - 1 := by
      field_simp
    show m * ((k : ℝ) * e) + Real.stair a (2 * ((k : ℝ) * e) / e - 1) = τ k
    rw [h1, Real.stair_of_mem_Icc a (q := k - 1) (by push_cast; linarith) (by push_cast; linarith)]
    simp only [hadef]
    push_cast
    rw [sub_add_cancel, sub_add_cancel]
    ring

end Grid
