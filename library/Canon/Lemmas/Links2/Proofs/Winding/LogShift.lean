/-
Loops with a logarithm that grows by whole periods and the official winding number.
-/
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding

/-!
# The growth of a logarithm along a loop

`Canon.HasLogShift f k` says that a function `f` on the line has a continuous logarithm which grows
by `2πik` over every interval of length one.  It says that `f` is a closed curve of period one in
the punctured plane with official winding number `k` about the origin.

## Main results

* `Published2.Links.Winding.hasLogShift_iff`.
-/

open scoped unitInterval Real

namespace Published2.Links.Winding

open Published2.Winding

/-- A function `f` on the line has a continuous logarithm that grows by `2πik` over every interval
of length one exactly when it is continuous and of period one and its restriction to `[0, 1]` is a
path that misses the origin and has official winding number `k` about it. -/
theorem hasLogShift_iff {f : ℝ → ℂ} {k : ℤ} :
    Canon.HasLogShift f k ↔ Continuous f ∧ Function.Periodic f 1 ∧
      ∃ γ : C(I, {z : ℂ // z ≠ 0}), (∀ t : I, (γ t : ℂ) = f t) ∧ windingNumber 0 γ = k := by
  have key : ∀ {k : ℤ} (γ : C(I, {z : ℂ // z ≠ 0})), (∀ t : I, (γ t : ℂ) = f t) →
      Canon.HasLogShift f k → windingNumber 0 γ = k := by
    rintro k γ hγ ⟨θ, hθ, h, hk⟩
    rw [windingNumber_eq_of_exp (l := fun t : I => θ t) (by fun_prop) fun t => by
      rw [h, hγ, sub_zero]]
    have h1 : θ 1 = θ 0 + k * (2 * π * Complex.I) := by simpa using hk 0
    simp [h1, Real.pi_ne_zero]
  constructor
  · intro h
    have h' := h
    obtain ⟨θ, hθ, hf, hk⟩ := h'
    have hc : Continuous f := by
      rw [← funext hf]
      fun_prop
    let γ : C(I, {z : ℂ // z ≠ 0}) :=
      ⟨fun t => ⟨f t, hf t ▸ Complex.exp_ne_zero _⟩, by fun_prop⟩
    refine ⟨hc, fun t => ?_, γ, fun _ => rfl, key γ (fun _ => rfl) h⟩
    rw [← hf, ← hf, hk, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rintro ⟨hc, hp, γ, hγ, hk⟩
    have h0 : ∀ t, f t ≠ 0 := fun t => by
      have h := (γ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).2
      rw [hγ] at h
      have h' := hp.sub_int_mul_eq (n := ⌊t⌋) (x := t)
      rw [mul_one] at h'
      rwa [← h']
    obtain ⟨l, hl⟩ := Canon.exists_hasLogShift hc hp h0
    have : (l : ℝ) = k := (key γ hγ hl).symm.trans hk
    rwa [← Int.cast_injective this]

end Published2.Links.Winding
