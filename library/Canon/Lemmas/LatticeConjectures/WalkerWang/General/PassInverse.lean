import Canon.Lemmas.LatticeConjectures.Modular.PassPoint
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.PassNorm

/-!
# A passage against the branching undoes one along it

The rescaled blocks of the passage are unitary, so the passage against the branching, with the
ratios of the quantum dimensions of the segments as weights, is a left inverse of the passage
along the branching on the junctions of each block.

## Main results

* `LatticeConjectures.passMatrix_down_mul_up`.
-/

open Matrix

namespace LatticeConjectures

open FusionTheory Modular

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (B : T.Braiding)

/-- **A passage against the branching undoes one along it.** -/
theorem passMatrix_down_mul_up (above : Bool) {s U W : M}
    (l₁ l : Σ X, T.V s X U × T.V s X W) :
    (passMatrix T B s true above * passMatrix T B s false above)
        (⟨s, l₁.1, U, l₁.2.1⟩, ⟨s, l₁.1, W, l₁.2.2⟩) (⟨s, l.1, U, l.2.1⟩, ⟨s, l.1, W, l.2.2⟩) =
      if l₁ = l then 1 else 0 := by
  classical
  let f : (Σ X', T.V s W X' × T.V s U X') → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) :=
    fun r => (⟨s, W, r.1, r.2.1⟩, ⟨s, U, r.1, r.2.2⟩)
  have hf : Function.Injective f := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    cases h
    rfl
  have hz : ∀ z ∉ Finset.univ.image f,
      passMatrix T B s false above z (⟨s, l.1, U, l.2.1⟩, ⟨s, l.1, W, l.2.2⟩) = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨U', X, W', X', ψ, ψ₀, ψ', ψ₀', rfl, hl⟩ := exists_of_passMatrix_ne_zero hne
    simp only [cond_false] at hl hz
    cases hl
    exact hz (Finset.mem_image.2 ⟨⟨X', ψ', ψ₀'⟩, Finset.mem_univ _, rfl⟩)
  have key := congrFun (congrFun (passBlock_unitary T B s U W above).1 l) l₁
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at key
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    fun z _ h => by rw [hz z h, mul_zero], Finset.sum_image fun a _ b _ h => hf h]
  have hd := fun a => T.qdim_pos a
  calc _ = ((√(T.qdim l₁.1 / T.qdim l.1) : ℝ) : ℂ) *
        ∑ r, passBlock T B s U W above l r * star (passBlock T B s U W above l₁ r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [f, passMatrix_forward, passMatrix_backward]
        have h : T.qdim l₁.1 * T.qdim r.1 / (T.qdim U * T.qdim W) =
            √(T.qdim l₁.1 / T.qdim l.1) * √(T.qdim l.1 * T.qdim r.1 / (T.qdim U * T.qdim W)) *
              √(T.qdim l₁.1 * T.qdim r.1 / (T.qdim U * T.qdim W)) := by
          have := hd U; have := hd W; have := hd r.1; have := hd l.1; have := hd l₁.1
          rw [← Real.sqrt_mul (by positivity),
            show T.qdim l₁.1 / T.qdim l.1 * (T.qdim l.1 * T.qdim r.1 / (T.qdim U * T.qdim W)) =
              T.qdim l₁.1 * T.qdim r.1 / (T.qdim U * T.qdim W) by field_simp,
            Real.mul_self_sqrt (by positivity)]
        rw [h]
        simp only [passBlock, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
    _ = _ := by
        rw [key]
        by_cases h : l₁ = l
        · subst h
          simp [div_self (hd l₁.1).ne']
        · simp [h, Ne.symm h]

end LatticeConjectures
