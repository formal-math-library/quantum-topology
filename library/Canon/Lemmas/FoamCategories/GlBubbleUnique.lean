/-
The signs of the categorified quantum group of `gl_m` are the only compatible ones.
-/
import Canon.FoamCategories.CategorifiedGl
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# The signs `glBubble` are determined by the scalars

Parameters that change along every simple root by the scalars `t i j` are determined on each
coset of the root lattice by one value.  On the root lattice, where `glBubble` takes the value
`1` at `0`, it is thus the only such choice with that value.

* `FoamCat.glBubble_zero`: the value at the weight `0`.
* `FoamCat.eq_glBubble_mul_of_mem_rootLattice`: the uniqueness.
-/

universe w

open QuantumGroup

namespace FoamCat

noncomputable section

variable {k : Type w} [CommRing k] {m : ℕ}

/-- At the weight `0` every sign is `1`. -/
theorem glBubble_zero (i : Fin (m - 1)) : glBubble k m 0 i = 1 := by
  simp [glBubble]

/-- Parameters that change along the simple root `α j` by `t i j` differ from `glBubble` on a
coset of the root lattice by a constant. -/
theorem eq_glBubble_mul_of_mem_rootLattice {c : (Fin m → ℤ) → Fin (m - 1) → kˣ}
    (hc : ∀ lam i j, c (lam + (ReductiveDatum.gl m).root j) i = glScalar k m i j * c lam i)
    {v : Fin m → ℤ} (hv : v ∈ AddSubgroup.closure (Set.range (ReductiveDatum.gl m).root))
    (lam : Fin m → ℤ) (i : Fin (m - 1)) :
    c (lam + v) i * glBubble k m lam i = glBubble k m (lam + v) i * c lam i := by
  induction hv using AddSubgroup.closure_induction generalizing lam with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [hc, glBubble_add_root]
    ac_rfl
  | zero => rw [add_zero, mul_comm]
  | add x y _ _ hx hy =>
    have h₁ := hy (lam + x)
    have h₂ := hx lam
    rw [← add_assoc]
    apply mul_right_cancel (b := glBubble k m (lam + x) i)
    rw [mul_assoc, mul_comm (glBubble k m lam i), ← mul_assoc, h₁, mul_assoc, h₂]
    ac_rfl
  | neg x _ hx =>
    have h₁ := hx (lam + -x)
    rw [neg_add_cancel_right] at h₁
    rw [mul_comm, ← h₁, mul_comm]

/-- On the root lattice `glBubble` is the only such choice with the value `1` at `0`. -/
theorem eq_glBubble_of_mem_rootLattice {c : (Fin m → ℤ) → Fin (m - 1) → kˣ}
    (hc : ∀ lam i j, c (lam + (ReductiveDatum.gl m).root j) i = glScalar k m i j * c lam i)
    (h0 : ∀ i, c 0 i = 1) {v : Fin m → ℤ}
    (hv : v ∈ AddSubgroup.closure (Set.range (ReductiveDatum.gl m).root)) (i : Fin (m - 1)) :
    c v i = glBubble k m v i := by
  simpa [glBubble_zero, h0] using eq_glBubble_mul_of_mem_rootLattice hc hv 0 i

end

end FoamCat
