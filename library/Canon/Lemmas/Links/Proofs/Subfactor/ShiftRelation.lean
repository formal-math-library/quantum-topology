import Canon.Lemmas.Links.Proofs.Subfactor.CanonicalShift

/-!
# The relation between an element and its canonical shift

Let `T 0 ⊆ T 1 ⊆ ⋯` be a Jones tower with Jones projections `e 1, e 2, …`. The canonical shift of an
element `x` of `(T 0)' ∩ T k` is an element `y` of `(T 2)' ∩ T (k + 2)`. It is determined by the
relation `u * x = y * u` with the product `u = e 1 * e 2 * ⋯ * e (k + 1)`, as in
`Published.Subfactor.IsCanonicalShift`, and also by the relation `y * e 1 = τ⁻ᵏ • u * x * star u`
with the Markov constant `τ`, as in `Subfactor.Tower.IsShiftAt`. The first relation describes the
shift of `(T i)' ∩ T j` for all `i ≤ j`, the second one for `i = 0` only.

## Main result

* `Published.Links.Subfactor.isShiftAt_iff`: the two relations agree in every Jones tower.
-/

namespace Published.Links.Subfactor

open _root_.Subfactor _root_.Subfactor.Tower Published.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- **Canonical shifts.** In a Jones tower an element `y` is the canonical shift of an element `x`
of `(T 0)' ∩ T k` in the sense of `Subfactor.Tower.IsShiftAt` exactly when it is in the sense of
`Published.Subfactor.IsCanonicalShift`. -/
theorem isShiftAt_iff (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x y : B} :
    IsShiftAt T e tr k x y ↔ IsCanonicalShift T e 0 k x y := by
  have key (hx : x ∈ relativeCommutant (T 0) (T k)) := isCanonicalShift_shift h (Nat.zero_le k) hx
  refine ⟨fun hy => hy.shift_eq h ▸ key hy.1, fun hy => ?_⟩
  rw [isCanonicalShift_unique h (Nat.zero_le k) hy (key hy.1)]
  exact isShiftAt_shift h hy.1

end Published.Links.Subfactor
