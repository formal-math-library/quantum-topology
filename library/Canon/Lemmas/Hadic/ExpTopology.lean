/-
The exponential in the h-adic topology is the exponential of Mathlib.
-/
import Canon.Lemmas.Hadic.Exp
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The exponential of the `h`-adic topology

An algebra `A` over `k⟦X⟧` that is separated and complete for the `h`-adic topology, `h = X`, is a
topological ring, and Mathlib has an exponential for every topological ring.  On the multiples of
`h` it is `Hadic.exp`: the exponential series converges there in the `h`-adic topology.

## Main results

* `Hadic.hasSum_exp`: the exponential series of a multiple of `h` converges to `Hadic.exp`.
* `Hadic.exp_eq_normedSpace_exp`: `Hadic.exp` is the exponential of Mathlib.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- In a complete algebra the exponential series of a multiple of `h` converges, in the `h`-adic
topology, and its sum is the exponential. -/
theorem hasSum_exp [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {x : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) :
    HasSum k (fun m : ℕ => (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧) • x ^ m) (exp k x) := by
  have h := isZeroConvergent_mul_pow k
    (fun m : ℕ => algebraMap k⟦X⟧ A (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹))) hx
  simp only [← Algebra.smul_def] at h
  exact h.hasSum_tsum k

/-- **The exponential is that of Mathlib.**  In an algebra that is separated and complete for the
`h`-adic topology, the exponential of a multiple of `h` is the exponential of Mathlib for this
topology. -/
theorem exp_eq_normedSpace_exp [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [t : TopologicalSpace A] [IsTopologicalRing A] (ht : t = adicTopology k A) {x : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) : exp k x = NormedSpace.exp x := by
  have := t2Space_adicTopology k A
  have h := (hasSum_iff_hasSum_adicTopology k _ _).1 (hasSum_exp k hx)
  rw [← ht] at this h
  let _ : Algebra ℚ A := Algebra.compHom A ((C : k →+* k⟦X⟧).comp (algebraMap ℚ k))
  rw [NormedSpace.exp_eq_tsum_rat]
  exact h.tsum_eq.symm

end Hadic
