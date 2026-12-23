/-
Roots of unity next to the points of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Roots of unity and arcs

The roots of `-1` divide the circle into arcs, and there is one root of unity in each.

## Main definitions

* `FurtherProofs.PropertyP.nearRoot k r`: the root of unity in the arc of `r`.

## Main results

* `FurtherProofs.PropertyP.eventually_nearRoot_eq`: it is constant on the arcs.
* `FurtherProofs.PropertyP.exists_arcs`: sets of roots of unity with given ends.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A `k`-th root of unity next to a number of norm one. -/
def nearRoot (k : ℕ) (r : ℂ) : ℂ := r / Complex.exp (Complex.log (r ^ k) / k)

variable {k : ℕ} [NeZero k]

theorem nearRoot_pow {r : ℂ} (hr : r ≠ 0) : nearRoot k r ^ k = 1 := by
  rw [nearRoot, div_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne (k : ℂ)),
    Complex.exp_log (pow_ne_zero k hr), div_self (pow_ne_zero k hr)]

/-- The root of unity jumps only at the roots of negative numbers. -/
theorem eventually_nearRoot_eq {r : ℂ} (hr : r ^ k ∈ Complex.slitPlane) :
    ∀ᶠ r' in 𝓝 r, nearRoot k r' = nearRoot k r := by
  have hr0 : r ≠ 0 := fun h => by
    rw [h, zero_pow (NeZero.ne k)] at hr
    exact Complex.slitPlane_ne_zero hr rfl
  have h1 : ContinuousAt (nearRoot k) r := by
    unfold nearRoot
    have h2 : ContinuousAt (fun r => Complex.log (r ^ k) / k) r :=
      ((continuousAt_id.pow k).clog hr).div_const _
    exact continuousAt_id.div h2.cexp (Complex.exp_ne_zero _)
  have h2 : ((Polynomial.nthRoots k (1 : ℂ)).toFinset \ {nearRoot k r} : Set ℂ).Finite :=
    (Finset.finite_toSet _).subset sdiff_subset
  filter_upwards [h1.eventually (h2.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
    isOpen_ne.mem_nhds hr0] with r' h h0
  by_contra h3
  refine h ⟨?_, h3⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (NeZero.pos k)]
  exact nearRoot_pow h0

theorem nearRoot_mul_exp {ξ : ℂ} (hξ : ξ ^ k = 1) {s : ℝ} (hs : |s| < 1 / 2) :
    nearRoot k (ξ * Complex.exp (2 * Real.pi * s / k * Complex.I)) = ξ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have h3 : (ξ * Complex.exp (2 * Real.pi * s / k * Complex.I)) ^ k =
      Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
    rw [mul_pow, hξ, one_mul, ← Complex.exp_nat_mul]
    congr 1
    have := NeZero.ne (k : ℂ)
    push_cast
    field_simp
  have h4 : Complex.log (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) =
      (2 * Real.pi * s : ℝ) * Complex.I := by
    refine Complex.log_exp ?_ ?_ <;> simp <;> nlinarith [Real.pi_pos]
  rw [nearRoot, h3, h4]
  have h5 : ((2 * Real.pi * s : ℝ) * Complex.I : ℂ) / k = 2 * Real.pi * s / k * Complex.I := by
    push_cast
    ring
  rw [h5, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

/-- Signs of the roots of unity with product one are the jumps of a set of roots of unity: a sign is
`-1` if exactly one of the root and the next one belongs to the set. -/
theorem exists_arcs {σ : rootsOfUnity k ℂ → ℤˣ} (h : ∏ᶠ ζ, σ ζ = 1) :
    ∃ S : Set ℂ, ∀ ξ : rootsOfUnity k ℂ, σ ξ = 1 ↔ ((((ξ : ℂˣ) : ℂ) ∈ S) ↔
      ((ξ : ℂˣ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / k) ∈ S) := by
  have := Fintype.ofFinite (rootsOfUnity k ℂ)
  have hη := Complex.isPrimitiveRoot_exp k (NeZero.ne k)
  set η := Complex.exp (2 * Real.pi * Complex.I / k)
  let ω : rootsOfUnity k ℂ := hη.toRootsOfUnity
  have hω (i : ℕ) : (((ω ^ i : rootsOfUnity k ℂ) : ℂˣ) : ℂ) = η ^ i := by
    simp [ω]
  have h1 (ξ : rootsOfUnity k ℂ) : ∃ i < k, ω ^ i = ξ := by
    obtain ⟨i, hi, h1⟩ := hη.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' k _).1 ξ.2)
    exact ⟨i, hi, Subtype.ext (Units.ext ((hω i).trans h1))⟩
  have h2 : ∏ i ∈ Finset.range k, σ (ω ^ i) = 1 := by
    rw [← h, finprod_eq_prod_of_fintype]
    refine Finset.prod_nbij (fun i => ω ^ i) (fun _ _ => Finset.mem_univ _)
      (fun i hi j hj hij => ?_) (fun ξ _ => ?_) fun _ _ => rfl
    · refine hη.pow_inj (by simpa using hi) (by simpa using hj) ?_
      rw [← hω, ← hω]
      exact congrArg (fun ξ : rootsOfUnity k ℂ => ((ξ : ℂˣ) : ℂ)) hij
    · obtain ⟨i, hi, rfl⟩ := h1 ξ
      exact ⟨i, by simpa using hi, rfl⟩
  have h3 : ω ^ k = 1 := Subtype.ext (Units.ext ((hω k).trans hη.pow_eq_one))
  let P (i : ℕ) : ℤˣ := ∏ l ∈ Finset.range i, σ (ω ^ l)
  have hP : Function.Periodic P k := fun i => by
    show ∏ l ∈ Finset.range (i + k), _ = _
    rw [add_comm, Finset.prod_range_add, h2, one_mul]
    exact Finset.prod_congr rfl fun l _ => by rw [pow_add, h3, one_mul]
  have hS (i : ℕ) : η ^ i ∈ {z | ∃ i, η ^ i = z ∧ P i = -1} ↔ P i = -1 := by
    refine ⟨fun ⟨l, hl, hl'⟩ => ?_, fun hi => ⟨i, rfl, hi⟩⟩
    have h4 : l % k = i % k := hη.pow_inj (l.mod_lt (NeZero.pos k)) (i.mod_lt (NeZero.pos k)) (by
      rwa [hη.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf])
    rw [← hP.map_mod_nat, ← h4, hP.map_mod_nat, hl']
  refine ⟨{z | ∃ i, η ^ i = z ∧ P i = -1}, fun ξ => ?_⟩
  obtain ⟨i, -, rfl⟩ := h1 ξ
  rw [hω, ← pow_succ, hS, hS, show P (i + 1) = P i * σ (ω ^ i) from Finset.prod_range_succ _ _]
  rcases Int.units_eq_one_or (P i) with h5 | h5 <;>
    rcases Int.units_eq_one_or (σ (ω ^ i)) with h6 | h6 <;> simp [h5, h6]

end FurtherProofs.PropertyP
