import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration

/-!
# A horizontal section is determined by its value at a point

At a point of a smooth curve in characteristic zero let `t` be a parameter of the local ring and
`D` a derivation with `D t` a unit. A horizontal section of a module with connection along `D`
that vanishes at the point vanishes identically: writing it as `t ^ j • n`, horizontality forces
`n` to be a multiple of `t`. So horizontal sections embed in the fibre at the point. On a curve
this makes the framed stack of local systems free of automorphisms, and it is the vanishing
that makes the stack of connections with a pole of order one at the point smooth near the
regular ones, whence local systems are a global complete intersection.
-/

namespace Canon.LanglandsStatement.LocalSystems

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {M : Type*} [AddCommGroup M]
  [Module R M] {D : Derivation k R R} {t : R} {conn : M →+ M}

/-- A horizontal section divisible by `t` is divisible by every power of `t`. -/
theorem exists_pow_smul_of_horizontal (hD : IsUnit (D t))
    (hchar : ∀ j : ℕ, IsUnit ((j + 1 : ℕ) : R)) (htors : ∀ n : M, t • n = 0 → n = 0)
    (hconn : ∀ (r : R) (n : M), conn (r • n) = D r • n + r • conn n)
    {m : M} (h₀ : conn m = 0) (h₁ : ∃ n, m = t • n) (j : ℕ) : ∃ n, m = t ^ j • n := by
  induction j with
  | zero => exact ⟨m, by simp⟩
  | succ j ih =>
    obtain rfl | j := j
    · simpa using h₁
    obtain ⟨n, rfl⟩ := ih
    have hpow : ∀ (i : ℕ) (x : M), t ^ i • x = 0 → x = 0 := fun i => by
      induction i with
      | zero => simp
      | succ i hi => exact fun x hx => htors x (hi _ (by rwa [pow_succ, mul_smul] at hx))
    have h : (((j + 1 : ℕ) : R) * D t) • n + t • conn n = 0 := by
      refine hpow j _ ?_
      rw [hconn, D.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul] at h₀
      rw [smul_add, ← mul_smul, ← mul_smul, ← pow_succ]
      convert h₀ using 3
      ring
    obtain ⟨u, hu⟩ := (hchar j).mul hD
    refine ⟨-((↑u⁻¹ : R) • conn n), ?_⟩
    rw [pow_succ t (j + 1), mul_smul, smul_neg, smul_comm t (↑u⁻¹ : R) (conn n)]
    congr 1
    rw [← hu] at h
    rw [eq_neg_of_add_eq_zero_right h, smul_neg, neg_neg, ← mul_smul, Units.inv_mul, one_smul]

/-- A horizontal section vanishing at the point is zero, the module being finite without
`t`-torsion over a Noetherian local ring with `t` in the maximal ideal. -/
theorem eq_zero_of_horizontal [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (ht : ¬ IsUnit t) (hD : IsUnit (D t)) (hchar : ∀ j : ℕ, IsUnit ((j + 1 : ℕ) : R))
    (htors : ∀ n : M, t • n = 0 → n = 0)
    (hconn : ∀ (r : R) (n : M), conn (r • n) = D r • n + r • conn n)
    {m : M} (h₀ : conn m = 0) (h₁ : ∃ n, m = t • n) : m = 0 := by
  have hI : Ideal.span {t} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  rw [← Submodule.mem_bot R, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M) _ hI,
    Submodule.mem_iInf]
  intro j
  obtain ⟨n, rfl⟩ := exists_pow_smul_of_horizontal hD hchar htors hconn h₀ h₁ j
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) j) trivial

/-- Evaluation at the point is injective on horizontal sections. -/
theorem horizontal_eq_of_sub_mem [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (ht : ¬ IsUnit t) (hD : IsUnit (D t)) (hchar : ∀ j : ℕ, IsUnit ((j + 1 : ℕ) : R))
    (htors : ∀ n : M, t • n = 0 → n = 0)
    (hconn : ∀ (r : R) (n : M), conn (r • n) = D r • n + r • conn n)
    {m m' : M} (h : conn m = 0) (h' : conn m' = 0) (hval : ∃ n, m - m' = t • n) : m = m' :=
  sub_eq_zero.1 (eq_zero_of_horizontal ht hD hchar htors hconn (by simp [h, h']) hval)

end Canon.LanglandsStatement.LocalSystems
