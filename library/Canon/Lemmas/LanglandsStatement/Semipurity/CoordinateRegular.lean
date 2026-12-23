import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.LinearCombination

/-!
# Coordinates form a regular sequence

In a Noetherian algebra over a field of characteristic zero an element with derivative one under
some derivation is regular, so elements with dual derivations are regular modulo the preceding
ones.

## Main results

* `Semipurity.isSMulRegular_of_derivation_eq_one`: one element.
* `Semipurity.isSMulRegular_quotient_span`: a family with dual derivations.
-/

namespace Semipurity

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [IsNoetherianRing A]

/-- An element with derivative one is regular. -/
theorem isSMulRegular_of_derivation_eq_one (δ : Derivation k A A) {x : A} (hx : δ x = 1) :
    IsSMulRegular A x := by
  refine IsSMulRegular.of_right_eq_zero_of_smul fun b hb => ?_
  rw [smul_eq_mul] at hb
  suffices hdiv : ∀ (n : ℕ) (c : A), x ^ (n + 1) * c = 0 → ∃ d, x ^ n * c = x ^ (n + 1) * d by
    have hmem : b ∈ ⨅ i : ℕ, (Ideal.span {x} : Ideal A) ^ i • (⊤ : Submodule A A) := by
      refine Submodule.mem_iInf _ |>.2 fun i => ?_
      rw [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨c, rfl⟩ := ih
        obtain ⟨d, hd⟩ := hdiv i c (by rw [pow_succ', mul_assoc]; exact hb)
        exact ⟨d, hd⟩
    obtain ⟨⟨r, hr⟩, hrb⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (Ideal.span {x}) b).1 hmem
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 hr
    change x * s * b = b at hrb
    rw [← hrb]
    linear_combination s * hb
  intro n c hc
  have h := congrArg δ hc
  simp only [Derivation.leibniz, Derivation.leibniz_pow, hx, smul_eq_mul, map_zero,
    nsmul_eq_mul, add_tsub_cancel_right, mul_one] at h
  have hu : IsUnit ((n + 1 : ℕ) : A) := by
    have := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 n.succ_ne_zero :
      ((n + 1 : ℕ) : k) ≠ 0)).map (algebraMap k A)
    rwa [map_natCast] at this
  obtain ⟨u, hu⟩ := hu
  refine ⟨-(↑u⁻¹ * δ c), ?_⟩
  linear_combination (↑u⁻¹ : A) * h - x ^ n * c * Units.inv_mul u -
    (↑u⁻¹ : A) * x ^ n * c * hu.symm

variable {m : ℕ} {x : Fin m → A} (δ : Fin m → Derivation k A A) (hdual : ∀ i, δ i (x i) = 1)
  (hortho : Pairwise fun i j => δ i (x j) = 0)

include δ hdual hortho in
/-- Elements with dual derivations are regular modulo the preceding ones. -/
theorem isSMulRegular_quotient_span (j : Fin m) :
    IsSMulRegular (A ⧸ Ideal.span (x '' Set.Iio j)) (x j) := by
  let I := Ideal.span (x '' Set.Iio j)
  have hI : ∀ a ∈ I, δ j a ∈ I := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, hi, rfl⟩ := ha
      rw [hortho (ne_of_gt (Set.mem_Iio.1 hi))]
      exact zero_mem _
    | zero => simp
    | add a b _ _ ha hb => simpa using add_mem ha hb
    | smul a b hb' hb =>
      rw [smul_eq_mul, Derivation.leibniz]
      exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_right _ _ hb')
  let δ' : Derivation k (A ⧸ I) (A ⧸ I) :=
    Derivation.liftOfRightInverse (f := Ideal.Quotient.mkₐ k I)
      (Function.rightInverse_surjInv (Ideal.Quotient.mkₐ_surjective k I)) (d := δ j)
      fun a ha => by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
        exact hI a ha
  have h1 : δ' (Ideal.Quotient.mk I (x j)) = 1 :=
    (Derivation.liftOfRightInverse_apply _ _ (x j)).trans (by simp [hdual])
  have : IsNoetherianRing (A ⧸ I) :=
    isNoetherianRing_of_surjective A (A ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact fun a b h => isSMulRegular_of_derivation_eq_one δ' h1
    (a₁ := a) (a₂ := b) (by simpa [Algebra.smul_def] using h)

end Semipurity
