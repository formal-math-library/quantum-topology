/-
The Taylor expansion at `1` of an element of the Habiro ring and its values at roots of unity.
-/
import Canon.Lemmas.HabiroRing.AdicValue
import Canon.Lemmas.HabiroRing.Basic

/-!
# The Taylor expansion at `1` and evaluation at roots of unity

For an element `J` of the Habiro ring and a root of unity `ζ`, the power series `ι_1(J)` in
`q - 1` has the value `ev_ζ(J)` at `q = ζ`, in the sense of
`Canon.Lemmas.HabiroRing.AdicValue`: the two ways around the square

  Habiro ring --ι_1--> ℤ[[q - 1]]
      | ev_ζ               | ev_ζ
    ℤ[ζ] ------------> lim ℤ[ζ]/((ζ - 1) ^ n)

agree. This is the square in the proof of Theorem 12.6 of Habiro's paper on the unified
invariant; no assumption on the order of `ζ` is needed for it.
-/

namespace HabiroRingB

open Polynomial

/-- The square `ev_ζ ∘ ι_1 = i ∘ ev_ζ` in elementary form: for an element `J` of the Habiro ring
and an element `ζ` of finite order of a commutative ring, the value `ev_ζ(J)` differs from the
`n`-th partial sum of the Taylor series `ι_1(J)` at `q - 1 = ζ - 1` by a multiple of
`(ζ - 1) ^ n` in `ℤ[ζ]`, for every `n`. -/
theorem eval_sub_sum_taylor_one {A : Type*} [CommRing A] {ζ : A} (hζ : IsOfFinOrder ζ)
    (J : HabiroRingB) (n : ℕ) :
    ∃ c ∈ Algebra.adjoin ℤ {ζ},
      eval ζ hζ J - ∑ k ∈ Finset.range n,
        ((PowerSeries.coeff k (taylor (1 : ℤ) IsOfFinOrder.one J) : ℤ) : A) * (ζ - 1) ^ k =
        (ζ - 1) ^ n * c := by
  obtain ⟨P, hP⟩ := exists_proj_eq_mk J (max (orderOf ζ) n)
  obtain ⟨c, hc, h⟩ := CyclotomicAdic.aeval_sub_sum_taylor_one P ζ n
  refine ⟨c, hc, ?_⟩
  rw [eval_eq_aeval hζ (le_max_left _ _) hP, ← h]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : (k + 1) * orderOf (1 : ℤ) ≤ max (orderOf ζ) n := by
    rw [orderOf_one, mul_one]
    exact le_trans (Finset.mem_range.mp hk) (le_max_right _ _)
  rw [coeff_taylor_eq IsOfFinOrder.one hk' hP]
  simp

end HabiroRingB
