/-
The kink of a marked bundle.
-/
import Canon.Lemmas.LMOV.Congruence.ThetaHooks

/-!
# The congruences of the framing

On a bundle decorated by `z • X`, with `X` standing for `[n]` times the power sum, a full twist or
its inverse multiplies every trace functional by `ε ^ (n - 1)` up to a multiple of `e ^ 2`, the
multiple being the value of the functional at one element.

## Main results

* `LMOV.Congruence.IsPowerSumElt.exists_kink`, `LMOV.Congruence.IsPowerSumElt.exists_kink_inv`.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {s : Rˣ}

/-- An element `u` that acts under the functional `c ↦ tr (c X)` as the sign `w`, modulo `d`, acts
as `w` on `z • X` under every trace functional, up to `d` times the value at one element. -/
theorem exists_forall_trace_smul_eq_add {m : ℕ} {X u : Hk s (m + 1)} {w d z : R} (hw : w * w = 1)
    (h : ∀ c, (∀ g, c * g = g * c) →
      d ∣ stdTrace s (m + 1) (u * c * X) - w * stdTrace s (m + 1) (c * X)) :
    ∃ y, ∀ τ : Hk s (m + 1) →ₗ[R] R, (∀ a b, τ (a * b) = τ (b * a)) →
      w * τ (u * z • X) = τ (z • X) + d * τ y := by
  obtain ⟨y, hy⟩ := exists_forall_trace_eq_mul s d (z • (w • (u * X) - X)) fun c hc => by
    obtain ⟨r, hr⟩ := h c hc
    refine ⟨z * w * r, ?_⟩
    rw [mul_smul_comm, map_smul, mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc c u X, hc u]
    linear_combination z * w * hr + z * stdTrace s (m + 1) (c * X) * hw
  refine ⟨y, fun τ hτ => ?_⟩
  have h2 := hy τ hτ
  rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul] at h2
  rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linear_combination h2

variable [Algebra ℚ R] {K : Type*} [Field K] [CharZero K] {f : R →+* K}
  {ht : Admissible (Units.map (f : R →* K) (s ^ 2))} {n : ℕ} {ε : R} {X : Hk s n}

/-- **The kink.** The full twist on a decorated bundle, under every trace functional. -/
theorem IsPowerSumElt.exists_kink (hX : IsPowerSumElt s f ht n X) (hf : Function.Injective f)
    (hs : IsRootParam s n ε) :
    ∃ yf : Hk s n, ∀ τ : Hk s n →ₗ[R] R, (∀ a b, τ (a * b) = τ (b * a)) →
      ε ^ (n - 1) * τ ((bundleTwist s n : Hk s n) * skeinZ s • X) =
        τ (skeinZ s • X) + skeinE s n ^ 2 * τ yf := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hs.two_le; omega⟩
  exact exists_forall_trace_smul_eq_add (by rw [← mul_pow, hs.mul_self, one_pow])
    fun c hc => IsPowerSumElt.sq_dvd_twist_sub hf hs hX hc

/-- **The opposite kink.** The inverse full twist on a decorated bundle, under every trace
functional. -/
theorem IsPowerSumElt.exists_kink_inv (hX : IsPowerSumElt s f ht n X)
    (hf : Function.Injective f) (hs : IsRootParam s n ε) :
    ∃ yf' : Hk s n, ∀ τ : Hk s n →ₗ[R] R, (∀ a b, τ (a * b) = τ (b * a)) →
      ε ^ (n - 1) * τ (((bundleTwist s n)⁻¹ : (Hk s n)ˣ) * skeinZ s • X) =
        τ (skeinZ s • X) + skeinE s n ^ 2 * τ yf' := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hs.two_le; omega⟩
  exact exists_forall_trace_smul_eq_add (by rw [← mul_pow, hs.mul_self, one_pow])
    fun c hc => IsPowerSumElt.sq_dvd_twist_inv_sub hf hs hX hc

end LMOV.Congruence

end
