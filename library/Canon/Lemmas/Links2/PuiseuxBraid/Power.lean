import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.Links2.ClosedGeometricBraid.Word

/-!
# Closed braids that turn several times

* `Published2.ClosedGeometricBraid.Represents.comp_zpow`: running through a closed braid `k` times
  gives the `k`-th power of the braid.
* `Published2.ClosedGeometricBraid.represents_mul_exp`: the points `± c exp (i k θ / 2)` give the
  `k`-th power of the generator of the braid group on two strands.
-/

open Function
open scoped unitInterval

namespace Published2.ClosedGeometricBraid

variable {n : ℕ} {Y : Fin n → ℝ → ℂ} {β : Braid.BraidGroup n}

/-- Running through a closed braid `k` times gives the `k`-th power of the braid. -/
theorem Represents.comp_zpow (h : Represents Y β) (k : ℤ) :
    Represents (fun a θ ↦ Y a (k * θ)) (β ^ k) := by
  obtain ⟨e, γ, he, hr, hγ⟩ := h
  refine ⟨e, γ.comp ⟨fun u : Circle ↦ u ^ k, continuous_zpow k⟩, he, ?_, fun θ ↦ ?_⟩
  · rw [map_zpow, MulOpposite.unop_zpow]
    exact FundamentalGroup.representsLoop_zpow hr k
  · obtain ⟨h, h'⟩ := hγ (k * θ)
    exact ⟨h, (congrArg γ (by rw [← zsmul_eq_mul, Circle.exp_zsmul]; rfl)).trans h'⟩

/-- A change of scale does not change the braid. -/
theorem Represents.mul_of_pos (hc : ∀ a, Continuous (Y a)) {π : Equiv.Perm (Fin n)}
    (hπ : ∀ a θ, Y a (θ + 2 * Real.pi) = Y (π a) θ) {c : ℝ} (h0 : 0 < c) (h : Represents Y β) :
    Represents (fun a θ ↦ c * Y a θ) β := by
  have hinj : ∀ θ, Injective fun a ↦ Y a θ := fun θ ↦ by
    obtain ⟨_, _, _, _, h⟩ := h
    exact (h θ).1
  have hu (u : I) : (0 : ℝ) < (1 - u) * 1 + u * c :=
    convex_Ioi (0 : ℝ) (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 h0) (sub_nonneg.2 u.2.2) u.2.1
      (sub_add_cancel _ _)
  have key := Represents.of_deformation (π := π) (β := β)
    (Y := fun u a θ ↦ (((1 - u) * 1 + u * c : ℝ) : ℂ) * Y a θ) (fun a ↦ ?_) (fun u θ a b hab ↦ ?_)
    (fun u a θ ↦ by rw [hπ]) (by simpa using h)
  · simpa using! key
  · have := hc a
    fun_prop
  · exact hinj θ (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hu u).ne') hab)

/-- The points `± c exp (i k θ / 2)` give the `k`-th power of the generator. -/
theorem represents_mul_exp (k : ℤ) {c : ℝ} (hc : 0 < c) :
    Represents (fun (a : Fin 2) θ ↦ (-1) ^ (a : ℕ) * (c * Complex.exp (k * θ / 2 * Complex.I)))
      (Braid.BraidGroup.σ 0 ^ k) := by
  obtain ⟨e, he, -⟩ := exists_isHalfTwistIso 2
  obtain ⟨γ, hr, hγ⟩ := exists_squareRoot_curve
  have h1 : Represents (fun (a : Fin 2) θ ↦ (if a = 0 then -1 else 1) * Complex.exp (θ / 2 * Complex.I))
      (Braid.BraidGroup.σ 0) := ⟨e, γ, he, by rwa [he 0], hγ⟩
  have h2 := ((h1.comp_zpow k).comp_equiv (Equiv.swap 0 1)).mul_of_pos (fun a ↦ by fun_prop)
    (π := if Even k then 1 else Equiv.swap 0 1) (fun a θ ↦ ?_) hc
  · convert h2 using 3 with a θ
    fin_cases a <;> simp
  · have h3 : Complex.exp ((k * (θ + 2 * Real.pi) : ℝ) / 2 * Complex.I) =
        Complex.exp ((k * θ : ℝ) / 2 * Complex.I) * if Even k then 1 else -1 := by
      rw [show ((k * (θ + 2 * Real.pi) : ℝ) / 2 * Complex.I : ℂ) =
        (k * θ : ℝ) / 2 * Complex.I + k * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rcases Int.even_or_odd k with h | h
      · rw [h.neg_one_zpow, if_pos h]
      · rw [h.neg_one_zpow, if_neg (Int.not_even_iff_odd.2 h)]
    rw [h3]
    by_cases h : Even k
    · rw [if_pos h, if_pos h, mul_one, Equiv.Perm.one_apply]
    · rw [if_neg h, if_neg h]
      fin_cases a <;> simp

end Published2.ClosedGeometricBraid
