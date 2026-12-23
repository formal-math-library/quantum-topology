/-
Twists and shears of the torus and the monodromy of a necklace: the versions of the proofs and the
official ones.
-/
import Canon.Lemmas.TorusBundle.LevelTwist
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Published2.TorusBundle.CyclicPlumbing
import Canon.Published2.TorusBundle.Shear
import Canon.Published2.TorusTwist
import Mathlib.NumberTheory.Modular

/-!
# Twists of the torus and the monodromy of a necklace

The Dehn twists of the torus that the proofs use are the official ones.  The shear of the torus at
the time `τ` along the ring of number `k`, taken to the power `e`, is an official shear, after the
two factors have been exchanged for even `k`, unless `τ = 1 / 2` and `e` is no multiple of `4`; then
it is not continuous.  At the time `1` it is the `e`-fold Dehn twist.  The monodromy of the necklace
with `2 m` rings is the official monodromy of a cyclic plumbing with `2 m` vertices whose edges have
alternating signs, conjugated by the generator `S` of the modular group.

## Main results

* `Published2.Links.TorusBundle.torusTwist_eq_twist`
* `Published2.Links.TorusBundle.exists_shear_iff`, `Published2.Links.TorusBundle.shear_one_eq`
* `Published2.Links.TorusBundle.monodromy_eq`
-/

open Set Filter Topology
open scoped MatrixGroups

namespace Published2.Links.TorusBundle

open Canon.TorusNecklace (chord twist)

/-- The Dehn twists of the torus in the sense of the proofs are the official ones, for all numbers
of turns. -/
theorem torusTwist_eq_twist (n : ℤ) : Canon.torusTwist n = TorusTwist.twist n :=
  rfl

/-- The map of the torus that exchanges the factors for even `k` and is the identity for odd `k`. -/
def exchange (k : ℤ) (p : Circle × Circle) : Circle × Circle := if Even k then p.swap else p

theorem exchange_exchange (k : ℤ) (p : Circle × Circle) : exchange k (exchange k p) = p := by
  unfold exchange
  split_ifs <;> rfl

/-- The shear of the torus in the sense of the proofs in terms of its profile: after the factors
have been exchanged for even `k` it multiplies the first coordinate by a power of the twist of the
second one. -/
theorem shear_eq_exchange (k e : ℤ) (τ : ℝ) (p : Circle × Circle) :
    Canon.TorusNecklace.shear k e τ p =
      exchange k ((exchange k p).1 * twist (exchange k p).2 τ ^ e, (exchange k p).2) := by
  unfold Canon.TorusNecklace.shear Canon.TorusNecklace.point Canon.TorusNecklace.cross
    Canon.TorusNecklace.along exchange
  split_ifs <;> rfl

theorem chord_ne_zero {τ : ℝ} (hτ : τ ≠ 1 / 2) (c : Circle) : chord c τ ≠ 0 := by
  intro e
  have e1 : ((τ - 1 : ℝ) : ℂ) = (τ : ℂ) * c := by
    rw [chord] at e
    push_cast at e ⊢
    linear_combination -e
  have hn := congrArg norm e1
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_eq_abs] at hn
  rcases hn with hn | hn
  · linarith
  · exact hτ (by linarith)

/-- Halfway the twist of the point with the angle `θ` has the angle `θ / 2`. -/
theorem twist_exp_half {θ : ℝ} (h0 : -Real.pi < θ) (h1 : θ < Real.pi) :
    twist (Circle.exp θ) (1 / 2) = Circle.exp (θ / 2) := by
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : chord (Circle.exp θ) (1 / 2) = (Real.cos (θ / 2) : ℂ) *
      (Complex.cos ((θ / 2 : ℝ) : ℂ) + Complex.sin ((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    have h : (θ : ℂ) = 2 * ((θ / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [chord, Circle.coe_exp, h, Complex.exp_mul_I, Complex.cos_two_mul, Complex.sin_two_mul,
      Complex.ofReal_cos]
    push_cast
    ring
  rw [twist, e, Complex.arg_mul_cos_add_sin_mul_I hc ⟨by linarith, by linarith⟩]

/-- Halfway the twist of the point with the angle `π` is not turned. -/
theorem twist_exp_pi : twist (Circle.exp Real.pi) (1 / 2) = 1 := by
  have e : chord (Circle.exp Real.pi) (1 / 2) = 0 := by
    rw [chord, Circle.coe_exp, Complex.exp_pi_mul_I]
    push_cast
    ring
  rw [twist, e, Complex.arg_zero, Circle.exp_zero]

/-- The shear of the torus in the sense of the proofs is an official shear, with the factors
exchanged for even `k`, exactly when `τ ≠ 1 / 2` or `e` is a multiple of `4`. -/
theorem exists_shear_iff (k e : ℤ) (τ : ℝ) :
    (∃ σ : C(Circle, Circle), ∀ p, Canon.TorusNecklace.shear k e τ p =
      exchange k (Published2.TorusBundle.shear σ (exchange k p))) ↔ τ ≠ 1 / 2 ∨ 4 ∣ e := by
  constructor
  · rintro ⟨σ, hσ⟩
    by_contra! h
    obtain ⟨rfl, he⟩ := h
    have key (c : Circle) : σ c = twist c (1 / 2) ^ e := by
      have h := congrArg (fun q => (exchange k q).1) (hσ (exchange k (1, c)))
      simp only [shear_eq_exchange, exchange_exchange, one_mul] at h
      exact (h.trans (one_mul _)).symm
    have h1 : Tendsto (fun θ : ℝ => σ (Circle.exp θ)) (𝓝[<] Real.pi) (𝓝 (σ (Circle.exp Real.pi))) :=
      ((σ.continuous.comp Circle.exp.continuous).tendsto _).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun θ : ℝ => σ (Circle.exp θ)) (𝓝[<] Real.pi)
        (𝓝 (Circle.exp (Real.pi / 2) ^ e)) := by
      have h3 : Continuous fun θ : ℝ => Circle.exp (θ / 2) ^ e :=
        (Circle.exp.continuous.comp (by fun_prop)).zpow e
      refine ((h3.tendsto Real.pi).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show -Real.pi < Real.pi by linarith [Real.pi_pos])] with θ hθ
      rw [key, twist_exp_half hθ.1 hθ.2]
    have h4 := tendsto_nhds_unique h2 h1
    rw [key, twist_exp_pi, one_zpow, ← Circle.exp_intCast_mul] at h4
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h4
    refine he ⟨n, ?_⟩
    have h5 : (e : ℝ) = 4 * n := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
    exact_mod_cast h5
  · intro h
    suffices hc : Continuous fun c : Circle => twist c τ ^ e from
      ⟨⟨_, hc⟩, fun p => shear_eq_exchange k e τ p⟩
    by_cases hτ : τ = 1 / 2
    · obtain ⟨n, rfl⟩ := h.resolve_left (not_not.2 hτ)
      subst hτ
      refine (continuous_zpow (2 * n)).congr fun c => ?_
      obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioc (-Real.pi) Real.pi, Circle.exp θ = c :=
        ⟨Complex.arg c, Complex.arg_mem_Ioc _, Circle.exp_arg c⟩
      rcases hθ.2.lt_or_eq with h1 | rfl
      · rw [twist_exp_half hθ.1 h1, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul]
        congr 1
        push_cast
        ring
      · rw [twist_exp_pi, one_zpow, ← Circle.exp_intCast_mul]
        exact Circle.exp_eq_one.2 ⟨n, by push_cast; ring⟩
    · have h1 : Continuous fun c : Circle => twist c τ :=
        continuousOn_univ.1 ((Canon.TorusNecklace.continuousOn_twist.comp
          (Continuous.prodMk_left τ).continuousOn) fun c _ => chord_ne_zero hτ c)
      exact h1.zpow e

/-- At the time `1` the shear of the torus in the sense of the proofs is the official `e`-fold Dehn
twist, with the factors exchanged for even `k`. -/
theorem shear_one_eq (k e : ℤ) (p : Circle × Circle) :
    Canon.TorusNecklace.shear k e 1 p = exchange k (TorusTwist.twist e (exchange k p)) := by
  rw [shear_eq_exchange, Canon.TorusNecklace.twist_one, mul_comm]
  rfl

/-- The monodromy of a necklace with `2 m` rings in the sense of the proofs is the official
monodromy of the cyclic plumbing whose `i`-th vertex has the Euler number `-e i` for even `i` and `e
i` for odd `i` and whose edges have alternating signs, conjugated by the generator `S` of the
modular group. -/
theorem monodromy_eq (m : ℕ) (e : ℤ → ℤ) :
    Canon.TorusNecklace.monodromy m e = ModularGroup.S *
      Published2.TorusBundle.cyclicPlumbingMonodromy
        ((List.range (2 * m)).map fun i : ℕ => ((-1) ^ i, (-1) ^ (i + 1) * e i)) *
      ModularGroup.S⁻¹ := by
  have happ (c d : List (ℤˣ × ℤ)) : Published2.TorusBundle.cyclicPlumbingMonodromy (c ++ d) =
      Published2.TorusBundle.cyclicPlumbingMonodromy c *
        Published2.TorusBundle.cyclicPlumbingMonodromy d :=
    Subtype.ext ((congrArg List.prod List.map_append).trans List.prod_append)
  rw [Canon.TorusNecklace.monodromy, eq_mul_inv_iff_mul_eq]
  induction m with
  | zero => exact (one_mul _).trans (mul_one _).symm
  | succ m ih =>
    rw [mul_add, mul_one, Canon.TorusNecklace.partialWord_succ,
      Canon.TorusNecklace.partialWord_succ, List.range_succ, List.range_succ, List.map_append,
      List.map_append, List.append_assoc, happ,
      ← mul_assoc, ← ih, mul_assoc, mul_assoc, mul_assoc]
    congr 1
    have h0 (x : ℤ) : (Canon.TorusNecklace.shearMatrix (2 * m : ℕ) x : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; x, 1] := congrArg Subtype.val (if_pos (by simp))
    have h1 (x : ℤ) : (Canon.TorusNecklace.shearMatrix (2 * m + 1 : ℕ) x :
        Matrix (Fin 2) (Fin 2) ℤ) = !![1, x; 0, 1] :=
      congrArg Subtype.val (if_neg (by simp [parity_simps]))
    refine Subtype.ext ?_
    simp only [Matrix.SpecialLinearGroup.coe_mul, h0, h1, ModularGroup.coe_S]
    simp [Published2.TorusBundle.cyclicPlumbingMonodromy, pow_succ]

end Published2.Links.TorusBundle
