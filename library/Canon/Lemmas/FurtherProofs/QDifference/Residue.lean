import Canon.Lemmas.FurtherProofs.QDifference.Tower
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The norm of a solution of a linear recursion

The norms of a solution of a linear recursion over the ring `germs θ` are the norms of `θ ^ o n` for
a sequence `o` that is a quadratic polynomial, late on every residue class.  The solution is tame on
the residue class, and the exponential sequence that it approaches there has a constant norm: the
roots of the recursion lie in a finitely generated group, so a common power removes the roots of
unity from the quotients of their residues.

## Main definition

* `FurtherProofs.QDifference.principalUnits`: the units that are congruent to one.

## Main results

* `FurtherProofs.QDifference.exists_forall_norm_sub_lt_one`
* `FurtherProofs.QDifference.exists_forall_quadratic`
-/

open Filter Topology Finset

namespace FurtherProofs.QDifference

/-- The elements of finite order of a finitely generated commutative group have a common
exponent. -/
theorem exists_pow_eq_one_of_fg (Q : Type*) [CommGroup Q] [hQ : Group.FG Q] :
    ∃ N, 0 < N ∧ ∀ (q : Q) (k : ℕ), 0 < k → q ^ k = 1 → q ^ N = 1 := by
  have h1 : Module.Finite ℤ (Additive Q) := Module.Finite.iff_addGroup_fg.2 inferInstance
  have h2 : Finite (Submodule.torsion ℤ (Additive Q)) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  refine ⟨Nat.card (Submodule.torsion ℤ (Additive Q)), Nat.card_pos, fun q k hk h => ?_⟩
  have h3 : Additive.ofMul q ∈ Submodule.torsion ℤ (Additive Q) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hk.ne')⟩, ?_⟩
    change (k : ℤ) • Additive.ofMul q = 0
    rw [natCast_zsmul, ← ofMul_pow, h, ofMul_one]
  exact congrArg Subtype.val
    (card_nsmul_eq_zero' (x := (⟨_, h3⟩ : Submodule.torsion ℤ (Additive Q))))

section Units

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The units that are congruent to one. -/
def principalUnits (K : Type*) [NormedField K] [IsUltrametricDist K] : Subgroup Kˣ where
  carrier := {u | ‖(u : K) - 1‖ < 1}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    have h1 : ((u * v : Kˣ) : K) - 1 = ((u : K) - 1) * ((v : K) - 1) +
        (((u : K) - 1) + ((v : K) - 1)) := by
      push_cast
      ring
    rw [Set.mem_ofPred_eq, h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu hv)))
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hu hv.le
  inv_mem' := by
    intro u hu
    have h1 : ‖(u : K)‖ = 1 := by
      rw [← sub_add_cancel (u : K) 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_one]; exact hu.ne), norm_one, max_eq_right hu.le]
    have h2 : ((u⁻¹ : Kˣ) : K) - 1 = -((u : K)⁻¹ * ((u : K) - 1)) := by
      rw [Units.val_inv_eq_inv_val, mul_sub, inv_mul_cancel₀ u.ne_zero]
      ring
    rw [Set.mem_ofPred_eq, h2, norm_neg, norm_mul, norm_inv, h1, inv_one, one_mul]
    exact hu

/-- Membership in the group of units that are congruent to one. -/
theorem mem_principalUnits {u : Kˣ} : u ∈ principalUnits K ↔ ‖(u : K) - 1‖ < 1 := Iff.rfl

/-- The quotient of two units of norm one is congruent to one if and only if they are congruent. -/
theorem div_mem_principalUnits {u v : Kˣ} (hv : ‖(v : K)‖ = 1) :
    u / v ∈ principalUnits K ↔ ‖(u : K) - v‖ < 1 := by
  rw [mem_principalUnits, Units.val_div_eq_div_val, div_sub_one v.ne_zero, norm_div, hv, div_one]

/-- A finitely generated group `G` of units has a power `N` such that `N`-th powers of `G` with
congruent powers are congruent. -/
theorem exists_forall_norm_sub_lt_one {G : Subgroup Kˣ} (hG : G.FG) :
    ∃ N, 0 < N ∧ ∀ g ∈ G.map (powMonoidHom N : Kˣ →* Kˣ), ∀ h ∈ G.map (powMonoidHom N : Kˣ →* Kˣ),
      ‖(g : K)‖ = 1 → ‖(h : K)‖ = 1 → ∀ k, 0 < k → ‖(g : K) ^ k - (h : K) ^ k‖ < 1 →
        ‖(g : K) - h‖ < 1 := by
  have : Group.FG G := (Group.fg_iff_subgroup_fg G).2 hG
  obtain ⟨N, hN, h⟩ := exists_pow_eq_one_of_fg (G ⧸ (principalUnits K).subgroupOf G)
  refine ⟨N, hN, ?_⟩
  rintro - ⟨g, hg, rfl⟩ - ⟨g', hg', rfl⟩ h1 h2 k hk h3
  set u : G := ⟨g / g', div_mem hg hg'⟩ with hu
  have h4 : ∀ k, (u : G ⧸ (principalUnits K).subgroupOf G) ^ k = 1 ↔
      (g / g') ^ k ∈ principalUnits K := fun k => by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    rfl
  simp only [powMonoidHom_apply] at h1 h2 h3 ⊢
  rw [← div_mem_principalUnits h2, ← div_pow, ← h4]
  refine h u (N * k) (Nat.mul_pos hN hk) ((h4 _).2 ?_)
  have h5 : ‖((((g' ^ N) ^ k : Kˣ)) : K)‖ = 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow, h2, one_pow]
  rw [pow_mul, div_pow, div_pow, div_mem_principalUnits h5]
  exact_mod_cast h3

/-- An integer sequence whose second differences are eventually constant is eventually a quadratic
polynomial. -/
theorem exists_quadratic {o : ℕ → ℤ} {D : ℤ}
    (h : ∀ᶠ m in atTop, o (m + 2) - 2 * o (m + 1) + o m = D) :
    ∃ A B C : ℚ, ∀ᶠ m in atTop, (o m : ℚ) = A * m ^ 2 + B * m + C := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  have h1 : ∀ j, (o (k + j) : ℚ) = o k + j * (o (k + 1) - o k) + D * (j * (j - 1) / 2) ∧
      (o (k + j + 1) : ℚ) = o k + (j + 1) * (o (k + 1) - o k) + D * ((j + 1) * j / 2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      refine ⟨by rw [← add_assoc, ih.2]; push_cast; ring, ?_⟩
      have h2 : (o (k + j + 2) : ℚ) = D + 2 * o (k + j + 1) - o (k + j) := by
        exact_mod_cast (by linarith [hk (k + j) (by omega)] :
          o (k + j + 2) = D + 2 * o (k + j + 1) - o (k + j))
      rw [show k + (j + 1) + 1 = k + j + 2 by ring, h2, ih.1, ih.2]
      push_cast
      ring
  refine ⟨D / 2, o (k + 1) - o k - D * (k + 1 / 2),
    o k - k * (o (k + 1) - o k) + D * k * (k + 1) / 2, eventually_atTop.2 ⟨k, fun m hm => ?_⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [(h1 j).1]
  push_cast
  ring

end Units

/-- **The order of a solution of a linear recursion.**  Let the members of a solution of a linear
recursion over the ring `germs θ` have the norms of the powers `θ ^ o n`.  Then the sequence `o` is,
late on every residue class modulo some `N`, a quadratic polynomial, unless the solution is
eventually zero there; in the first case the solution is eventually nonzero there. -/
theorem exists_forall_quadratic {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] (hQ : ∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1)
    (hres : ∀ α : K, ‖α‖ ≤ 1 → ∃ γ, IsAlgebraic ℚ γ ∧ ‖α - γ‖ < 1) {θ : Kˣ} (hθ : ‖(θ : K)‖ < 1)
    {d : ℕ} {a : ℕ → ℕ → K} (ha : ∀ i ∈ range (d + 1), a i ∈ germs θ)
    (had : ¬ ∀ᶠ n in atTop, a d n = 0) {f : ℕ → K}
    (hf : ∀ᶠ n in atTop, ∑ i ∈ range (d + 1), a i n * f (n + i) = 0) {o : ℕ → ℤ}
    (ho : ∀ n, f n ≠ 0 → ‖f n‖ = ‖(θ : K)‖ ^ o n) :
    ∃ N, 0 < N ∧ ∀ r, (∀ᶠ m in atTop, f (r + N * m) = 0) ∨
      ∃ A B C : ℚ, ∀ᶠ m in atTop,
        f (r + N * m) ≠ 0 ∧ (o (r + N * m) : ℚ) = A * m ^ 2 + B * m + C := by
  obtain ⟨e, η, G, S, -, -, hG, hS, hfS⟩ := exists_isGood_mem d hθ ha had hf
  obtain ⟨N, hN, hGN⟩ := exists_forall_norm_sub_lt_one hG
  refine ⟨N, hN, fun r => (hS.tame f hfS N hN r).imp_right ?_⟩
  rintro ⟨x, τ, hτ, E, hE, hE0, hlim⟩
  obtain ⟨c, hc, hEc⟩ := hE.eventually_norm_eq hQ hres hGN hE0
  have h1 : ∀ᶠ m in atTop, ‖f (r + N * m)‖ = c * ‖growth (η ^ N ^ 2) τ x m‖ := by
    filter_upwards [hEc, (tendsto_zero_iff_norm_tendsto_zero.1 hlim).eventually_lt_const hc]
      with m h2 h3
    rw [← div_eq_iff (norm_ne_zero_iff.2 growth_ne_zero), ← norm_div,
      ← sub_add_cancel (_ / _) (E m), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [h2]; exact h3.ne), h2, max_eq_right h3.le]
  have hθ0 : ‖(θ : K)‖ ≠ 0 := norm_ne_zero_iff.2 θ.ne_zero
  have hne : ∀ᶠ m in atTop, f (r + N * m) ≠ 0 := by
    filter_upwards [h1] with m hm
    rw [← norm_ne_zero_iff, hm]
    exact mul_ne_zero hc.ne' (norm_ne_zero_iff.2 growth_ne_zero)
  have h2 : ∀ᶠ m in atTop, ‖(θ : K)‖ ^ o (r + N * m) = c * ‖growth (η ^ N ^ 2) τ x m‖ := by
    filter_upwards [h1, hne] with m hm hm0
    rw [← hm, ← ho _ hm0]
  have h3 : ∀ᶠ m in atTop, ‖(θ : K)‖ ^ (o (r + N * (m + 2)) - 2 * o (r + N * (m + 1)) +
      o (r + N * m)) = ‖(((η ^ N ^ 2) ^ (2 * x) : Kˣ) : K)‖ := by
    filter_upwards [h2, (tendsto_add_atTop_nat 1).eventually h2,
      (tendsto_add_atTop_nat 2).eventually h2] with m h4 h5 h6
    have h7 : growthRatio (η ^ N ^ 2) τ x (m + 1) =
        growthRatio (η ^ N ^ 2) τ x m * (((η ^ N ^ 2) ^ (2 * x) : Kˣ) : K) := by
      rw [growthRatio, growthRatio, ← Units.val_mul]
      congr 1
      rw [mul_right_comm, ← zpow_add]
      congr 2
      push_cast
      ring
    have h8 := norm_ne_zero_iff.2 (growth_ne_zero (θ := η ^ N ^ 2) (τ := τ) (x := x) (m := m))
    have h9 := norm_ne_zero_iff.2 (growthRatio_ne_zero (θ := η ^ N ^ 2) (τ := τ) (x := x) (m := m))
    rw [zpow_add₀ hθ0, zpow_sub₀ hθ0, mul_comm 2, zpow_mul, h4, h5, h6, growth_succ, growth_succ,
      h7, norm_mul, norm_mul, norm_mul, zpow_ofNat]
    field_simp
  obtain ⟨k, hk⟩ := eventually_atTop.1 h3
  obtain ⟨A, B, C, h⟩ := exists_quadratic (o := fun m => o (r + N * m))
    (D := o (r + N * (k + 2)) - 2 * o (r + N * (k + 1)) + o (r + N * k))
    (eventually_atTop.2 ⟨k, fun m hm => zpow_right_injective₀ (norm_pos_iff.2 θ.ne_zero) hθ.ne
      ((hk m hm).trans (hk k le_rfl).symm)⟩)
  exact ⟨A, B, C, hne.and h⟩

end FurtherProofs.QDifference
