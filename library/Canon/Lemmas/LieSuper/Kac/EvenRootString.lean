/-
Strings of weights through an even root of a Cartan subspace of a metrized Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.EvenRoot

/-!
# Strings of weights along an even root

Let `α` be an even root of a Cartan subspace `H` of a finite-dimensional metrized Lie
superalgebra `g` with trivial centre over a field of characteristic zero, with coroot `h_α`.
The `sl₂`-triple of `α` acts on `g` and preserves the degree, so the weights of each degree
behave along `α` like the weights of a finite-dimensional representation of `sl₂`.

## Main statements

* `LieSuperalgebraB.IsCartanSubspace.exists_nat_apply_coroot_of_add`,
  `LieSuperalgebraB.IsCartanSubspace.exists_nat_apply_coroot_of_sub`: a weight `β` such that
  `β + α` (respectively `β - α`) is not a weight of the same degree takes a non-negative
  (respectively non-positive) integer value on `h_α`.
* `LieSuperalgebraB.IsCartanSubspace.exists_string`: the integers `k` such that `β + k α` is a
  weight of degree `j` form an interval `[-q, p]`, and `β(h_α) = q - p`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

namespace IsCartanSubspace

variable [CharZero K] [FiniteDimensional K L]

/-- The top of a string: if `β` is a weight of degree `j` and `β + α` is not, for an even root
`α`, then `β` takes a non-negative integer value on the coroot of `α`. -/
theorem exists_nat_apply_coroot_of_add (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) {β : Module.Dual K H} {j : ZMod 2}
    (hβ : g.weightSpace H β ⊓ g.part j ≠ ⊥) (htop : g.weightSpace H (β + α) ⊓ g.part j = ⊥) :
    ∃ n : ℕ, β (coroot B H α) = n := by
  obtain ⟨e, f, he, hf, hef, t⟩ := hH.exists_isSl2Triple h hz hα hev
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ
  have hev' : g.bracket e v ∈ g.weightSpace H (β + α) ⊓ g.part j :=
    ⟨add_comm α β ▸ g.bracket_mem_weightSpace hH.le_part_zero he.1 hv.1,
      by simpa using g.bracket_mem 0 j e v he.2 hv.2⟩
  rw [htop, Submodule.mem_bot] at hev'
  exact (⟨hv0, hv.1 (coroot B H α), hev'⟩ :
    t.HasPrimitiveVectorWith v (β (coroot B H α))).exists_nat

/-- The bottom of a string: if `β` is a weight of degree `j` and `β - α` is not, for an even
root `α`, then `β` takes a non-positive integer value on the coroot of `α`. -/
theorem exists_nat_apply_coroot_of_sub (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) {β : Module.Dual K H} {j : ZMod 2}
    (hβ : g.weightSpace H β ⊓ g.part j ≠ ⊥) (hbot : g.weightSpace H (β - α) ⊓ g.part j = ⊥) :
    ∃ n : ℕ, β (coroot B H α) = -(n : K) := by
  obtain ⟨e, f, he, hf, hef, t⟩ := hH.exists_isSl2Triple h hz hα hev
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ
  have hfv : g.bracket f v ∈ g.weightSpace H (β - α) ⊓ g.part j :=
    ⟨(neg_add_eq_sub α β) ▸ g.bracket_mem_weightSpace hH.le_part_zero hf.1 hv.1,
      by simpa using g.bracket_mem 0 j f v hf.2 hv.2⟩
  rw [hbot, Submodule.mem_bot] at hfv
  obtain ⟨n, hn⟩ := (⟨hv0, by rw [neg_lie, Module.End.lie_apply, hv.1 (coroot B H α), neg_smul],
    hfv⟩ : t.symm.HasPrimitiveVectorWith v (-β (coroot B H α))).exists_nat
  exact ⟨n, by rw [← hn, neg_neg]⟩

/-- Going down a string: if a weight `β` of degree `j` takes the value `b ≥ 0` on the coroot of
an even root `α`, then `β - k α` is a weight of degree `j` for `k ≤ b`. -/
theorem weightSpace_sub_nsmul_inf_part_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) {β : Module.Dual K H} {j : ZMod 2}
    (hβ : g.weightSpace H β ⊓ g.part j ≠ ⊥) {b : ℕ} (hb : β (coroot B H α) = b) {k : ℕ}
    (hk : k ≤ b) : g.weightSpace H (β - k • α) ⊓ g.part j ≠ ⊥ := by
  obtain ⟨e, f, he, hf, hef, t⟩ := hH.exists_isSl2Triple h hz hα hev
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ
  have h1 : (g.bracket f ^ b) v ≠ 0 :=
    t.pow_toEnd_f_ne_zero_of_lie_h hv0 (hb ▸ hv.1 (coroot B H α))
  refine (Submodule.ne_bot_iff _).mpr ⟨(g.bracket f ^ k) v,
    ⟨?_, g.pow_bracket_mem_part hf.2 hv.2 k⟩, fun h0 => h1 ?_⟩
  · have h2 := g.pow_bracket_mem_weightSpace hH.le_part_zero hf.1 hv.1 k
    rwa [smul_neg, ← sub_eq_add_neg] at h2
  · rw [← Nat.sub_add_cancel hk, pow_add, Module.End.mul_apply, h0, map_zero]

/-- Going up a string: if a weight `β` of degree `j` takes the value `-b ≤ 0` on the coroot of
an even root `α`, then `β + k α` is a weight of degree `j` for `k ≤ b`. -/
theorem weightSpace_add_nsmul_inf_part_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) {β : Module.Dual K H} {j : ZMod 2}
    (hβ : g.weightSpace H β ⊓ g.part j ≠ ⊥) {b : ℕ} (hb : β (coroot B H α) = -(b : K)) {k : ℕ}
    (hk : k ≤ b) : g.weightSpace H (β + k • α) ⊓ g.part j ≠ ⊥ := by
  obtain ⟨e, f, he, hf, hef, t⟩ := hH.exists_isSl2Triple h hz hα hev
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ
  have h1 : (g.bracket e ^ b) v ≠ 0 :=
    t.pow_toEnd_e_ne_zero_of_lie_h hv0 (hb ▸ hv.1 (coroot B H α))
  refine (Submodule.ne_bot_iff _).mpr ⟨(g.bracket e ^ k) v,
    ⟨g.pow_bracket_mem_weightSpace hH.le_part_zero he.1 hv.1 k,
      g.pow_bracket_mem_part he.2 hv.2 k⟩, fun h0 => h1 ?_⟩
  rw [← Nat.sub_add_cancel hk, pow_add, Module.End.mul_apply, h0, map_zero]

/-- The string of weights of degree `j` through a weight `β` along an even root `α`: the
integers `k` for which `β + k α` is a weight of degree `j` form an interval `[-q, p]`, and
`β(h_α) = q - p`. -/
theorem exists_string (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {α : Module.Dual K H} (hα : α ≠ 0)
    (hev : g.weightSpace H α ⊓ g.part 0 ≠ ⊥) {β : Module.Dual K H} {j : ZMod 2}
    (hβ : g.weightSpace H β ⊓ g.part j ≠ ⊥) :
    ∃ p q : ℕ, (∀ k : ℤ, g.weightSpace H (β + k • α) ⊓ g.part j ≠ ⊥ ↔ -(q : ℤ) ≤ k ∧ k ≤ p) ∧
      β (coroot B H α) = (q : K) - p := by
  have h2 : α (coroot B H α) = 2 := apply_coroot_self (hH.weightForm_self_ne_zero h hz hα hev)
  obtain ⟨x, hx⟩ : ∃ x : H, α x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hα (LinearMap.ext hcon)
  have hinj : Function.Injective fun k : ℤ => β + k • α := by
    intro k l hkl
    have h1 := LinearMap.congr_fun (add_left_cancel hkl) x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, zsmul_eq_mul, zsmul_eq_mul] at h1
    exact Int.cast_injective (mul_right_cancel₀ hx h1)
  have hfin : {k : ℤ | g.weightSpace H (β + k • α) ⊓ g.part j ≠ ⊥}.Finite :=
    ((finite_setOf_weightSpace_ne_bot g H).preimage hinj.injOn).subset
      fun k hk h1 => hk (by rw [h1, bot_inf_eq])
  have h0 : g.weightSpace H (β + (0 : ℤ) • α) ⊓ g.part j ≠ ⊥ := by rwa [zero_smul, add_zero]
  have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr h0⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = hfin.toFinset.max' hne := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℤ, Q = hfin.toFinset.min' hne := ⟨_, rfl⟩
  have hP : g.weightSpace H (β + P • α) ⊓ g.part j ≠ ⊥ :=
    hfin.mem_toFinset.mp (hPdef ▸ Finset.max'_mem _ hne)
  have hQ : g.weightSpace H (β + Q • α) ⊓ g.part j ≠ ⊥ :=
    hfin.mem_toFinset.mp (hQdef ▸ Finset.min'_mem _ hne)
  have hPmax : ∀ k : ℤ, g.weightSpace H (β + k • α) ⊓ g.part j ≠ ⊥ → k ≤ P := fun k hk =>
    hPdef ▸ Finset.le_max' _ k (hfin.mem_toFinset.mpr hk)
  have hQmin : ∀ k : ℤ, g.weightSpace H (β + k • α) ⊓ g.part j ≠ ⊥ → Q ≤ k := fun k hk =>
    hQdef ▸ Finset.min'_le _ k (hfin.mem_toFinset.mpr hk)
  have htop : g.weightSpace H (β + P • α + α) ⊓ g.part j = ⊥ := by
    by_contra h1
    have h3 := hPmax (P + 1) (by rwa [add_smul, one_smul, ← add_assoc])
    omega
  have hbot : g.weightSpace H (β + Q • α - α) ⊓ g.part j = ⊥ := by
    by_contra h1
    have h3 := hQmin (Q - 1) (by rwa [sub_smul, one_smul, ← add_sub_assoc])
    omega
  obtain ⟨n, hn⟩ := hH.exists_nat_apply_coroot_of_add h hz hα hev hP htop
  obtain ⟨n', hn'⟩ := hH.exists_nat_apply_coroot_of_sub h hz hα hev hQ hbot
  have hdown : ∀ k : ℕ, k ≤ n → g.weightSpace H (β + (P - (k : ℤ)) • α) ⊓ g.part j ≠ ⊥ :=
    fun k hk => by
      have h3 := hH.weightSpace_sub_nsmul_inf_part_ne_bot h hz hα hev hP hn hk
      rwa [sub_smul, natCast_zsmul, ← add_sub_assoc]
  have hup : ∀ k : ℕ, k ≤ n' → g.weightSpace H (β + (Q + (k : ℤ)) • α) ⊓ g.part j ≠ ⊥ :=
    fun k hk => by
      have h3 := hH.weightSpace_add_nsmul_inf_part_ne_bot h hz hα hev hQ hn' hk
      rwa [add_smul, natCast_zsmul, ← add_assoc]
  have h4 : (n : ℤ) ≤ P - Q := by
    have h3 := hQmin _ (hdown n le_rfl)
    omega
  have h5 : (n' : ℤ) ≤ P - Q := by
    have h3 := hPmax _ (hup n' le_rfl)
    omega
  rw [LinearMap.add_apply, LinearMap.smul_apply, h2, zsmul_eq_mul] at hn hn'
  have h6 : (n : ℤ) + n' = 2 * (P - Q) := by
    have h7 : (((n : ℤ) + n' : ℤ) : K) = ((2 * (P - Q) : ℤ) : K) := by
      push_cast
      linear_combination hn' - hn
    exact Int.cast_injective h7
  have h8 : (n : ℤ) = P - Q := by omega
  have hP0 : 0 ≤ P := hPmax 0 h0
  have hQ0 : Q ≤ 0 := hQmin 0 h0
  refine ⟨P.toNat, (-Q).toNat, fun k => ⟨fun hk => ?_, fun hk => ?_⟩, ?_⟩
  · have h9 := hPmax k hk
    have h10 := hQmin k hk
    omega
  · have h9 := hdown (P - k).toNat (by omega)
    rwa [show P - ((P - k).toNat : ℤ) = k by omega] at h9
  · have h10 : ((P.toNat : ℕ) : K) = ((P : ℤ) : K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hP0]
    have h11 : (((-Q).toNat : ℕ) : K) = -((Q : ℤ) : K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
    have h12 : ((n : ℤ) : K) = ((P - Q : ℤ) : K) := by rw [h8]
    push_cast at h12
    rw [h10, h11]
    linear_combination hn + h12

end IsCartanSubspace

end LieSuperalgebraB
