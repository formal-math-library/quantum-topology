/-
Non-vanishing of the brackets of root vectors of a Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.EvenRoot

/-!
# Brackets of root vectors do not vanish

Let `H` be a Cartan subspace of a finite-dimensional Lie superalgebra `g` with trivial centre
over a field of characteristic zero, and let `B` be a form that metrizes `g`.

## Main statements

* `LieSuperalgebraB.IsCartanSubspace.bracket_ne_zero_of_mem_part_zero`: a non-zero even root
  vector of a root `a` does not kill a weight line of weight `b` when `a + b` is a weight.
* `LieSuperalgebraB.IsCartanSubspace.bracket_ne_zero_of_mem_weightSpace`: when the weight spaces
  of the non-zero weights are lines, the bracket of two root vectors of roots `a`, `b` does not
  vanish if `a + b` is a root and one of the weight spaces of `a`, `b`, `a + b` is even.
* `LieSuperalgebraB.IsCartanSubspace.bracket_ne_zero_of_weightSpace_add_ne_bot`: the same when
  the weight spaces are homogeneous and the sum of two odd roots is never an odd root.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSuperalgebraB

namespace IsCartanSubspace

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {H : Submodule K L}

/-- A non-zero even root vector `e` of a root `a` does not kill a weight line `K v` of weight
`b` when `a + b` is a weight. -/
theorem bracket_ne_zero_of_mem_part_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0) {a b : Module.Dual K H} (ha : a ≠ 0) {e v : L}
    (he : e ∈ g.weightSpace H a) (he0 : e ∈ g.part 0) (hne : e ≠ 0)
    (hv : v ∈ g.weightSpace H b) (hv0 : v ≠ 0)
    (hb : ∀ w ∈ g.weightSpace H b, ∃ c : K, w = c • v)
    (hab : g.weightSpace H (a + b) ≠ ⊥) : g.bracket e v ≠ 0 := by
  intro hev
  have hev' : g.weightSpace H a ⊓ g.part 0 ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨e, ⟨he, he0⟩, hne⟩
  obtain ⟨e', f, he', hf, hef, t⟩ := hH.exists_isSl2Triple h hz ha hev'
  have h2 : a (coroot B H a) = 2 := apply_coroot_self (hH.weightForm_self_ne_zero h hz ha hev')
  -- `e` is a non-zero multiple of `e'`, so `e'` kills `v`
  have hee' := hH.eq_smul_of_bracket_eq_coroot h hz ha hev' he'.1 hf hef t he
  have he'v : g.bracket e' v = 0 := by
    rw [hee', map_smul, LinearMap.smul_apply] at hev
    refine (smul_eq_zero.mp hev).resolve_left fun h0 => hne ?_
    rw [hee', h0, zero_smul]
  -- `v` is a primitive vector
  have Pv : t.HasPrimitiveVectorWith v (b (coroot B H a)) :=
    ⟨hv0, hv (coroot B H a), he'v⟩
  obtain ⟨n, hn⟩ := Pv.exists_nat
  -- the top of the string through a vector of weight `a + b`
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hab
  obtain ⟨p, P⟩ := t.exists_hasPrimitiveVectorWith_of_lie_h hw0 (hw (coroot B H a))
  have hμ : (a + b) (coroot B H a) + 2 * (p : K) = ((n + 2 + 2 * p : ℕ) : K) := by
    rw [LinearMap.add_apply, h2, hn]
    push_cast
    ring
  have hwp := g.pow_bracket_mem_weightSpace hH.le_part_zero he'.1 hw p
  have hmem : (g.bracket f ^ (p + 1)) ((g.bracket e' ^ p) w) ∈ g.weightSpace H b := by
    have h1 := g.pow_bracket_mem_weightSpace hH.le_part_zero hf.1 hwp (p + 1)
    have h3 : a + b + p • a + (p + 1) • -a = b := by
      rw [succ_nsmul, smul_neg]
      abel
    rwa [h3] at h1
  obtain ⟨c, hc⟩ := hb _ hmem
  have hne0 := P.pow_toEnd_f_ne_zero_of_eq_nat hμ (i := p) (by omega)
  have h4 := P.lie_e_pow_succ_toEnd_f p
  change g.bracket e' ((g.bracket f ^ (p + 1)) ((g.bracket e' ^ p) w)) = _ at h4
  rw [hc, map_smul, he'v, smul_zero] at h4
  have h5 := (smul_eq_zero.mp h4.symm).resolve_right hne0
  rw [hμ] at h5
  have h6 : ((p : K) + 1) * ((n + 2 + p : ℕ) : K) = 0 := by
    rw [← h5]
    push_cast
    ring
  rcases mul_eq_zero.mp h6 with h7 | h7
  · exact Nat.cast_add_one_ne_zero p h7
  · exact (Nat.cast_ne_zero.mpr (by omega)) h7

/-- **Non-vanishing of brackets of root vectors.**  Let the weight spaces of the non-zero
weights be lines.  If `a`, `b` and `a + b` are non-zero weights and one of the three weight
spaces is even, then the bracket of a non-zero vector of weight `a` with a non-zero vector of
weight `b` is not zero. -/
theorem bracket_ne_zero_of_mem_weightSpace (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    {a b : Module.Dual K H} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hroot : g.weightSpace H (a + b) ≠ ⊥)
    (hpar : g.weightSpace H a ≤ g.part 0 ∨ g.weightSpace H b ≤ g.part 0 ∨
      g.weightSpace H (a + b) ≤ g.part 0)
    {x y : L} (hx : x ∈ g.weightSpace H a) (hx0 : x ≠ 0) (hy : y ∈ g.weightSpace H b)
    (hy0 : y ≠ 0) : g.bracket x y ≠ 0 := by
  rcases hpar with hpa | hpb | hpc
  · exact hH.bracket_ne_zero_of_mem_part_zero h hz ha hx (hpa hx) hx0 hy hy0
      (hone b hb y hy hy0) hroot
  · rw [add_comm] at hroot
    have h1 := hH.bracket_ne_zero_of_mem_part_zero h hz hb hy (hpb hy) hy0 hx hx0
      (hone a ha x hx hx0) hroot
    rw [g.bracket_eq_neg_of_mem_part_zero (hpb hy)] at h1
    exact fun h0 => h1 (by rw [h0, neg_zero])
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hroot
    obtain ⟨z, hz', hz0, hwz⟩ := hH.exists_form_ne_zero_of_mem_part h hw (hpc hw) hw0
    have hzne : z ≠ 0 := fun h0 => hwz (by rw [h0, map_zero])
    -- a non-zero vector of weight `-a`
    obtain ⟨x', hx', hxx'⟩ := hH.exists_form_ne_zero h hx hx0
    have hx'0 : x' ≠ 0 := fun h0 => hxx' (by rw [h0, map_zero])
    have hna : -(a + b) + b = -a := by abel
    have h1 := hH.bracket_ne_zero_of_mem_part_zero h hz (neg_ne_zero.mpr hab) hz' hz0 hzne hy
      hy0 (hone b hb y hy hy0)
      (by rw [hna]; exact (Submodule.ne_bot_iff _).mpr ⟨x', hx', hx'0⟩)
    have hzy : g.bracket z y ∈ g.weightSpace H (-a) := by
      have h2 := g.bracket_mem_weightSpace hH.le_part_zero hz' hy
      rwa [hna] at h2
    obtain ⟨k, hk⟩ := hone (-a) (neg_ne_zero.mpr ha) _ hzy h1 x' hx'
    have h3 : B x (g.bracket z y) ≠ 0 := by
      intro h0
      rw [hk, map_smul, h0, smul_zero] at hxx'
      exact hxx' rfl
    intro h0
    have h4 := h.invariant x y z
    rw [h0, map_zero, LinearMap.zero_apply] at h4
    rw [g.bracket_eq_neg_of_mem_part_zero hz0 y, map_neg, ← h4, neg_zero] at h3
    exact h3 rfl

/-- **Non-vanishing of brackets of root vectors**, when the weight spaces of the non-zero
weights are homogeneous lines and the sum of two odd roots is never an odd root: the bracket of
two root vectors of roots `a`, `b` does not vanish when `a + b` is a root. -/
theorem bracket_ne_zero_of_weightSpace_add_ne_bot (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hz : ∀ x : L, g.bracket x = 0 → x = 0)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    (hhom : ∀ c : Module.Dual K H, c ≠ 0 →
      g.weightSpace H c ≤ g.part 0 ∨ g.weightSpace H c ≤ g.part 1)
    (hadd : ∀ a b : Module.Dual K H, g.weightSpace H a ⊓ g.part 1 ≠ ⊥ →
      g.weightSpace H b ⊓ g.part 1 ≠ ⊥ → g.weightSpace H (a + b) ⊓ g.part 1 = ⊥)
    (a b : Module.Dual K H) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hroot : g.weightSpace H (a + b) ≠ ⊥) (x : L) (hx : x ∈ g.weightSpace H a) (hx0 : x ≠ 0)
    (y : L) (hy : y ∈ g.weightSpace H b) (hy0 : y ≠ 0) : g.bracket x y ≠ 0 := by
  refine hH.bracket_ne_zero_of_mem_weightSpace h hz hone ha hb hab hroot ?_ hx hx0 hy hy0
  rcases hhom a ha with hpa | hpa
  · exact Or.inl hpa
  rcases hhom b hb with hpb | hpb
  · exact Or.inr (Or.inl hpb)
  rcases hhom (a + b) hab with hpc | hpc
  · exact Or.inr (Or.inr hpc)
  · refine absurd ?_ hroot
    rw [← inf_eq_left.mpr hpc]
    exact hadd a b ((Submodule.ne_bot_iff _).mpr ⟨x, ⟨hx, hpa hx⟩, hx0⟩)
      ((Submodule.ne_bot_iff _).mpr ⟨y, ⟨hy, hpb hy⟩, hy0⟩)

end IsCartanSubspace

end LieSuperalgebraB
