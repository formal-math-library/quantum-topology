/-
Sums of two odd roots in the root data of Lie superalgebras.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatum

/-!
# The sum of two odd roots is not an odd root

In every root datum of the classification except that of `sl(n | n)` there are a vector `w` and a
scalar `r ≠ 0` such that the pairing of each odd root with `w` is `r` or `-r`.  So the sum of two
odd roots is not an odd root.  For `sl(3 | 3)` this fails: the sum of all `ε i - δ i` is zero.

## Main results

* `LieSuperalgebraB.SuperRootDatum.add_notMem_odd_of_form`: the criterion.
* `LieSuperalgebraB.SuperRootDatum.IsTypeA.add_notMem_odd` (for `a ≠ b`), `IsTypeB.add_notMem_odd`,
  `IsTypeD.add_notMem_odd`, `IsTypeG.add_notMem_odd`, `IsTypeF.add_notMem_odd`,
  `IsTypeDTwoOne.add_notMem_odd`: the types.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
  {D : SuperRootDatum K V}

/-- If the pairing of every odd root with a vector `w` is `r` or `-r` for a scalar `r ≠ 0`, then
the sum of two odd roots is not an odd root. -/
theorem add_notMem_odd_of_form {w : V} {r : K} (hr : r ≠ 0)
    (h : ∀ a ∈ D.odd, ∃ s : K, IsSign s ∧ D.form a w = s * r) :
    ∀ a ∈ D.odd, ∀ b ∈ D.odd, a + b ∉ D.odd := by
  intro a ha b hb hab
  obtain ⟨s, hs, hsa⟩ := h a ha
  obtain ⟨t, ht, htb⟩ := h b hb
  obtain ⟨u, hu, hab'⟩ := h _ hab
  rw [map_add, LinearMap.add_apply, hsa, htb, ← add_mul] at hab'
  have h1 := mul_right_cancel₀ hr hab'
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;>
    norm_num at h1

/-- In the root datum of `sl(a + 1 | b + 1)` with `a ≠ b` the sum of two odd roots is not an odd
root. -/
theorem IsTypeA.add_notMem_odd {a b : ℕ} {ε : Fin (a + 1) → V} {δ : Fin (b + 1) → V} {c : K}
    (h : D.IsTypeA a b ε δ c) (hab : a ≠ b) : ∀ x ∈ D.odd, ∀ y ∈ D.odd, x + y ∉ D.odd := by
  have hsum : ∀ i j, D.form (ε i - δ j) (∑ k, ∑ l, (ε k - δ l)) = c * ((b : K) - a) := by
    intro i j
    simp only [map_sum, h.form_sub]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      nsmul_eq_mul]
    push_cast
    ring
  refine add_notMem_odd_of_form (w := ∑ k, ∑ l, (ε k - δ l)) (r := c * ((b : K) - a))
    (mul_ne_zero h.ne_zero (sub_ne_zero.mpr fun h0 => hab (Nat.cast_injective h0).symm)) ?_
  intro x hx
  obtain ⟨i, j, rfl | rfl⟩ := (h.mem_odd_iff x).mp hx
  · exact ⟨1, Or.inl rfl, by rw [hsum, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [← neg_sub, map_neg, LinearMap.neg_apply, hsum, neg_one_mul]⟩

/-- In the root datum of `osp(2m + 1 | 2n)` the sum of two odd roots is not an odd root. -/
theorem IsTypeB.add_notMem_odd {m n : ℕ} {ε : Fin m → V} {δ : Fin n → V} {c : K}
    (h : D.IsTypeB m n ε δ c) : ∀ x ∈ D.odd, ∀ y ∈ D.odd, x + y ∉ D.odd := by
  have hδ : ∀ j, D.form (δ j) (∑ l, δ l) = -c := fun j => by
    simp only [map_sum, h.form_δ, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hε : ∀ i, D.form (ε i) (∑ l, δ l) = 0 := fun i => by
    simp only [map_sum, h.form_ε_δ, Finset.sum_const_zero]
  refine add_notMem_odd_of_form (w := ∑ l, δ l) (neg_ne_zero.mpr h.ne_zero) fun x hx => ?_
  rcases (h.mem_odd_iff x).mp hx with ⟨j, s, hs, rfl⟩ | ⟨i, j, s, t, -, ht, rfl⟩
  · exact ⟨s, hs, by rw [map_smul, LinearMap.smul_apply, hδ, smul_eq_mul]⟩
  · refine ⟨t, ht, ?_⟩
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hδ, hε, smul_zero, zero_add, smul_eq_mul]

/-- In the root datum of `osp(2m | 2n)` the sum of two odd roots is not an odd root. -/
theorem IsTypeD.add_notMem_odd {m n : ℕ} {ε : Fin m → V} {δ : Fin n → V} {c : K}
    (h : D.IsTypeD m n ε δ c) : ∀ x ∈ D.odd, ∀ y ∈ D.odd, x + y ∉ D.odd := by
  refine add_notMem_odd_of_form (w := ∑ l, δ l) (neg_ne_zero.mpr h.ne_zero) fun x hx => ?_
  obtain ⟨i, j, s, t, -, ht, rfl⟩ := (h.mem_odd_iff x).mp hx
  refine ⟨t, ht, ?_⟩
  simp only [map_sum, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.form_ε_δ,
    h.form_δ, zero_add, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

/-- In the root datum of `G(3)` the sum of two odd roots is not an odd root. -/
theorem IsTypeG.add_notMem_odd {d x y : V} {a : K} (h : D.IsTypeG d x y a) :
    ∀ u ∈ D.odd, ∀ w ∈ D.odd, u + w ∉ D.odd := by
  have hxd : D.form x d = 0 := (D.form_symm x d).trans h.form_d_x
  have hyd : D.form y d = 0 := (D.form_symm y d).trans h.form_d_y
  refine add_notMem_odd_of_form (w := d) (neg_ne_zero.mpr h.ne_zero) fun u hu => ?_
  obtain ⟨s, hs, rfl | ⟨t, -, rfl | rfl | rfl⟩⟩ := (h.mem_odd_iff u).mp hu <;>
    refine ⟨s, hs, ?_⟩ <;>
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, h.form_d_d, hxd, hyd, smul_eq_mul, mul_zero, sub_zero, add_zero]

/-- In the root datum of `F(4)` the sum of two odd roots is not an odd root. -/
theorem IsTypeF.add_notMem_odd {d : V} {e : Fin 3 → V} {s : K} (h : D.IsTypeF d e s) :
    ∀ u ∈ D.odd, ∀ w ∈ D.odd, u + w ∉ D.odd := by
  have hed : ∀ i, D.form (e i) d = 0 := fun i => (D.form_symm _ _).trans (h.form_d_e i)
  have h3 : (2 : K)⁻¹ * (-3 * s) ≠ 0 :=
    mul_ne_zero (inv_ne_zero two_ne_zero) (mul_ne_zero (by norm_num) h.ne_zero)
  refine add_notMem_odd_of_form (w := d) h3 fun u hu => ?_
  obtain ⟨t, u₀, u₁, u₂, ht, -, -, -, rfl⟩ := (h.mem_odd_iff u).mp hu
  refine ⟨t, ht, ?_⟩
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.form_d_d, hed,
    smul_eq_mul, mul_zero, add_zero]
  ring

/-- In the root datum of `D(2, 1; α)` the sum of two odd roots is not an odd root. -/
theorem IsTypeDTwoOne.add_notMem_odd {x y z : V} (h : D.IsTypeDTwoOne x y z) :
    ∀ u ∈ D.odd, ∀ w ∈ D.odd, u + w ∉ D.odd := by
  have hyx : D.form y x = 0 := (D.form_symm y x).trans h.form_x_y
  have hzx : D.form z x = 0 := (D.form_symm z x).trans h.form_x_z
  have hxx : D.form x x ≠ 0 := fun h0 => by
    refine D.form_self_ne_zero _ ((h.mem_even_iff ((2 * 1 : K) • x)).mpr
      ⟨1, Or.inl rfl, Or.inl rfl⟩) ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, h0, smul_zero, smul_zero]
  refine add_notMem_odd_of_form (w := x) hxx fun u hu => ?_
  obtain ⟨s, t, r, hs, -, -, rfl⟩ := (h.mem_odd_iff u).mp hu
  refine ⟨s, hs, ?_⟩
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hyx, hzx,
    smul_eq_mul, mul_zero, add_zero]

end SuperRootDatum

end LieSuperalgebraB
