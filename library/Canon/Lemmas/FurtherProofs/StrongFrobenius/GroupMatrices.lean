/-
Non-negative matrices indexed by the elements of a finite group.
-/
import Canon.Lemmas.TensorCat.SurjectiveFunctorFPdim

/-!
# Non-negative matrices indexed by a finite group

Let `V g`, for `g` in a finite group `G`, be matrices with non-negative real entries such that
`V g * V h = N • V (g * h)` for a positive number `N` and `V g⁻¹` is the transpose of `V g`. The
diagonal entry of `V g` at an index `a` is either `0` or that of `V 1`, and the elements `g` of the
second kind form a subgroup when the entry of `V 1` is not zero. Hence the diagonal entry of
`∑ g, V g` is a multiple `s` of that of `V 1`, where `s` divides the order of `G`.

The reason is the theorem of Perron and Frobenius: on the indices that `V 1` connects with `a`,
the columns of `V g` and `V 1` at `a` are both eigenvectors of a positive matrix, so they are
proportional, and the factor is a root of unity.

* `FurtherProofs.StrongFrobenius.diag_eq_of_ne_zero`: the diagonal entries.
* `FurtherProofs.StrongFrobenius.exists_dvd_card_sum_diag_eq`: their sum.
-/

namespace FurtherProofs.StrongFrobenius

variable {G J : Type*} [Group G] [Finite G] [Fintype J] {V : G → J → J → ℝ} {N : ℝ}

omit [Finite G] in
/-- If `V g` connects `i` with `c` and `V h` connects `c` with `j` then `V (g * h)` connects `i`
with `j`. -/
theorem mul_apply_ne_zero (hnn : ∀ g i j, 0 ≤ V g i j)
    (hmul : ∀ g h i j, ∑ c, V g i c * V h c j = N * V (g * h) i j) {g h : G} {i c j : J}
    (h1 : V g i c ≠ 0) (h2 : V h c j ≠ 0) : V (g * h) i j ≠ 0 := by
  intro h0
  have h3 : 0 < ∑ c, V g i c * V h c j :=
    Finset.sum_pos' (fun _ _ => mul_nonneg (hnn _ _ _) (hnn _ _ _))
      ⟨c, Finset.mem_univ c, mul_pos (lt_of_le_of_ne (hnn g i c) h1.symm)
        (lt_of_le_of_ne (hnn h c j) h2.symm)⟩
  rw [hmul, h0, mul_zero] at h3
  exact lt_irrefl _ h3

/-- Let `V g` be matrices with non-negative entries, indexed by a finite group, with
`V g * V h = N • V (g * h)` and `V g⁻¹` the transpose of `V g`. A diagonal entry of `V g` that is
not zero is the diagonal entry of `V 1`. -/
theorem diag_eq_of_ne_zero (hN : 0 < N) (hnn : ∀ g i j, 0 ≤ V g i j)
    (hmul : ∀ g h i j, ∑ c, V g i c * V h c j = N * V (g * h) i j)
    (hinv : ∀ g i j, V g⁻¹ i j = V g j i) {a : J} {g : G} (hg : V g a a ≠ 0) :
    V g a a = V 1 a a := by
  classical
  have hga : V g⁻¹ a a ≠ 0 := by rwa [hinv]
  have hone : ∀ i j, V 1 i j = V 1 j i := fun i j => by rw [← hinv 1 j i, inv_one]
  have hS : ∀ b, V g b a ≠ 0 → V 1 b a ≠ 0 := fun b hb => by
    rw [← mul_inv_cancel g]
    exact mul_apply_ne_zero hnn hmul hb hga
  have ha : V 1 a a ≠ 0 := hS a hg
  have : Nonempty {b : J // V 1 b a ≠ 0} := ⟨⟨a, ha⟩⟩
  have hT : ∀ b c : {b : J // V 1 b a ≠ 0}, 0 < V 1 b.1 c.1 := fun b c => by
    refine lt_of_le_of_ne (hnn _ _ _) (Ne.symm ?_)
    have h := mul_apply_ne_zero hnn hmul b.2 (show V 1 a c.1 ≠ 0 by rw [hone]; exact c.2)
    rwa [one_mul] at h
  have hsum : ∀ h : G, (∀ b, V h b a ≠ 0 → V 1 b a ≠ 0) → ∀ b : {b : J // V 1 b a ≠ 0},
      ∑ c : {b : J // V 1 b a ≠ 0}, V 1 b.1 c.1 * V h c.1 a = N * V h b.1 a := fun h hh b => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun c => V 1 c a ≠ 0) (fun c => by simp)
      (fun c => V 1 b.1 c * V h c a), Finset.sum_filter_of_ne fun c _ hc => hh c fun h0 => hc (by
        rw [h0, mul_zero]), hmul, one_mul]
  obtain ⟨t, ht, hgt⟩ := TensorCat.exists_eq_mul_of_pos_of_eigen
    (fun b c : {b : J // V 1 b a ≠ 0} => V 1 b.1 c.1) hT N (fun b => V g b.1 a)
    (fun b => V 1 b.1 a) (fun b => hnn _ _ _)
    (fun b => lt_of_le_of_ne (hnn _ _ _) b.2.symm) (hsum g hS) (hsum 1 fun _ h => h)
  have hall : ∀ b, V g b a = t * V 1 b a := fun b => by
    by_cases hb : V 1 b a = 0
    · rw [hb, mul_zero]
      by_contra h
      exact hS b h hb
    · exact hgt ⟨b, hb⟩
  have hpow : ∀ (n : ℕ) (b : J), V (g ^ n) b a = t ^ n * V 1 b a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro b
      have h1 : N * V (g ^ (n + 1)) b a = N * (t ^ (n + 1) * V 1 b a) := by
        rw [pow_succ', ← hmul]
        calc ∑ c, V g b c * V (g ^ n) c a = t ^ n * ∑ c, V g b c * V 1 c a := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ => by rw [ih]; ring
          _ = N * (t ^ (n + 1) * V 1 b a) := by
              rw [hmul, mul_one, hall]
              ring
      exact mul_left_cancel₀ hN.ne' h1
  have h2 := hpow (orderOf g) a
  rw [pow_orderOf_eq_one] at h2
  have h3 : t ^ orderOf g = 1 := mul_right_cancel₀ ha (by rw [← h2, one_mul])
  rw [hall, (pow_eq_one_iff_of_nonneg ht (orderOf_pos g).ne').1 h3, one_mul]

/-- Let `V g` be matrices with non-negative entries, indexed by a finite group `G`, with
`V g * V h = N • V (g * h)` and `V g⁻¹` the transpose of `V g`. If a diagonal entry of `V 1` is not
zero, then the sum over `G` of the diagonal entries at the same place is a multiple of it by a
divisor of the order of `G`. -/
theorem exists_dvd_card_sum_diag_eq [Fintype G] (hN : 0 < N) (hnn : ∀ g i j, 0 ≤ V g i j)
    (hmul : ∀ g h i j, ∑ c, V g i c * V h c j = N * V (g * h) i j)
    (hinv : ∀ g i j, V g⁻¹ i j = V g j i) {a : J} (ha : V 1 a a ≠ 0) :
    ∃ s : ℕ, s ∣ Nat.card G ∧ ∑ g, V g a a = s * V 1 a a := by
  classical
  let H : Subgroup G :=
    { carrier := {g | V g a a ≠ 0}
      mul_mem' := fun hg hh => mul_apply_ne_zero hnn hmul hg hh
      one_mem' := ha
      inv_mem' := fun {g} hg => by
        change V g⁻¹ a a ≠ 0
        rw [hinv]
        exact hg }
  refine ⟨Nat.card H, H.card_subgroup_dvd_card, ?_⟩
  have h1 : ∀ g : G, V g a a = if g ∈ H then V 1 a a else 0 := fun g => by
    split_ifs with hg
    · exact diag_eq_of_ne_zero hN hnn hmul hinv hg
    · by_contra h
      exact hg h
  rw [Finset.sum_congr rfl fun g _ => h1 g, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Let `I` be a finite index set with degrees in a group `G`, dimensions `d` and fusion
coefficients `c b a e`, the multiplicity of `e` in the product of `b` and `a`, and let `H a m n` be
the entries of matrices that represent the products. If the squares of the dimensions in each
degree add up to `N`, the sums `V g` of the matrices of degree `g`, weighted by the dimensions,
satisfy `V g * V h = N • V (g * h)`. -/
theorem sum_mul_sum_eq_of_fusion {G I J : Type*} [Group G] [DecidableEq G] [Fintype I] [Fintype J]
    (deg : I → G) (d : I → ℝ) (c : I → I → I → ℝ) (H : I → J → J → ℝ) (N : ℝ)
    (h1 : ∀ b a m n, ∑ j, H b j n * H a m j = ∑ e, c b a e * H e m n)
    (h2 : ∀ b e, ∑ a, c b a e * d a = d b * d e)
    (h3 : ∀ b a e, c b a e ≠ 0 → deg e = deg b * deg a)
    (h4 : ∀ g, ∑ b, (if deg b = g then d b ^ 2 else 0) = N) (g h : G) (n m : J) :
    ∑ j, (∑ b, if deg b = g then d b * H b j n else 0) *
        (∑ a, if deg a = h then d a * H a m j else 0) =
      N * ∑ e, if deg e = g * h then d e * H e m n else 0 := by
  have e1 : ∀ b e, (if deg b = g then d b * ∑ a, (if deg a = h then c b a e * d a else 0) else 0) =
      if deg b = g then (if deg e = g * h then d b ^ 2 * d e else 0) else 0 := fun b e => by
    split_ifs with hb he
    · rw [pow_two, mul_assoc, ← h2]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : c b a e = 0
      · simp [hc]
      · have h5 := h3 b a e hc
        rw [he, hb] at h5
        rw [if_pos (mul_left_cancel h5).symm]
    · rw [Finset.sum_eq_zero, mul_zero]
      intro a _
      by_cases hc : c b a e = 0
      · simp [hc]
      · rw [if_neg fun ha => he (by rw [h3 b a e hc, hb, ha])]
    · rfl
  calc ∑ j, (∑ b, if deg b = g then d b * H b j n else 0) *
        (∑ a, if deg a = h then d a * H a m j else 0)
      = ∑ b, ∑ a, (if deg b = g then d b else 0) * (if deg a = h then d a else 0) *
          ∑ j, H b j n * H a m j := by
        simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ = ∑ e, (∑ b, if deg b = g then d b * ∑ a, (if deg a = h then c b a e * d a else 0) else 0) *
          H e m n := by
        simp_rw [h1, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> ring
        · simp
    _ = N * ∑ e, if deg e = g * h then d e * H e m n else 0 := by
        simp_rw [e1]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs
        · rw [← h4 g, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> ring
        · simp

end FurtherProofs.StrongFrobenius
