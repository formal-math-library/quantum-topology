/-
The root data of `osp(4 | 2n)`, `psl(n | n)` and `D(2, 1; α)` from their blocks.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatum

/-!
# The root data of `osp(4 | 2n)`, `psl(n | n)` and `D(2, 1; α)` from their blocks

The classification of the root data of Lie superalgebras whose odd roots all have length zero
ends with the even roots listed block by block and the odd roots as the sums of one vector from
each block.  For `osp(4 | 2n)` the blocks are an orthogonal frame `x i`, with the even roots
`± x i ± x j`, `± 2 x i`, and two single pairs `± 2 u`, `± 2 w`; for `D(2, 1; α)` they are three
single pairs; for `psl(n | n)` they are two simplices.  This file turns these lists into the
shapes `LieSuperalgebraB.SuperRootDatum.IsTypeD` with `m = 2`, `IsTypeDTwoOne` and `IsTypeA`.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.isTypeD_two_of_frame`: a frame and two pairs `± 2 u`,
  `± 2 w` of half the length and the opposite sign give the roots of `osp(4 | 2n)`, with
  `ε = (u + w, u - w)`.
* `LieSuperalgebraB.SuperRootDatum.isTypeDTwoOne_of_three_pairs`: three pairs give the roots of
  `D(2, 1; α)`.
* `LieSuperalgebraB.SuperRootDatum.isTypeA_of_two_simplices`: two simplices with the same number
  of vertices and opposite root lengths give the roots of `sl(n | n)`.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **The roots of `osp(4 | 2n)` from three blocks.**  Let `x` be an orthogonal frame of
vectors of length `a ≠ 0`, and `u`, `w` two vectors of length `-a / 2`, orthogonal to each other
and to the frame.  If the even roots are the `± x i ± x j`, the `± 2 x i`, `± 2 u` and `± 2 w`, and
the odd roots are the `± x i ± u ± w`, then the root datum has type `D` with `m = 2`: the roots
are those of `osp(4 | 2n)` for `ε = (u + w, u - w)`, `δ = x` and `c = -a`. -/
theorem isTypeD_two_of_frame (D : SuperRootDatum K V) {n : ℕ} (x : Fin n → V) (u w : V) (a : K)
    (ha : a ≠ 0) (hx : ∀ i, D.form (x i) (x i) = a)
    (hxx : ∀ i j, i ≠ j → D.form (x i) (x j) = 0) (hu : 2 * D.form u u = -a)
    (hw : 2 * D.form w w = -a) (huw : D.form u w = 0) (hxu : ∀ i, D.form (x i) u = 0)
    (hxw : ∀ i, D.form (x i) w = 0)
    (heven : ∀ v, v ∈ D.even ↔
      (∃ i j, i ≠ j ∧ (v = x i + x j ∨ v = x i - x j ∨ v = -(x i + x j))) ∨
      (∃ i, v = 2 • x i ∨ v = -(2 • x i)) ∨ v = 2 • u ∨ v = -(2 • u) ∨ v = 2 • w ∨
        v = -(2 • w))
    (hodd : ∀ v, v ∈ D.odd ↔ ∃ p q r, (∃ i, p = x i ∨ p = -x i) ∧ (q = u ∨ q = -u) ∧
      (r = w ∨ r = -w) ∧ (v = p + q + r ∨ v = -(p + q + r))) :
    D.IsTypeD 2 n ![u + w, u - w] x (-a) := by
  have hwu : D.form w u = 0 := by rw [D.form_symm, huw]
  have hux : ∀ i, D.form u (x i) = 0 := fun i => by rw [D.form_symm, hxu]
  have hwx : ∀ i, D.form w (x i) = 0 := fun i => by rw [D.form_symm, hxw]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have huu : D.form u u = -a / 2 := by
    rw [eq_div_iff h2, mul_comm]
    exact hu
  have hww : D.form w w = -a / 2 := by
    rw [eq_div_iff h2, mul_comm]
    exact hw
  refine ⟨neg_ne_zero.mpr ha, fun i k => ?_, fun j l => ?_, fun i j => ?_, fun v => ?_,
    fun v => ?_⟩
  · fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, huw, hwu, huu, hww] <;>
      simp
  · by_cases hjl : j = l
    · subst hjl
      rw [hx, if_pos rfl, neg_neg]
    · rw [hxx j l hjl, if_neg hjl]
  · fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hux, hwx] <;> simp
  · rw [heven]
    constructor
    · rintro (⟨i, j, hij, rfl | rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl ⟨i, j, 1, 1, hij, Or.inl rfl, Or.inl rfl, by module⟩)
      · exact Or.inr (Or.inl ⟨i, j, 1, -1, hij, Or.inl rfl, Or.inr rfl, by module⟩)
      · exact Or.inr (Or.inl ⟨i, j, -1, -1, hij, Or.inr rfl, Or.inr rfl, by module⟩)
      · exact Or.inr (Or.inr ⟨i, 1, Or.inl rfl, by module⟩)
      · exact Or.inr (Or.inr ⟨i, -1, Or.inr rfl, by module⟩)
      · exact Or.inl ⟨0, 1, 1, 1, by decide, Or.inl rfl, Or.inl rfl, by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          module⟩
      · exact Or.inl ⟨0, 1, -1, -1, by decide, Or.inr rfl, Or.inr rfl, by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          module⟩
      · exact Or.inl ⟨0, 1, 1, -1, by decide, Or.inl rfl, Or.inr rfl, by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          module⟩
      · exact Or.inl ⟨0, 1, -1, 1, by decide, Or.inr rfl, Or.inl rfl, by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          module⟩
    · rintro (⟨i, k, s, t, hik, hs, ht, rfl⟩ | ⟨j, l, s, t, hjl, hs, ht, rfl⟩ | ⟨j, s, hs, rfl⟩)
      · refine Or.inr (Or.inr ?_)
        fin_cases i <;> fin_cases k <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
            ne_eq, not_true_eq_false] at hik ⊢ <;>
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
          first
          | exact Or.inl (by module)
          | exact Or.inr (Or.inl (by module))
          | exact Or.inr (Or.inr (Or.inl (by module)))
          | exact Or.inr (Or.inr (Or.inr (by module)))
      · refine Or.inl ?_
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · exact ⟨j, l, hjl, Or.inl (by module)⟩
        · exact ⟨j, l, hjl, Or.inr (Or.inl (by module))⟩
        · exact ⟨l, j, Ne.symm hjl, Or.inr (Or.inl (by module))⟩
        · exact ⟨j, l, hjl, Or.inr (Or.inr (by module))⟩
      · refine Or.inr (Or.inl ⟨j, ?_⟩)
        rcases hs with rfl | rfl
        · exact Or.inl (by module)
        · exact Or.inr (by module)
  · rw [hodd]
    constructor
    · rintro ⟨p, q, r, ⟨i, rfl | rfl⟩, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;>
        first
        | exact ⟨0, i, 1, 1, Or.inl rfl, Or.inl rfl, by
            simp only [Matrix.cons_val_zero]
            module⟩
        | exact ⟨0, i, 1, -1, Or.inl rfl, Or.inr rfl, by
            simp only [Matrix.cons_val_zero]
            module⟩
        | exact ⟨0, i, -1, 1, Or.inr rfl, Or.inl rfl, by
            simp only [Matrix.cons_val_zero]
            module⟩
        | exact ⟨0, i, -1, -1, Or.inr rfl, Or.inr rfl, by
            simp only [Matrix.cons_val_zero]
            module⟩
        | exact ⟨1, i, 1, 1, Or.inl rfl, Or.inl rfl, by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            module⟩
        | exact ⟨1, i, 1, -1, Or.inl rfl, Or.inr rfl, by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            module⟩
        | exact ⟨1, i, -1, 1, Or.inr rfl, Or.inl rfl, by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            module⟩
        | exact ⟨1, i, -1, -1, Or.inr rfl, Or.inr rfl, by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            module⟩
    · rintro ⟨i, j, s, t, hs, ht, rfl⟩
      have hp : ∃ i, t • x j = x i ∨ t • x j = -x i := by
        rcases ht with rfl | rfl
        · exact ⟨j, Or.inl (one_smul _ _)⟩
        · exact ⟨j, Or.inr (neg_one_smul _ _)⟩
      have hq : s • u = u ∨ s • u = -u := by
        rcases hs with rfl | rfl
        · exact Or.inl (one_smul _ _)
        · exact Or.inr (neg_one_smul _ _)
      fin_cases i
      · refine ⟨t • x j, s • u, s • w, hp, hq, ?_, Or.inl ?_⟩
        · rcases hs with rfl | rfl
          · exact Or.inl (one_smul _ _)
          · exact Or.inr (neg_one_smul _ _)
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          module
      · refine ⟨t • x j, s • u, (-s) • w, hp, hq, ?_, Or.inl ?_⟩
        · rcases hs with rfl | rfl
          · exact Or.inr (neg_one_smul _ _)
          · exact Or.inl (by rw [neg_neg, one_smul])
        · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          module

omit [CharZero K] in
/-- **The roots of `D(2, 1; α)` from three pairs**, with the roots listed by natural multiples
and opposites: the even roots are `±2u`, `±2w`, `±2t` and the odd roots are `±u ± w ± t` for
mutually orthogonal `u`, `w`, `t` of which the lengths add up to zero. -/
theorem isTypeDTwoOne_of_three_pairs (D : SuperRootDatum K V) (u w t : V)
    (huw : D.form u w = 0) (hut : D.form u t = 0) (hwt : D.form w t = 0)
    (hsum : D.form u u + D.form w w + D.form t t = 0)
    (heven : ∀ v, v ∈ D.even ↔
      v = 2 • u ∨ v = -(2 • u) ∨ v = 2 • w ∨ v = -(2 • w) ∨ v = 2 • t ∨ v = -(2 • t))
    (hodd : ∀ v, v ∈ D.odd ↔ ∃ p q r, (p = u ∨ p = -u) ∧ (q = w ∨ q = -w) ∧ (r = t ∨ r = -t) ∧
      (v = p + q + r ∨ v = -(p + q + r))) : D.IsTypeDTwoOne u w t := by
  have h2 : ∀ v : V, (2 * (1 : K)) • v = 2 • v := fun v => by
    rw [mul_one, ofNat_smul_eq_nsmul]
  have h2' : ∀ v : V, (2 * (-1 : K)) • v = -(2 • v) := fun v => by
    rw [mul_neg, mul_one, neg_smul, ofNat_smul_eq_nsmul]
  have hsgn : ∀ (s : K) (v : V), IsSign s → s • v = v ∨ s • v = -v := by
    rintro s v (rfl | rfl)
    · exact Or.inl (one_smul K v)
    · exact Or.inr (neg_one_smul K v)
  have hex : ∀ p v : V, p = v ∨ p = -v → ∃ s : K, IsSign s ∧ p = s • v := by
    rintro p v (rfl | rfl)
    · exact ⟨1, Or.inl rfl, (one_smul K _).symm⟩
    · exact ⟨-1, Or.inr rfl, (neg_one_smul K _).symm⟩
  refine ⟨huw, hut, hwt, hsum, fun v => ?_, fun v => ?_⟩
  · rw [heven]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, Or.inl (h2 u).symm⟩
      · exact ⟨-1, Or.inr rfl, Or.inl (h2' u).symm⟩
      · exact ⟨1, Or.inl rfl, Or.inr (Or.inl (h2 w).symm)⟩
      · exact ⟨-1, Or.inr rfl, Or.inr (Or.inl (h2' w).symm)⟩
      · exact ⟨1, Or.inl rfl, Or.inr (Or.inr (h2 t).symm)⟩
      · exact ⟨-1, Or.inr rfl, Or.inr (Or.inr (h2' t).symm)⟩
    · rintro ⟨s, rfl | rfl, rfl | rfl | rfl⟩
      · exact Or.inl (h2 u)
      · exact Or.inr (Or.inr (Or.inl (h2 w)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h2 t)))))
      · exact Or.inr (Or.inl (h2' u))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (h2' w))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2' t)))))
  · rw [hodd]
    constructor
    · rintro ⟨p, q, r, hp, hq, hr, hv⟩
      obtain ⟨s₁, hs₁, rfl⟩ := hex p u hp
      obtain ⟨s₂, hs₂, rfl⟩ := hex q w hq
      obtain ⟨s₃, hs₃, rfl⟩ := hex r t hr
      rcases hv with rfl | rfl
      · exact ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, rfl⟩
      · exact ⟨-s₁, -s₂, -s₃, IsSign.neg hs₁, IsSign.neg hs₂, IsSign.neg hs₃, by module⟩
    · rintro ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, rfl⟩
      exact ⟨s₁ • u, s₂ • w, s₃ • t, hsgn s₁ u hs₁, hsgn s₂ w hs₂, hsgn s₃ t hs₃, Or.inl rfl⟩

/-- **The roots of `sl(n | n)` from two simplices**: the even roots are the differences of the
vertices of two mutually orthogonal simplices with the same number `N + 1` of vertices and
opposite root lengths, and the odd roots are the sums of a vertex of each and their opposites. -/
theorem isTypeA_of_two_simplices (D : SuperRootDatum K V) {N : ℕ} (x z : Fin (N + 1) → V)
    (a a' : K) (ha : a ≠ 0) (haa : a + a' = 0) (hx : ∀ i, D.form (x i) (x i) = N * a)
    (hxx : ∀ i j, i ≠ j → D.form (x i) (x j) = -a) (hz : ∀ i, D.form (z i) (z i) = N * a')
    (hzz : ∀ i j, i ≠ j → D.form (z i) (z j) = -a') (hxz : ∀ i j, D.form (x i) (z j) = 0)
    (heven : ∀ v, v ∈ D.even ↔ (∃ i j, i ≠ j ∧ v = x i - x j) ∨ ∃ i j, i ≠ j ∧ v = z i - z j)
    (hodd : ∀ v, v ∈ D.odd ↔
      ∃ p q, (∃ i, p = x i) ∧ (∃ j, q = z j) ∧ (v = p + q ∨ v = -(p + q))) :
    D.IsTypeA N N x (fun j => -z j) ((N + 1) * a) := by
  have ha' : a' = -a := eq_neg_of_add_eq_zero_right haa
  refine ⟨mul_ne_zero (Nat.cast_add_one_ne_zero N) ha, fun i j k l => ?_, fun v => ?_,
    fun v => ?_⟩
  · have hzx : D.form (z j) (x k) = 0 := (D.form_symm _ _).trans (hxz k j)
    simp only [sub_neg_eq_add, map_add, LinearMap.add_apply, hxz, hzx, add_zero, zero_add]
    by_cases hik : i = k <;> by_cases hjl : j = l
    · rw [hik, hjl, hx, hz, ha', if_pos rfl, if_pos rfl]
      ring
    · rw [hik, hx, hzz j l hjl, ha', if_pos rfl, if_neg hjl]
      ring
    · rw [hjl, hxx i k hik, hz, ha', if_neg hik, if_pos rfl]
      ring
    · rw [hxx i k hik, hzz j l hjl, ha', if_neg hik, if_neg hjl]
      ring
  · rw [heven]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨j, i, Ne.symm hij, by abel⟩
    · rintro ⟨j, l, hjl, rfl⟩
      exact ⟨l, j, Ne.symm hjl, by abel⟩
  · rw [hodd]
    constructor
    · rintro ⟨p, q, ⟨i, rfl⟩, ⟨j, rfl⟩, rfl | rfl⟩
      · exact ⟨i, j, Or.inl (by abel)⟩
      · exact ⟨i, j, Or.inr (by abel)⟩
    · rintro ⟨i, j, rfl | rfl⟩
      · exact ⟨x i, z j, ⟨i, rfl⟩, ⟨j, rfl⟩, Or.inl (by abel)⟩
      · exact ⟨x i, z j, ⟨i, rfl⟩, ⟨j, rfl⟩, Or.inr (by abel)⟩

end SuperRootDatum

end LieSuperalgebraB
