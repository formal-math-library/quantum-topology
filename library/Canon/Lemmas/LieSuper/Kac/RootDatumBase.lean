/-
Bases of the root data of types `A` and `B`.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatum
import Canon.Lemmas.LieSuper.Kac.SimpleRoots
import Canon.Lemmas.LieSuper.Kac.RootsA
import Canon.Lemmas.LieSuper.Kac.RootsB
import Canon.Lemmas.LieSuper.Kac.SpecialLinearDatum

/-!
# Bases of root data of types `A` and `B`

A root datum whose roots are those of `sl(a + 1 | b + 1)` with `a ≠ b`, or those of
`osp(2m + 1 | 2n)` with `n ≥ 1`, has a base whose Gram matrix is a multiple of the matrix
`gramA`, respectively `gramB`, with one odd node.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.IsBase.of_isReached`: a linearly independent family of roots
  with given parities, with Gram matrix a non-zero multiple of a given matrix, and from which
  every root or its opposite is reached, is a base.
* `LieSuperalgebraB.SuperRootDatum.IsTypeA.exists_isBase`,
  `LieSuperalgebraB.SuperRootDatum.IsTypeB.exists_isBase`: the bases of types `A` and `B`.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The vectors `± x i` in terms of signs. -/
theorem exists_isSign_smul_iff {ι : Type*} (x : ι → V) (v : V) :
    (∃ i, ∃ s : K, IsSign s ∧ v = s • x i) ↔ ∃ i, v = x i ∨ v = -x i := by
  constructor
  · rintro ⟨i, s, rfl | rfl, rfl⟩
    · exact ⟨i, Or.inl (one_smul _ _)⟩
    · exact ⟨i, Or.inr (neg_one_smul _ _)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, 1, Or.inl rfl, (one_smul _ _).symm⟩
    · exact ⟨i, -1, Or.inr rfl, (neg_one_smul _ _).symm⟩

/-- The vectors `± 2 x i` in terms of signs. -/
theorem exists_isSign_two_mul_smul_iff {ι : Type*} (x : ι → V) (v : V) :
    (∃ i, ∃ s : K, IsSign s ∧ v = (2 * s) • x i) ↔
      ∃ i, v = (2 : K) • x i ∨ v = -((2 : K) • x i) := by
  constructor
  · rintro ⟨i, s, rfl | rfl, rfl⟩
    · exact ⟨i, Or.inl (by rw [mul_one])⟩
    · exact ⟨i, Or.inr (by rw [mul_neg_one, neg_smul])⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨i, 1, Or.inl rfl, by rw [mul_one]⟩
    · exact ⟨i, -1, Or.inr rfl, by rw [mul_neg_one, neg_smul]⟩

/-- The vectors `± x i ± x k`, `i ≠ k`, in terms of signs. -/
theorem exists_isSign_smul_add_smul_iff {ι : Type*} (x : ι → V) (v : V) :
    (∃ i k, ∃ s t : K, i ≠ k ∧ IsSign s ∧ IsSign t ∧ v = s • x i + t • x k) ↔
      ∃ i j, i ≠ j ∧ (v = x i + x j ∨ v = x i - x j ∨ v = -x i - x j) := by
  constructor
  · rintro ⟨i, k, s, t, hik, rfl | rfl, rfl | rfl, rfl⟩
    · exact ⟨i, k, hik, Or.inl (by rw [one_smul, one_smul])⟩
    · exact ⟨i, k, hik, Or.inr (Or.inl (by rw [one_smul, neg_one_smul, sub_eq_add_neg]))⟩
    · exact ⟨k, i, hik.symm, Or.inr (Or.inl (by rw [one_smul, neg_one_smul]; abel))⟩
    · exact ⟨i, k, hik, Or.inr (Or.inr (by rw [neg_one_smul, neg_one_smul, sub_eq_add_neg]))⟩
  · rintro ⟨i, j, hij, rfl | rfl | rfl⟩
    · exact ⟨i, j, 1, 1, hij, Or.inl rfl, Or.inl rfl, by rw [one_smul, one_smul]⟩
    · exact ⟨i, j, 1, -1, hij, Or.inl rfl, Or.inr rfl,
        by rw [one_smul, neg_one_smul, sub_eq_add_neg]⟩
    · exact ⟨i, j, -1, -1, hij, Or.inr rfl, Or.inr rfl,
        by rw [neg_one_smul, neg_one_smul, sub_eq_add_neg]⟩

/-- The vectors `± x i ± y k` in terms of signs. -/
theorem exists_isSign_smul_add_smul_iff' {ι κ : Type*} (x : ι → V) (y : κ → V) (v : V) :
    (∃ i k, ∃ s t : K, IsSign s ∧ IsSign t ∧ v = s • x i + t • y k) ↔
      ∃ i k, v = x i + y k ∨ v = x i - y k ∨ v = -x i + y k ∨ v = -x i - y k := by
  constructor
  · rintro ⟨i, k, s, t, rfl | rfl, rfl | rfl, rfl⟩
    · exact ⟨i, k, Or.inl (by rw [one_smul, one_smul])⟩
    · exact ⟨i, k, Or.inr (Or.inl (by rw [one_smul, neg_one_smul, sub_eq_add_neg]))⟩
    · exact ⟨i, k, Or.inr (Or.inr (Or.inl (by rw [one_smul, neg_one_smul])))⟩
    · exact ⟨i, k, Or.inr (Or.inr (Or.inr
        (by rw [neg_one_smul, neg_one_smul, sub_eq_add_neg])))⟩
  · rintro ⟨i, k, rfl | rfl | rfl | rfl⟩
    · exact ⟨i, k, 1, 1, Or.inl rfl, Or.inl rfl, by rw [one_smul, one_smul]⟩
    · exact ⟨i, k, 1, -1, Or.inl rfl, Or.inr rfl,
        by rw [one_smul, neg_one_smul, sub_eq_add_neg]⟩
    · exact ⟨i, k, -1, 1, Or.inr rfl, Or.inl rfl, by rw [one_smul, neg_one_smul]⟩
    · exact ⟨i, k, -1, -1, Or.inr rfl, Or.inr rfl,
        by rw [neg_one_smul, neg_one_smul, sub_eq_add_neg]⟩

namespace SuperRootDatum

variable [CharZero K] {D : SuperRootDatum K V}

/-- A linearly independent family of roots with parities `p` whose Gram matrix is a non-zero
multiple `s G` of `G`, and from which every root or its opposite is reached, is a base with
matrix `G`.  The even and the odd roots are given as a family `E` of two sets. -/
theorem IsBase.of_isReached {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → V}
    {G : Matrix ι ι K} {p : ι → ZMod 2} {E : ZMod 2 → Set V} (hE0 : E 0 = D.even)
    (hE1 : E 1 = D.odd) (hp : ∀ i, α i ∈ E (p i)) {s : K} (hs : s ≠ 0)
    (hgram : ∀ i j, D.form (α i) (α j) = s * G i j) (hli : LinearIndependent K α)
    (hreach : ∀ β ∈ E 0 ∪ E 1, IsReached (E 0 ∪ E 1) α β ∨ IsReached (E 0 ∪ E 1) α (-β)) :
    D.IsBase α G p := by
  rw [hE0, hE1] at hreach
  refine ⟨fun i hi => ?_, fun i hi => ?_, ⟨s, hs, hgram⟩, fun i j hij => ⟨fun h0 => ?_, ?_⟩,
    hreach⟩
  · rw [← hE0, ← hi]
    exact hp i
  · rw [← hE1, ← hi]
    exact hp i
  · exact hij (hli.injective (sub_eq_zero.mp h0))
  · exact IsReached.sub_notMem hli hreach hij

/-- A root datum of type `A` with `a ≠ b`, the root datum of `sl(a + 1 | b + 1)`, has a base with
Gram matrix a multiple of `gramA` and the node `a` odd. -/
theorem IsTypeA.exists_isBase {a b : ℕ} {ε : Fin (a + 1) → V} {δ : Fin (b + 1) → V} {c : K}
    (h : D.IsTypeA a b ε δ c) (hab : a ≠ b) :
    ∃ α : Fin (a + b + 1) → V, D.IsBase α (gramA K a b) (parityAt (a + b + 1) a) := by
  let E : ZMod 2 → Set V := fun j => if j = 0 then D.even else D.odd
  have hE0 : E 0 = D.even := if_pos rfl
  have hE1 : E 1 = D.odd := if_neg (by decide)
  obtain ⟨α, hp, hgram, hreach⟩ := exists_isReached_gramA a b D.form c (fun i k => ε i - δ k)
    (fun i j k l => by abel) (fun i j k l => h.form_sub i k j l) E
    (fun v => by
      rw [hE0, h.mem_even_iff]
      constructor
      · rintro (⟨i, k, hik, rfl⟩ | ⟨j, l, hjl, rfl⟩)
        · exact Or.inl ⟨i, k, 0, hik, (sub_sub_sub_cancel_right _ _ _).symm⟩
        · exact Or.inr ⟨0, l, j, hjl.symm, (sub_sub_sub_cancel_left _ _ _).symm⟩
      · rintro (⟨i, j, k, hij, rfl⟩ | ⟨i, k, l, hkl, rfl⟩)
        · exact Or.inl ⟨i, j, hij, sub_sub_sub_cancel_right _ _ _⟩
        · exact Or.inr ⟨l, k, hkl.symm, sub_sub_sub_cancel_left _ _ _⟩)
    (fun v => by
      rw [hE1, h.mem_odd_iff]
      refine exists_congr fun i => exists_congr fun k => or_congr Iff.rfl ?_
      rw [neg_sub])
  have hdet : (Matrix.of fun i j => D.form (α i) (α j)).det ≠ 0 := by
    have e : (Matrix.of fun i j => D.form (α i) (α j)) = c • gramA K a b := by
      ext i j
      rw [Matrix.of_apply, hgram, Matrix.smul_apply, smul_eq_mul]
    rw [e, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ h.ne_zero) (det_gramA_ne_zero hab)
  exact ⟨α, IsBase.of_isReached hE0 hE1 hp h.ne_zero hgram
    (linearIndependent_of_det_gram_ne_zero D.form hdet) hreach⟩

/-- A root datum of type `B` with `n ≥ 1`, the root datum of `osp(2m + 1 | 2n)`, has a base with
Gram matrix a multiple of `gramB` and the node `n - 1` odd. -/
theorem IsTypeB.exists_isBase {m n : ℕ} {ε : Fin m → V} {δ : Fin n → V} {c : K}
    (h : D.IsTypeB m n ε δ c) (hn : 0 < n) :
    ∃ α : Fin (n + m) → V, D.IsBase α (gramB K m n) (parityAt (n + m) (n - 1)) := by
  let E : ZMod 2 → Set V := fun j => if j = 0 then D.even else D.odd
  have hE0 : E 0 = D.even := if_pos rfl
  have hE1 : E 1 = D.odd := if_neg (by decide)
  obtain ⟨α, hp, hgram, hreach⟩ := exists_isReached_gramB m n hn D.form c ε δ h.form_ε h.form_δ
    h.form_ε_δ (fun k i => by rw [D.form_symm, h.form_ε_δ]) E
    (fun v => by
      rw [hE0, h.mem_even_iff]
      exact or_congr (exists_isSign_smul_add_smul_iff ε v) (or_congr (exists_isSign_smul_iff ε v)
        (or_congr (exists_isSign_smul_add_smul_iff δ v) (exists_isSign_two_mul_smul_iff δ v))))
    (fun v => by
      rw [hE1, h.mem_odd_iff, or_comm]
      exact or_congr (exists_isSign_smul_add_smul_iff' ε δ v) (exists_isSign_smul_iff δ v))
  rw [hE0, hE1] at hreach
  -- the frame is linearly independent and lies in the span of the family
  have hmem : ∀ β ∈ D.even ∪ D.odd, β ∈ Submodule.span K (Set.range α) := by
    intro β hβ
    rcases hreach β hβ with hr | hr
    · exact hr.mem_span
    · exact neg_mem_iff.mp hr.mem_span
  let u : Fin m ⊕ Fin n → V := Sum.elim ε δ
  have hu : LinearIndependent K u := by
    refine linearIndependent_of_det_gram_ne_zero D.form ?_
    have e : (Matrix.of fun i j => D.form (u i) (u j)) =
        Matrix.diagonal (Sum.elim (fun _ => c) (fun _ => -c)) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp [u, h.form_ε, Matrix.diagonal_apply]
      · simp [u, h.form_ε_δ]
      · simp [u, D.form_symm (δ i), h.form_ε_δ]
      · simp [u, h.form_δ, Matrix.diagonal_apply]
    rw [e, Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rcases i with i | i
    · exact h.ne_zero
    · exact neg_ne_zero.mpr h.ne_zero
  have huα : ∀ i, u i ∈ Submodule.span K (Set.range α) := by
    rintro (i | k)
    · exact hmem _ (Or.inl ((h.mem_even_iff _).mpr
        (Or.inr (Or.inl ⟨i, 1, Or.inl rfl, (one_smul _ _).symm⟩))))
    · exact hmem _ (Or.inr ((h.mem_odd_iff _).mpr
        (Or.inl ⟨k, 1, Or.inl rfl, (one_smul _ _).symm⟩)))
  have hli : LinearIndependent K α := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    refine le_antisymm ?_ (finrank_range_le_card α)
    have hu' : LinearIndependent K
        (fun i => (⟨u i, huα i⟩ : Submodule.span K (Set.range α))) :=
      LinearIndependent.of_comp (Submodule.span K (Set.range α)).subtype hu
    have : FiniteDimensional K (Submodule.span K (Set.range α)) :=
      FiniteDimensional.span_of_finite K (Set.finite_range α)
    have h1 := hu'.fintype_card_le_finrank
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    rw [Fintype.card_fin, Set.finrank]
    omega
  exact ⟨α, IsBase.of_isReached hE0 hE1 hp h.ne_zero hgram hli (by rwa [hE0, hE1])⟩

end SuperRootDatum

end LieSuperalgebraB
