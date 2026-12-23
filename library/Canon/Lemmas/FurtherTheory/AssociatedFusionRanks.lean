/-
The labels of the fusion categories associated with orthogonal and symplectic groups, for all ranks.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusion.CompletedRule
import Canon.Lemmas.FurtherTheory.AssociatedFusion.MarkedLabels
import Canon.Lemmas.FurtherTheory.AssociatedFusion.SmallRules
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.OrthoSymplectic

/-!
# The labels of an associated fusion category

The simple objects of a finite Kauffman quotient at the parameters of a group are labelled by the
diagrams of section 6.2 of Tuba and Wenzl for some second rank, the generator by the one box.

* `FurtherTheory.AssociatedFusion.exists_labels_symplectic`: for `Sp(N)`; the order of `q ^ 2` is
  restricted by `order_ne_of_symplectic`, and `exists_marked_symplectic_odd` has the labels for odd
  order.
* `FurtherTheory.AssociatedFusion.exists_labels_orthogonal`: for `O(N)`; for two orthogonal bounds
  the diagram `[M - 1, 2, 1, …, 1]` of `N - 1` rows, missing in the source, is a label too.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl TubaWenzl

namespace FurtherTheory.AssociatedFusion

universe v u

section Roots

variable {q : ℂ} {l : ℕ}

/-- The `l`th power of `q` for `q ^ 2` of order `l`. -/
theorem pow_eq_or (hl : IsPrimitiveRoot (q ^ 2) l) : q ^ l = 1 ∨ q ^ l = -1 := by
  rw [← sq_eq_one_iff, ← pow_mul, mul_comm, pow_mul, hl.pow_eq_one]

/-- For even `l` it is `-1`. -/
theorem pow_eq_neg_one (hl : IsPrimitiveRoot (q ^ 2) l) (h0 : 0 < l) (hev : Even l) :
    q ^ l = -1 := by
  refine (pow_eq_or hl).resolve_left fun h => ?_
  obtain ⟨m, rfl⟩ := hev
  rw [← two_mul, pow_mul] at h
  exact hl.pow_ne_one_of_pos_of_lt (by omega) (by omega) h

/-- If it is `1`, then `q` has the order `l` too. -/
theorem isPrimitiveRoot_of_pow_eq_one (hl : IsPrimitiveRoot (q ^ 2) l) (h : q ^ l = 1) :
    IsPrimitiveRoot q l :=
  ⟨h, fun j hj => hl.dvd_of_pow_eq_one j (by rw [← pow_mul, mul_comm, pow_mul, hj, one_pow])⟩

end Roots

/-- The rows and columns of one box. -/
theorem lengths_oneBox : oneBox.rowLen 0 = 1 ∧ oneBox.rowLen 1 = 0 ∧ oneBox.colLen 0 = 1 ∧
    oneBox.colLen 1 = 0 := by
  rw [← Param.addRow_bot_eq_oneBox, rowLen_addRow Param.zero_mem_addRows_bot,
    rowLen_addRow Param.zero_mem_addRows_bot, colLen_addRow Param.zero_mem_addRows_bot,
    colLen_addRow Param.zero_mem_addRows_bot]
  simp [YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot]

/-- The labels with one box in the first two columns and rows of at most one box. -/
theorem orthoSymplecticLabels_one_one : orthoSymplecticLabels 1 1 = {⊥, oneBox} := by
  obtain ⟨a, b, c, d⟩ := lengths_oneBox
  ext μ
  refine ⟨fun h => YoungDiagram.eq_bot_or_eq_box_of_le_one (by have := h.1; omega) h.2, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨by simp [YoungDiagram.colLen_bot], by simp [YoungDiagram.rowLen_bot]⟩
  · exact ⟨by omega, by omega⟩

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [IsSemisimple D]
  {V : D} {q r : ℂ} {l N M : ℕ}

/-- The labels at the parameters of two symplectic bounds. -/
theorem exists_marked_symplectic
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hl : IsPrimitiveRoot (q ^ 2) (2 * (N + M + 1)))
    (hr : r = -q ^ (2 * N + 1)) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    HasMarkedLabels (symplecticLabels N M) V := by
  obtain ⟨a, b, c, d⟩ := lengths_oneBox
  have hq : q ≠ 0 := fun h0 => by
    have := hl.ne_zero (by omega)
    simp [h0] at this
  obtain ⟨P, hPq, hPr, -, hP⟩ := exists_param hK hq hd (one_pow 2)
  rw [one_mul] at hPq hPr
  have h := isRegular_symplecticLabels P (N := N) (M := M) (by rwa [hPq])
    (by rw [hPq]; exact pow_eq_neg_one hl (by omega) (even_two_mul _)) (by rw [hPq, hPr, hr])
  exact hP (h.isBoxRule two_ne_zero) ⟨by omega, by omega⟩

/-- The labels at the parameters of an odd orthogonal and a symplectic bound. -/
theorem exists_marked_orthoSymplectic
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) {γ : ℂ} (hγ : γ ^ 2 = 1)
    (hl : IsPrimitiveRoot (γ * q) (N + 2 * M)) (hr : γ * r = (γ * q) ^ (N - 1)) (hN : Odd N)
    (hM : 1 ≤ M) : HasMarkedLabels (orthoSymplecticLabels N M) V := by
  obtain ⟨a, b, c, d⟩ := lengths_oneBox
  have := hN.pos
  obtain ⟨P, hPq, hPr, -, hP⟩ :=
    exists_param hK (right_ne_zero_of_mul (hl.ne_zero (by omega))) hd hγ
  have h := isRegular_orthoSymplecticLabels P hN hM (by rwa [hPq]) (by rw [hPq, hPr, hr])
  exact hP (h.isBoxRule two_ne_zero) ⟨by omega, by omega⟩

/-- The labels at the parameters of a symplectic and an odd orthogonal bound. -/
theorem exists_marked_symplectic_odd
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hl : IsPrimitiveRoot (q ^ 2) (M + 2 * N)) (hM : Odd M)
    (hr : r = -q ^ (2 * N + 1)) (hN : 1 ≤ N) : HasMarkedLabels (orthoSymplecticLabels M N) V := by
  have := hM.pos
  have hq : q ≠ 0 := fun h0 => by
    have := hl.ne_zero (by omega)
    simp [h0] at this
  -- the sign that makes `-q⁻¹` a root of unity of this order
  have hε := pow_eq_or hl
  set ε := q ^ (M + 2 * N) with hεl
  have hε2 : ε ^ 2 = 1 := sq_eq_one_iff.2 hε
  have htq : -q⁻¹ - (-q⁻¹)⁻¹ = q - q⁻¹ := by rw [inv_neg, inv_inv]; ring
  have hγ : (-ε) * -q⁻¹ = ε * q⁻¹ := by ring
  obtain ⟨j, hj⟩ := hM
  have h1 : (ε * q⁻¹) ^ (M + 2 * N) = 1 := by
    rw [mul_pow, inv_pow, ← hεl, show M + 2 * N = 2 * (j + N) + 1 by omega, pow_succ, pow_mul, hε2,
      one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ hq)]
  have hl2 : IsPrimitiveRoot ((ε * q⁻¹) ^ 2) (M + 2 * N) := by
    rw [mul_pow, hε2, one_mul, inv_pow]
    exact hl.inv
  refine exists_marked_orthoSymplectic (q := -q⁻¹) (r := r) (γ := -ε)
    (by rwa [htq]) (by rwa [htq]) (by rw [neg_sq, hε2]) ?_ ?_ ⟨j, hj⟩ hN
  · rw [hγ]
    exact isPrimitiveRoot_of_pow_eq_one hl2 h1
  · rw [hγ, hr, neg_mul_neg, mul_pow, inv_pow, hj, Nat.add_sub_cancel, pow_mul ε, hε2, one_pow,
      one_mul]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, ← pow_add, show 2 * N + 1 + 2 * j = M + 2 * N by omega, ← hεl, ← sq, hε2]

/-- The labels at the parameters of two orthogonal bounds. -/
theorem exists_marked_orthogonal
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) {γ : ℂ} (hγ : γ ^ 2 = 1)
    (hl : IsPrimitiveRoot ((γ * q) ^ 2) (N + M - 2)) (hr : γ * r = (γ * q) ^ (N - 1))
    (hs : Even M → (γ * q) ^ (N + M - 2) = -1) (hN : 3 ≤ N) (hM : 3 ≤ M) :
    HasMarkedLabels (completedLabels N M) V := by
  obtain ⟨a, b, c, d⟩ := lengths_oneBox
  have hq : q ≠ 0 := fun h0 => by
    have := hl.ne_zero (by omega)
    simp [h0] at this
  obtain ⟨P, hPq, hPr, -, hP⟩ := exists_param hK hq hd hγ
  obtain ⟨Γ, f, hΓ⟩ := exists_completedRule (P := P) two_ne_zero hN hM (by rwa [hPq])
    (by rw [hPq, hPr, hr]) (by rwa [hPq])
  exact hP hΓ (Or.inl ⟨by omega, by omega⟩)

/-- For `r ^ 2 = 1` and loop value one the labels are those of at most one box. -/
theorem exists_marked_orthogonalOne (hq : q ≠ 0) (hr : r ^ 2 = 1)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) :
    HasMarkedLabels {⊥, oneBox} V := by
  have hd : 1 + (r - r⁻¹) / (q - q⁻¹) = 1 := by
    rw [inv_eq_of_mul_eq_one_right (show r * r = 1 by rw [← sq, hr]), sub_self, zero_div, add_zero]
  obtain ⟨P, -, -, hPd, hP⟩ := exists_param hK hq (hd.trans_ne one_ne_zero) (one_pow 2)
  obtain ⟨Γ, f, hΓ⟩ := exists_isBoxRule_orthogonalOne (P := P) (hPd.trans hd)
  exact hP hΓ (Or.inr rfl)

/-- The kink value of a quotient with a nonzero loop value is not `q⁻¹`. -/
theorem ne_inv (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) :
    r ≠ q⁻¹ := fun e => hd <| by
  have h : q - q⁻¹ ≠ 0 := fun h => hq2 (by
    rw [sq]; nth_rw 2 [sub_eq_zero.1 h]; exact mul_inv_cancel₀ hq)
  rw [e, inv_inv, ← neg_sub q, neg_div, div_self h, add_neg_cancel]

/-- With a nonzero loop value at the parameters of `Sp(N)` the order of `q ^ 2` is not `2 N + 2`. -/
theorem order_ne_of_symplectic (hl : IsPrimitiveRoot (q ^ 2) l)
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hr : r = -q ^ (2 * N + 1)) : l ≠ 2 * (N + 1) := by
  rintro rfl
  have hq : q ≠ 0 := fun h0 => by
    have := hl.ne_zero (by omega)
    simp [h0] at this
  refine ne_inv hq (hl.ne_one (by omega)) hd (eq_inv_of_mul_eq_one_left ?_)
  rw [hr, neg_mul, ← pow_succ, show 2 * N + 1 + 1 = 2 * (N + 1) by omega,
    pow_eq_neg_one hl (by omega) (even_two_mul _), neg_neg]

/-- A quotient at `r = q` has infinitely many classes of simple objects. -/
theorem infinite_simpleClasses (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) q (1 + (q - q⁻¹) / (q - q⁻¹))) :
    ¬ (GrothendieckRing.simpleClasses D).Finite := fun hfin => by
  have h : q - q⁻¹ ≠ 0 := fun h => hq2 (by
    rw [sq]; nth_rw 2 [sub_eq_zero.1 h]; exact mul_inv_cancel₀ hq)
  have h2 : 1 + (q - q⁻¹) / (q - q⁻¹) = 2 := by rw [div_self h]; norm_num
  have hd : 1 + (q - q⁻¹) / (q - q⁻¹) ≠ 0 := by rw [h2]; norm_num
  obtain ⟨P, hPq, hPr, hPd, hP⟩ := exists_param hK hq hd (one_pow 2)
  rw [one_mul] at hPq hPr
  obtain ⟨Γ, S, f, hS, hbox, hΓ⟩ := exists_isBoxRule_orthogonalTwo
    (Units.ext (hPr.trans hPq.symm)) (hPd.trans h2) (by rwa [hPq])
  have := isTensor_of_quotient hK hq hd
  exact hS ((hP hΓ hbox).finite hfin)

/-- The labels for `Sp(N)`. -/
theorem exists_labels_symplectic (hN : 1 ≤ N) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hNl : 2 * N < l) (hr : r = -q ^ (2 * N + 1))
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) :
    ∃ (M : ℕ) (S : Set YoungDiagram), (S = symplecticLabels N M ∨ S = orthoSymplecticLabels M N) ∧
      HasMarkedLabels S V := by
  rcases Nat.even_or_odd l with ⟨m, rfl⟩ | hodd
  · have hm : 1 ≤ m - N - 1 := by
      have := order_ne_of_symplectic hl hd hr
      omega
    exact ⟨m - N - 1, _, Or.inl rfl, exists_marked_symplectic hK hd
      (by rwa [show 2 * (N + (m - N - 1) + 1) = m + m by omega]) hr hN hm⟩
  · obtain ⟨M, rfl⟩ : ∃ M, l = M + 2 * N := ⟨l - 2 * N, by omega⟩
    exact ⟨M, _, Or.inr rfl, exists_marked_symplectic_odd hK hd hl
      ((Nat.odd_add.1 hodd).2 (even_two_mul N)) hr hN⟩

/-- The labels for `O(N)`. For `N ≠ 1` the values `q` and `-q⁻¹` of `r`, those of `O(2)`, are left
out. -/
theorem exists_labels_orthogonal_of_ne (hN : 1 ≤ N) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hNl : N ≤ l)
    (hr : r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)) (hne : N ≠ 1 → r ≠ q ∧ r ≠ -q⁻¹)
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) :
    ∃ (M : ℕ) (S : Set YoungDiagram), (S = completedLabels N M ∨ S = orthoSymplecticLabels N M) ∧
      HasMarkedLabels S V := by
  have hq : q ≠ 0 := fun h0 => by
    have := hl.ne_zero (by omega)
    simp [h0] at this
  obtain ⟨γ, hγ, hγr, hγo⟩ : ∃ γ : ℂ, γ ^ 2 = 1 ∧ γ * r = (γ * q) ^ (N - 1) ∧
      (Odd N ∨ γ = 1) := by
    rcases hr with rfl | ⟨ho, rfl⟩
    · exact ⟨1, one_pow 2, by rw [one_mul, one_mul], Or.inr rfl⟩
    · refine ⟨-1, by norm_num, ?_, Or.inl ho⟩
      obtain ⟨j, rfl⟩ := ho
      rw [Nat.add_sub_cancel, neg_mul_neg, one_mul, neg_one_mul, (even_two_mul j).neg_pow]
  have hl' : IsPrimitiveRoot ((γ * q) ^ 2) l := by rwa [mul_pow, hγ, one_mul]
  have hrq : r * q = (γ * q) ^ N := by
    rw [← Nat.sub_add_cancel hN, pow_succ, ← hγr]
    linear_combination -(r * q) * hγ
  rcases eq_or_ne N 1 with rfl | h1
  · refine ⟨1, _, Or.inr rfl, orthoSymplecticLabels_one_one ▸ exists_marked_orthogonalOne hq ?_ hK⟩
    rcases hr with rfl | ⟨-, rfl⟩ <;> norm_num
  have hq2 := hl.ne_one (by omega)
  rcases eq_or_ne N 2 with rfl | h2
  · obtain rfl : γ = 1 := hγo.resolve_left (by decide)
    exact absurd (by simpa using hγr) (hne h1).1
  by_cases hc : Odd N ∧ (γ * q) ^ l = 1
  · obtain ⟨hNo, hc⟩ := hc
    have hlo : Odd l := by
      by_contra h
      have := pow_eq_neg_one hl' (by omega) (Nat.not_odd_iff_even.1 h)
      rw [hc] at this
      norm_num at this
    obtain ⟨i, rfl⟩ := hNo
    obtain ⟨j, rfl⟩ := hlo
    have hM : 1 ≤ j - i := by
      by_contra hlt
      obtain rfl : i = j := by omega
      exact ne_inv hq hq2 hd (eq_inv_of_mul_eq_one_left (hrq.trans hc))
    refine ⟨j - i, _, Or.inr rfl, exists_marked_orthoSymplectic hK hd hγ ?_ hγr ⟨i, rfl⟩ hM⟩
    rw [show 2 * i + 1 + 2 * (j - i) = 2 * j + 1 by omega]
    exact isPrimitiveRoot_of_pow_eq_one hl' hc
  · have hs : Even (l + 2 - N) → (γ * q) ^ l = -1 := fun ⟨i, hi⟩ => by
      rcases Nat.even_or_odd l with he | ⟨j, hj⟩
      · exact pow_eq_neg_one hl' (by omega) he
      · exact (pow_eq_or hl').resolve_left fun h => hc ⟨⟨j + 1 - i, by omega⟩, h⟩
    rcases eq_or_lt_of_le hNl with rfl | hlt
    · refine absurd ?_ (hne h1).2
      rw [neg_inv]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_neg, hrq, hs ⟨1, by omega⟩, neg_neg]
    · refine ⟨l + 2 - N, _, Or.inl rfl, exists_marked_orthogonal hK hd hγ ?_ hγr ?_
        (by omega) (by omega)⟩ <;> rwa [show N + (l + 2 - N) - 2 = l by omega]

/-- The labels for `O(N)` of a quotient with finitely many classes of simple objects. -/
theorem exists_labels_orthogonal (hN : 1 ≤ N) (hfin : (GrothendieckRing.simpleClasses D).Finite)
    (hl : IsPrimitiveRoot (q ^ 2) l) (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hNl : N ≤ l)
    (hr : r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1))
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) :
    ∃ (M : ℕ) (S : Set YoungDiagram), (S = completedLabels N M ∨ S = orthoSymplecticLabels N M) ∧
      HasMarkedLabels S V := by
  refine exists_labels_orthogonal_of_ne hN hl hd hNl hr (fun h1 => ?_) hK
  have hq : q ≠ 0 := fun h0 => by
    have := hl.ne_zero (by omega)
    simp [h0] at this
  have hq2 := hl.ne_one (by omega)
  refine ⟨fun e => infinite_simpleClasses hq hq2 (by rwa [e] at hK) hfin, fun e => ?_⟩
  have htq : -q⁻¹ - (-q⁻¹)⁻¹ = q - q⁻¹ := by rw [inv_neg, inv_inv]; ring
  rw [e, ← htq] at hK
  exact infinite_simpleClasses (neg_ne_zero.2 (inv_ne_zero hq))
    (by rwa [neg_sq, inv_pow, ne_eq, inv_eq_one]) hK hfin

end FurtherTheory.AssociatedFusion
