/-
Labelled categories with two columns are determined by the eigenvalues of the braiding.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledChains
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelFamilies
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.SmallLabels

/-!
# The label sets with two columns

The label sets `labelSet o false N 2`, with `3 ≤ N` in the ortho-symplectic and `2 ≤ N` in the
symplectic case, contain no row of three boxes, so that the classification of the fusion
categories does not cover them.

* `TubaWenzl.eigenvalue_ne_twoColumns`: the eigenvalues on `[2]` and `[1, 1]` differ.
* `TubaWenzl.Tower.IsLabelled.exists_columns_twoColumns`: the first column and the first row of
  a labelled category have the lengths `N` and `2`.
* `TubaWenzl.exists_equivalence_twoColumns`: two labelled categories with the same eigenvalues
  are braided equivalent.
-/

open CategoryTheory MonoidalCategory YoungDiagram KazhdanWenzl TensorCat

namespace TubaWenzl

universe w' w v u

variable {o : Bool} {N : ℕ}

/-- The diagrams needed in a label set with two columns. -/
theorem mem_twoColumns (hN : 2 ≤ N) (ho : o = true → 3 ≤ N) :
    twoRow ∈ labelSet o false N 2 ∧ twoCol ∈ labelSet o false N 2 ∧
      hookThree ∈ labelSet o false N 2 := by
  cases o <;>
    simp only [labelSet, Set.mem_ofPred_eq, colLen_eq_card, rowLen_eq_card, if_true,
      Bool.false_eq_true, if_false, forall_const] at ho ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    first
    | decide
    | exact le_trans (by decide) hN
    | exact le_trans (by decide) ho

/-- Outside the two smallest cases a label set with two columns contains `[2, 1, 1]`. -/
theorem twoColumns_cases (hN : 2 ≤ N) (ho : o = true → 3 ≤ N) :
    (o = true ∧ N = 3 ∨ o = false ∧ N = 2) ∨
      (hookThree ∈ labelSet o false N 2 ∧ threeCol ∈ labelSet o false N 2 ∧
        ofRowLens [2, 1, 1] (by decide) ∈ labelSet o false N 2) := by
  refine or_iff_not_imp_left.2 fun hne => ⟨(mem_twoColumns hN ho).2.2, ?_⟩
  cases o <;>
    simp only [labelSet, Set.mem_ofPred_eq, colLen_eq_card, rowLen_eq_card, if_true,
      Bool.false_eq_true, if_false, forall_const] at ho ⊢
  · have h : 3 ≤ N := by
      by_contra h
      exact hne (Or.inr ⟨rfl, by omega⟩)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first | decide | exact le_trans (by decide) h
  · have h : 4 ≤ N := by
      by_contra h
      exact hne (Or.inl ⟨rfl, by omega⟩)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first | decide | exact le_trans (by decide) h

/-- **The eigenvalues on `[2]` and `[1, 1]` differ** on a label set with two columns. -/
theorem eigenvalue_ne_twoColumns (hN : 2 ≤ N) (ho : o = true → 3 ≤ N) {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsTensor ℂ C]
    [IsSemisimple C] [BraidedCategory C] {Y : YoungDiagram → C}
    (h : IsBoxRuleLabelling (labelSet o false N 2) Y) {a b c : ℂ}
    (he : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) a b c) : a ≠ b := by
  obtain ⟨h₂, h₁₁, -⟩ := mem_twoColumns hN ho
  rcases twoColumns_cases hN ho with hs | hb
  · exact IsBoxRuleLabelling.eigenvalue_ne_of_small h hs h₂ h₁₁ he
  · exact IsBoxRuleLabelling.eigenvalue_ne ℂ h h₂ h₁₁ (Or.inr (Or.inl hb)) he

/-- The diagrams along the first column and row in a label set with two columns. -/
theorem chain_mem_twoColumns (hN : 2 ≤ N) (ho : o = true → 3 ≤ N) :
    colDiagram N ∈ labelSet o false N 2 ∧ colDiagram (N + 1) ∉ labelSet o false N 2 ∧
      (o = true → colHook (N - 1) ∉ labelSet o false N 2) ∧
      (o = false → colHook (N - 1) ∈ labelSet o false N 2) ∧
      (∀ j, colDiagram (j + 2) ∈ labelSet o false N 2 → colHook j ∈ labelSet o false N 2) ∧
      (∀ j, rowDiagram (j + 2) ∈ labelSet o false N 2 → rowHook j ∈ labelSet o false N 2) ∧
      rowDiagram 2 ∈ labelSet o false N 2 ∧ rowDiagram 3 ∉ labelSet o false N 2 ∧
      rowHook 1 ∈ labelSet o false N 2 := by
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, c, d⟩ := lengths_colDiagram N
    cases o <;> simp [labelSet, a, b, c]
  · obtain ⟨a, b, c, d⟩ := lengths_colDiagram (N + 1)
    cases o <;> simp [labelSet, a, b, c]
  · obtain ⟨a, b, c, d⟩ := lengths_colHook (N - 1)
    subst h
    simp [labelSet, a, b, c]
    omega
  · obtain ⟨a, b, c, d⟩ := lengths_colHook (N - 1)
    subst h
    simp [labelSet, a, c]
    omega
  · obtain ⟨a, b, c, -⟩ := lengths_colDiagram (j + 2)
    obtain ⟨a', b', c', -⟩ := lengths_colHook j
    cases o <;>
      simp only [labelSet, Set.mem_ofPred_eq, a, b, c, a', b', c', if_true, Bool.false_eq_true,
        if_false] at hj ⊢ <;> omega
  · obtain ⟨a, -, -, -⟩ := lengths_rowDiagram (j + 2)
    obtain ⟨a', -, c', d'⟩ := lengths_rowHook j
    cases o <;>
      simp only [labelSet, Set.mem_ofPred_eq, a, a', c', d', if_true, Bool.false_eq_true,
        if_false, forall_const] at hj ho ⊢ <;> omega
  · obtain ⟨a, -, c, d⟩ := lengths_rowDiagram 2
    cases o <;> simp [labelSet, a, c, d] <;> omega
  · obtain ⟨a, -, c, d⟩ := lengths_rowDiagram 3
    cases o <;> simp [labelSet, a, c, d]
  · obtain ⟨a, -, c, d⟩ := lengths_rowHook 1
    cases o <;> simp [labelSet, a, c, d] at ho ⊢ <;> omega

namespace Tower.IsLabelled

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] {Y : YoungDiagram → C} {P : Param ℂ}
  {T : Tower P fun n => End (lpow (Y oneBox) n)} {p : ExactPairing (Y oneBox) (Y oneBox)} {γ : ℂ}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- On the label set of the smallest ortho-symplectic case `q` is not `±1`. -/
theorem eta_ne_zero_of_small (c : T.IsLabelled p γ (labelSet true false 3 2)) (hγ : γ ^ 4 = 1)
    (hd : IsSelfDualityScalar ℂ (Y oneBox) (γ ^ 2 * P.d))
    (hP : P.d = 2 ∨ P.d = -4) : P.eta ≠ 0 := by
  intro hη
  obtain ⟨h₂, h₁₁, -⟩ := mem_twoColumns (o := true) (N := 3) (by omega) fun _ => le_rfl
  let := p
  obtain ⟨δ, E, F, hD, hδ, -⟩ := (IsBoxRuleLabelling.hasThreeSummandSquare ℂ c.labelling h₂
    h₁₁).exists_eigenDecomposition ℂ c.eigenvalues.1.2 c.eigenvalues.2.1.2 c.eigenvalues.2.2.2
  have hq := P.sq_q_of_eta_eq_zero hη
  have hqi : (P.q : ℂ)⁻¹ = P.q := (eq_inv_of_mul_eq_one_left hq).symm
  have hr := P.sq_r_of_eta_eq_zero hη
  have hri : (P.r : ℂ)⁻¹ = P.r := (eq_inv_of_mul_eq_one_left hr).symm
  refine IsBoxRuleLabelling.false_of_scalar_monodromy c.labelling (Or.inl ⟨rfl, rfl⟩)
    (σ := γ ^ 2) (e := P.d ^ 2) (by linear_combination hγ) ?_ ?_ ?_ hD.coev_braiding (hd.2 p)
  · rw [hri]
    linear_combination γ ^ 2 * P.d ^ 2 * ((P.r : ℂ) * P.r) * hγ + γ ^ 2 * P.d ^ 2 * hr
  · rcases hP with e | e <;> rw [e] <;> norm_num
  · refine hD.hom_ext ?_ ?_ ?_ <;>
      simp only [Category.assoc, hD.braiding_left, hD.swap.braiding_left, hD.braiding_cupcap,
        Linear.comp_smul, Linear.smul_comp, Category.id_comp, smul_smul] <;> congr 1
    · linear_combination γ ^ 2 * hq
    · rw [hqi]; linear_combination γ ^ 2 * hq
    · rw [hri]; linear_combination γ ^ 2 * hr

/-- **The first column and the first row have the lengths `N` and `2`.** -/
theorem exists_columns_twoColumns (c : T.IsLabelled p γ (labelSet o false N 2)) (hN : 2 ≤ N)
    (ho : o = true → 3 ≤ N) (hγ : γ ^ 4 = 1)
    (hd : IsSelfDualityScalar ℂ (Y oneBox) (γ ^ 2 * P.d)) :
    ∃ (C : Column P N) (R : Column P.transpose 2), P.shifted 1 ≠ 0 ∧
      P.transpose.shifted 1 ≠ 0 ∧ R.out 2 = 0 ∧ R.side 2 ≠ 0 ∧
      (o = true → C.side N = 0) ∧ (o = false → C.out N = 0 ∧ C.side N ≠ 0) := by
  obtain ⟨h₂, h₁₁, -⟩ := mem_twoColumns hN ho
  obtain ⟨mN, mN1, mS, mS', mH, mH', mR, mR3, mRh⟩ := chain_mem_twoColumns hN ho
  have hq2 := P.qz_two_ne_zero_of_sq_ne c.q_sq_ne
  obtain ⟨p', T', c'⟩ := c.exists_transpose
  obtain ⟨R, -, hR, hRo, -⟩ := exists_column_of_goodAt (c := c') le_rfl
    (show colDiagram 2 ∈ YoungDiagram.transpose ⁻¹' labelSet o false N 2 from mR) mH'
    (goodAt_of_forall_ne 2 fun j hj hj1 _ _ _ => by
      obtain rfl : j = 0 := by omega
      exact colVal_ne_up_one hj1)
  have hRo' := hRo mR3
  have hR' := hR mRh
  -- `q = ±1` leaves two loop values
  have hloop : P.eta = 0 → (P.transpose.shifted 1 = 0 → P.d = 2) ∧
      (P.transpose.shifted 1 ≠ 0 → P.d = -4) := fun hη => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [P.transpose_shifted, zpow_one, neg_one_mul, neg_eq_zero] at h
      obtain ⟨s, hs, -, hE⟩ := P.exists_sign_of_shifted_eq_zero h
      have e := hE 0
      rw [P.shifted_zero, show (0 : ℤ) - -1 = 1 from rfl, P.qz_one, mul_one] at e
      rcases hs with rfl | rfl
      · linear_combination e
      · exact absurd (by linear_combination e) P.d_ne
    · obtain ⟨-, e, -⟩ := R.symplectic_bound (P.qz_transpose_ne hq2) h hRo' hR'
      have hη' : P.transpose.eta = 0 := P.transpose_eta.trans hη
      rw [Param.transpose_d, P.transpose.qz_of_eta_eq_zero hη',
        show 2 * ((2 : ℕ) : ℤ) + 1 + 1 = ((2 * 3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul,
        sq, P.transpose.sq_q_of_eta_eq_zero hη', one_pow, mul_one] at e
      rw [e]
      norm_num
  have small : o = true ∧ N = 3 → P.eta ≠ 0 := fun ⟨h, h'⟩ hη => by
    subst h h'
    exact eta_ne_zero_of_small c hγ hd (by by_cases h : P.transpose.shifted 1 = 0 <;> simp_all)
      hη
  -- the commutation up to three boxes, as far as they are needed
  have good3 : ∀ m ≤ min N 3, ∀ hm, c.GoodAt m hm := by
    by_cases hη : P.eta = 0
    swap
    · exact fun m _ => goodAt_of_eta_ne_zero hη m
    rcases twoColumns_cases hN ho with (h | ⟨-, rfl⟩) | hb
    · exact absurd hη (small h)
    · exact fun m hm => goodAt_of_forall_ne 2 (fun j hj hj1 _ _ _ => by
        obtain rfl : j = 0 := by omega
        exact colVal_ne_up_one hj1) m (by omega)
    · exact fun m hm => goodAt_of_le_three h₂ h₁₁ (Or.inr (Or.inl hb)) m (by omega)
  have h1' : P.transpose.shifted 1 ≠ 0 := by
    intro h
    rw [P.transpose_shifted, zpow_one, neg_one_mul, neg_eq_zero] at h
    have h1 : P.shifted 1 ≠ 0 := by
      obtain ⟨s, hs, -, hE⟩ := P.exists_sign_of_shifted_eq_zero h
      rw [hE, show (1 : ℤ) - -1 = 2 from rfl]
      rcases hs with rfl | rfl <;> simpa using hq2
    obtain ⟨C₃, hs, hs', ho3, -⟩ := exists_column_of_goodAt (show 2 ≤ min N 3 by omega)
      (c.colDiagram_mem_of_le mN (min_le_left N 3)) mH good3
    rcases eq_or_lt_of_le hN with rfl | hlt
    · cases o
      · exact C₃.shifted_ne_of_symplectic hq2 h1 (ho3 mN1) (hs' (mS' rfl)) (by simpa using h)
      · exact absurd (ho rfl) (by norm_num)
    · exact (C₃.ne_zero_below hq2 h1 (n := 2) (by omega) (by omega)).2 (by simpa using h)
  have h1 : P.shifted 1 ≠ 0 := by
    have := Param.transpose_shifted_one_ne_of_symplectic R (P.qz_transpose_ne hq2) h1' hRo' hR'
    rw [Param.transpose_shifted, Param.transpose_shifted, neg_neg] at this
    exact fun h => this (by simp [h])
  obtain ⟨C, hs, hs', hco, -⟩ := exists_column_of_goodAt hN mN mH (c := c) (by
    by_cases hη : P.eta = 0
    swap
    · exact fun m _ => goodAt_of_eta_ne_zero hη m
    rcases twoColumns_cases hN ho with (h | ⟨-, rfl⟩) | hb
    · exact absurd hη (small h)
    · exact fun m hm => good3 m (by omega)
    · exact fun m _ => goodAt h₂ h₁₁ (Or.inr (Or.inl hb)) mH mH' h1 m)
  exact ⟨C, R, h1, h1', hRo', hR', fun h => hs (mS h), fun h => ⟨hco mN1, hs' (mS' h)⟩⟩

end Tower.IsLabelled

namespace Param

variable {P : Param ℂ}

/-- The vanishing of `[L]` and of none of the `[j]`, `j ≤ n`, with `L - n ≤ m + 1` and none of
the `[j]`, `j ≤ m`: then `q ^ 2` has order `L`. -/
theorem isPrimitiveRoot_sq_of_qz {L n m : ℕ} (hL : 1 ≤ L) (hz : P.qz L = 0)
    (hlo : ∀ j : ℕ, 1 ≤ j → j ≤ n → P.qz j ≠ 0) (hhi : ∀ j : ℕ, 1 ≤ j → j ≤ m → P.qz j ≠ 0)
    (hmn : L ≤ n + m + 1) : IsPrimitiveRoot ((P.q : ℂ) ^ 2) L := by
  obtain ⟨hf, -, -, hη⟩ := root_of_qz_eq_zero hL hz
  have hpow : ((P.q : ℂ) ^ 2) ^ L = 1 := by
    rw [← pow_mul, two_mul, pow_add, ← zpow_natCast, P.zpow_mul_zpow_of_qz_eq_zero hz]
  have hle := le_orderOf (n := L - 1) hf hη fun j hj hjL h => by
    rcases le_or_gt j n with hjn | hjn
    · exact hlo j hj hjn h
    · refine hhi (L - j) (by omega) (by omega) ?_
      have e := P.qz_add_of_qz_eq_zero hz (-(j : ℤ))
      rwa [qz_neg, h, neg_zero, mul_zero,
        show -(j : ℤ) + L = ((L - j : ℕ) : ℤ) by omega] at e
  have he : orderOf ((P.q : ℂ) ^ 2) = L :=
    le_antisymm (orderOf_le_of_pow_eq_one (by omega) hpow) (by omega)
  exact he ▸ IsPrimitiveRoot.orderOf _

/-- The powers of `q` given by both ends, in the orthogonal case. -/
theorem pow_eq_of_ends {q r : ℂ} {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hr : r = s * q ^ (N - 1))
    (hr0 : r ≠ 0) (hrow : -r⁻¹ = -q ^ 5) : s * q ^ (N + 4) = 1 := by
  rw [neg_inj] at hrow
  rw [show N + 4 = N - 1 + 5 by omega, pow_add, ← mul_assoc, ← hr, ← hrow, mul_inv_cancel₀ hr0]

/-- **The reference category of the parameters with the two lengths.** Up to a common sign of
`q`, `r` and `γ` the parameters are those of a model, and they satisfy the two bounds. -/
theorem exists_reference_twoColumns (hN : 2 ≤ N) (ho : o = true → 3 ≤ N) (hq : P.qz 2 ≠ 0)
    (C : Column P N) (R : Column P.transpose 2) (h1 : P.shifted 1 ≠ 0)
    (h1' : P.transpose.shifted 1 ≠ 0) (hRo : R.out 2 = 0) (hR : R.side 2 ≠ 0)
    (hCo : o = true → C.side N = 0) (hCs : o = false → C.out N = 0 ∧ C.side N ≠ 0) :
    ∃ (P₀ : Param ℂ) (s : ℂ), (s = 1 ∨ s = -1) ∧ (P₀.q : ℂ) = s * P.q ∧ (P₀.r : ℂ) = s * P.r ∧
      P₀.eta ≠ 0 ∧
      (∃ l, IsPrimitiveRoot ((P₀.q : ℂ) ^ 2) l ∧ 2 < l ∧ Bound o l N P₀.q P₀.r ∧
        Bound false l 2 P₀.q (-(P₀.r : ℂ)⁻¹)) ∧
      HasReference.{w', v, u} (labelSet o false N 2) P₀ := by
  obtain ⟨h₂, h₁₁, -⟩ := mem_twoColumns hN ho
  have hrow : -(P.r : ℂ)⁻¹ = -(P.q : ℂ) ^ 5 := row_r_symplectic R hq h1' hRo hR
  have hz5 := shifted_eq_zero_of_symplectic_row R hq h1' hRo hR
  obtain ⟨-, -, hqR⟩ := R.symplectic_bound (P.qz_transpose_ne hq) h1' hRo hR
  have hq5 : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → P.qz j ≠ 0 := fun j hj hj5 h => hqR j hj hj5 (by
    rw [transpose_qz, h, mul_zero, neg_zero])
  cases o
  · obtain ⟨hCo, hCs⟩ := hCs rfl
    obtain ⟨hr, hd, hqC⟩ := C.symplectic_bound hq h1 hCo hCs
    have h0 : P.shifted (-(2 * (N : ℤ) + 1)) = 0 := by
      rw [shifted, hd, hr, qz_neg, zpow_neg, inv_neg]
      ring
    obtain ⟨s, hs, -, hE⟩ := P.exists_sign_of_shifted_eq_zero h0
    have hz : P.qz ((2 * N + 6 : ℕ) : ℤ) = 0 := by
      rw [hE, show 2 * ((2 : ℕ) : ℤ) + 1 - -(2 * N + 1) = ((2 * N + 6 : ℕ) : ℤ) by
        push_cast; ring] at hz5
      rcases hs with rfl | rfl <;> simpa using hz5
    have hprim := isPrimitiveRoot_sq_of_qz (by omega) hz hqC hq5 (by omega)
    have hrn : (P.r : ℂ) = -(P.q : ℂ) ^ (2 * N + 1) := by
      rw [hr, ← zpow_natCast (P.q : ℂ) (2 * N + 1)]
      push_cast
      rfl
    obtain ⟨hd', hP⟩ := eq_symp C hq h1 hCo hCs
    refine ⟨P, 1, Or.inl rfl, (one_mul _).symm, (one_mul _).symm,
      (root_of_qz_eq_zero (by omega) hz).2.2.2,
      ⟨2 * N + 6, hprim, by omega, ⟨by omega, hrn⟩, ⟨by omega, hrow⟩⟩, ?_⟩
    rw [labelSet_false_false] at h₂ h₁₁ ⊢
    have hreg := isRegular_symplecticLabels (N := N) (M := 2) P
      (by rwa [show 2 * (N + 2 + 1) = 2 * N + 6 by ring]) ?_ hrn
    · refine (hasModel_of_isRegular hreg h₂ h₁₁ ?_).hasReference
      rw [hP]
      exact (BraidDatum.symp N P.q hd').exists_model
    · have hrow' : (P.r : ℂ)⁻¹ = (P.q : ℂ) ^ 5 := neg_inj.1 hrow
      calc (P.q : ℂ) ^ (2 * (N + 2 + 1)) = (P.q : ℂ) ^ (2 * N + 1) * (P.r : ℂ)⁻¹ := by
            rw [hrow', ← pow_add]
            ring_nf
        _ = -1 := by
            rw [show (P.q : ℂ) ^ (2 * N + 1) = -(P.r : ℂ) by rw [hrn, neg_neg], neg_mul,
              mul_inv_cancel₀ P.r.ne_zero]
  · have hside := hCo rfl
    obtain ⟨s, hs, -, hE⟩ :=
      P.exists_sign_of_shifted_eq_zero (C.shifted_eq_zero_of_orthogonal hq h1 hside)
    have hz : P.qz ((N + 4 : ℕ) : ℤ) = 0 := by
      rw [hE, show 2 * ((2 : ℕ) : ℤ) + 1 - (1 - N) = ((N + 4 : ℕ) : ℤ) by
        push_cast; ring] at hz5
      rcases hs with rfl | rfl <;> simpa using hz5
    have hprim := isPrimitiveRoot_sq_of_qz (by omega) hz
      (fun j hj hjN => C.qz_ne_zero hq h1 hj hjN) hq5 (by omega)
    have hodd : Odd N := by
      rcases N.even_or_odd with ⟨t, rfl⟩ | h
      swap
      · exact h
      rcases column_r_orthogonal C hq h1 hside with hr | ⟨h, -⟩
      swap
      · exact h
      have e := pow_eq_of_ends (N := t + t) (s := 1) (by omega) (by rw [one_mul]; exact hr)
        P.r.ne_zero hrow
      rw [one_mul, show t + t + 4 = 2 * (t + 2) by ring, pow_mul] at e
      have := Nat.le_of_dvd (by omega) (hprim.dvd_of_pow_eq_one _ e)
      omega
    have key : ∀ (q : ℂˣ) (h : 1 + qInt q (N - 1) ≠ 0) (s : ℂ),
        (s = 1 ∨ s = -1) → (q : ℂ) = s * P.q → (P.r : ℂ) = s * (q : ℂ) ^ (N - 1) →
        (Param.orth N q h).eta ≠ 0 ∧
          (∃ l, IsPrimitiveRoot (((Param.orth N q h).q : ℂ) ^ 2) l ∧ 2 < l ∧
            Bound true l N (Param.orth N q h).q (Param.orth N q h).r ∧
            Bound false l 2 (Param.orth N q h).q (-((Param.orth N q h).r : ℂ)⁻¹)) ∧
          HasReference.{w', v, u} (labelSet true false N 2) (Param.orth N q h) := by
      intro q h s hs hqs hr
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hsN : s ^ (N - 1) = 1 := by
        rcases hs with rfl | rfl
        · exact one_pow _
        · exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
      have e := pow_eq_of_ends (N := N) (s := s) (by omega) (q := P.q)
        (hr.trans (by rw [hqs, mul_pow, hsN, one_mul])) P.r.ne_zero hrow
      have hqL : (q : ℂ) ^ (N + 4) = 1 := by
        have hsL : s ^ (N + 4) = s := by
          rw [show N + 4 = N - 1 + (2 + 2 + 1) by omega, pow_add, hsN, one_mul, pow_succ, pow_add,
            sq, hs2, one_mul, one_mul]
        rw [hqs, mul_pow, hsL, e]
      have hq2 : (q : ℂ) ^ 2 = (P.q : ℂ) ^ 2 := by rw [hqs, mul_pow, sq s, hs2, one_mul]
      refine ⟨Param.eta_ne_zero (by omega) (P := Param.orth N q h)
        (show IsPrimitiveRoot ((q : ℂ) ^ 2) (N + 4) by rwa [hq2]), ⟨N + 4,
        (show IsPrimitiveRoot ((q : ℂ) ^ 2) (N + 4) by rwa [hq2]), by omega,
        ⟨by omega, by omega, Or.inl (Units.val_pow_eq_pow_val _ _)⟩, by omega, ?_⟩, ?_⟩
      · show -(((q ^ (N - 1) : ℂˣ)) : ℂ)⁻¹ = -(q : ℂ) ^ (2 * 2 + 1)
        rw [neg_inj, Units.val_pow_eq_pow_val]
        exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, show N - 1 + (2 * 2 + 1) = N + 4 by omega]; exact hqL)
      rw [labelSet_true_false] at h₂ h₁₁ ⊢
      refine (hasModel_of_isRegular (isRegular_orthoSymplecticLabels _ hodd (by omega) ?_ ?_)
        h₂ h₁₁ (BraidDatum.orth (by omega) q h).exists_model).hasReference
      · refine ⟨hqL, fun l hl => ?_⟩
        refine hprim.dvd_of_pow_eq_one l ?_
        rw [← hq2, ← pow_mul, mul_comm, pow_mul, show (q : ℂ) ^ l = 1 from hl, one_pow]
      · simp [Param.orth]
    rcases eq_orth_or_neg C hq h1 hside with ⟨h, hP⟩ | ⟨-, h, hP⟩
    · have hr : (P.r : ℂ) = (P.q : ℂ) ^ (N - 1) := by
        rw [congrArg Param.r hP]
        exact Units.val_pow_eq_pow_val _ _
      obtain ⟨hη, hb, href⟩ := key P.q h 1 (Or.inl rfl) (one_mul _).symm (by rw [one_mul]; exact hr)
      exact ⟨Param.orth N P.q h, 1, Or.inl rfl, (one_mul _).symm,
        by rw [one_mul, hr]; exact Units.val_pow_eq_pow_val _ _, hη, hb, href⟩
    · have hr : (P.r : ℂ) = -((-P.q : ℂˣ) : ℂ) ^ (N - 1) := by
        rw [congrArg Param.r hP, Param.neg_r, Units.val_neg]
        exact congrArg Neg.neg (Units.val_pow_eq_pow_val _ _)
      obtain ⟨hη, hb, href⟩ := key (-P.q) h (-1) (Or.inr rfl) (by simp) (by rw [neg_one_mul]; exact hr)
      refine ⟨Param.orth N (-P.q) h, -1, Or.inr rfl, by simp [Param.orth], ?_, hη, hb, href⟩
      rw [neg_one_mul, hr, neg_neg]
      exact Units.val_pow_eq_pow_val _ _

end Param

variable {A : Type w} [Ring A] {B : Set A}

/-- **The eigenvalues determine the categories with two columns.** -/
theorem exists_equivalence_twoColumns (hN : 2 ≤ N) (ho : o = true → 3 ≤ N)
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    {X' : YoungDiagram → 𝒞'.C} (hX : IsBoxRuleLabelling (labelSet o false N 2) X)
    (hX' : IsBoxRuleLabelling (labelSet o false N 2) X') {a b c : ℂ}
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c)
    (he' : HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) a b c) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
      IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ X' oneBox) := by
  obtain ⟨h₂, h₁₁, -⟩ := mem_twoColumns hN ho
  have hL : IsConnectedBelow (labelSet o false N 2) := .of_le mem_labelSet_of_le
  have := 𝒞.isTensor.toIsMultitensor
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := 𝒞.C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := 𝒞.C)
  obtain ⟨P, γ, p, T, hγ, hq, hT, -, -, heP, hd⟩ := exists_parameters_of_ne (k := ℂ) hX h₂ h₁₁ he
    (eigenvalue_ne_twoColumns hN ho hX he)
  have hlab : T.IsLabelled p γ (labelSet o false N 2) :=
    ⟨hX, hL, hT, fun h => by simp [h] at hγ, hq, heP⟩
  obtain ⟨C, R, h1, h1', hRo, hR, hCo, hCs⟩ := hlab.exists_columns_twoColumns hN ho hγ hd
  obtain ⟨P₀, s, hs, hq₀, hr₀, hη, -, href⟩ := Param.exists_reference_twoColumns.{0, v, u} hN ho
    (P.qz_two_ne_zero_of_sq_ne hq) C R h1 h1' hRo hR hCo hCs
  obtain ⟨ea, eb, ec⟩ := heP.unique he
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs2
  have ea₀ : s * γ * P₀.q = a := by rw [← ea, hq₀]; linear_combination γ * (P.q : ℂ) * hs2
  have eb₀ : -(s * γ) * (P₀.q : ℂ)⁻¹ = b := by
    rw [← eb, hq₀, mul_inv, hsi]; linear_combination -γ * (P.q : ℂ)⁻¹ * hs2
  have ec₀ : s * γ * (P₀.r : ℂ)⁻¹ = c := by
    rw [← ec, hr₀, mul_inv, hsi]; linear_combination γ * (P.r : ℂ)⁻¹ * hs2
  rw [← ea₀, ← eb₀, ← ec₀] at he he'
  refine exists_equivalence_of_eigenvalues hL hη (γ := s * γ) ?_ href (fun 𝒟 Z hZ => ?_)
    (fun 𝒟 Z hZ heZ hdZ => ?_) 𝒞 𝒞' hX hX' he he'
  · rw [mul_pow, hγ, mul_one]
    rcases hs with rfl | rfl <;> norm_num
  · have := 𝒟.isTensor.toIsMultitensor
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := 𝒟.C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := 𝒟.C)
    obtain ⟨a', b', c', he''⟩ :=
      (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hZ h₂ h₁₁).exists_hasEigenvalues ℂ
    obtain ⟨P', γ', -, -, h4, -, -, -, -, heP', hdP'⟩ := exists_parameters_of_ne (k := ℂ) hZ h₂ h₁₁
      he'' (eigenvalue_ne_twoColumns hN ho hZ he'')
    exact ⟨P', γ', h4, heP', hdP'⟩
  · have := 𝒟.isTensor.toIsMultitensor
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := 𝒟.C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := 𝒟.C)
    refine exists_powerTower_of_eigenvalues
      (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hZ h₂ h₁₁) P₀
      (by rw [mul_pow, hγ, mul_one]; rcases hs with rfl | rfl <;> norm_num)
      (fun e => eigenvalue_ne_twoColumns hN ho hZ heZ ?_) heZ hdZ
    have := P₀.q.ne_zero
    field_simp
    linear_combination e * (s * γ)

end TubaWenzl
