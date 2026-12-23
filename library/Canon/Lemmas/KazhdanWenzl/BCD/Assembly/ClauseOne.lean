/-
The parameters of a labelled category are allowed, from the first column and the first row.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Classical
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Fusion
import Canon.Lemmas.KazhdanWenzl.BCD.Parameters
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Bounds
import Canon.Lemmas.KazhdanWenzl.YoungChains

/-!
# The eigenvalues of a labelled category are those of allowed parameters

* `TubaWenzl.HasChain`: the data along the first column, or along the first row for the
  transposed parameters, of every length that occurs among the labels, with what its last step
  says about the two diagrams after it.
* `TubaWenzl.exists_hasFamilyData_orthogonal`, `TubaWenzl.exists_hasFamilyData_symplectic`: for
  the diagrams of `O(N)` and `Sp(2N)` the eigenvalues and the self-duality scalar are those of
  the family.
* `TubaWenzl.exists_isFusionTriple`: for the three fusion label sets they are those of a fusion
  triple.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory YoungDiagram KazhdanWenzl TensorCat

universe v u

/-- For every length `N` of a diagram `c N` in `S` there are the data of a first column for `P`,
once `N ≤ 3` or `[y + 1] ≠ 0`; at the end the side weight vanishes exactly when `h (N - 1)` is
not in `S`, and the weight to `c (N + 1)` vanishes if this is not in `S`. -/
def HasChain {k : Type*} [Field k] (S : Set YoungDiagram) (P : Param k)
    (c h : ℕ → YoungDiagram) : Prop :=
  ∀ N, 2 ≤ N → c N ∈ S → (N ≤ 3 ∨ P.shifted 1 ≠ 0) → ∃ C : Column P N,
    (h (N - 1) ∉ S → C.side N = 0) ∧ (h (N - 1) ∈ S → C.side N ≠ 0) ∧
      (c (N + 1) ∉ S → C.out N = 0)

section Diagrams

/-- A column with boxes exactly in the rows below `n` has length `n`. -/
theorem colLen_eq_of_forall {μ : YoungDiagram} {j n : ℕ} (h : ∀ i, (i, j) ∈ μ ↔ i < n) :
    μ.colLen j = n :=
  eq_of_forall_lt_iff fun i => mem_iff_lt_colLen.symm.trans (h i)

/-- A row with boxes exactly in the columns below `n` has length `n`. -/
theorem rowLen_eq_of_forall {μ : YoungDiagram} {i n : ℕ} (h : ∀ j, (i, j) ∈ μ ↔ j < n) :
    μ.rowLen i = n :=
  eq_of_forall_lt_iff fun j => mem_iff_lt_rowLen.symm.trans (h j)

/-- The lengths of the first two columns and rows of a column. -/
theorem lengths_colDiagram (n : ℕ) :
    (colDiagram n).colLen 0 = n ∧ (colDiagram n).colLen 1 = 0 ∧
      (colDiagram n).rowLen 0 = min n 1 ∧ (colDiagram n).rowLen 1 = min (n - 1) 1 := by
  refine ⟨colLen_eq_of_forall fun i => ?_, colLen_eq_of_forall fun i => ?_,
    rowLen_eq_of_forall fun i => ?_, rowLen_eq_of_forall fun i => ?_⟩ <;>
      simp only [mem_colDiagram, true_and, one_ne_zero, false_and, Nat.not_lt_zero] <;> omega

/-- The lengths of the first two columns and rows of the diagram `(2, 1 ^ n)`. -/
theorem lengths_colHook (n : ℕ) :
    (colHook n).colLen 0 = n + 1 ∧ (colHook n).colLen 1 = 1 ∧
      (colHook n).rowLen 0 = 2 ∧ (colHook n).rowLen 1 = min n 1 := by
  refine ⟨colLen_eq_of_forall fun i => ?_, colLen_eq_of_forall fun i => ?_,
    rowLen_eq_of_forall fun i => ?_, rowLen_eq_of_forall fun i => ?_⟩ <;>
      simp only [mem_colHook, Prod.mk.injEq, true_and, and_true, one_ne_zero, zero_ne_one,
        and_false, false_and, or_false, false_or] <;> omega

/-- The lengths of the first two columns and rows of a row. -/
theorem lengths_rowDiagram (n : ℕ) :
    (rowDiagram n).rowLen 0 = n ∧ (rowDiagram n).rowLen 1 = 0 ∧
      (rowDiagram n).colLen 0 = min n 1 ∧ (rowDiagram n).colLen 1 = min (n - 1) 1 := by
  simpa only [rowDiagram, rowLen_transpose, colLen_transpose] using lengths_colDiagram n

/-- The lengths of the first two columns and rows of the diagram `(n + 1, 1)`. -/
theorem lengths_rowHook (n : ℕ) :
    (rowHook n).rowLen 0 = n + 1 ∧ (rowHook n).rowLen 1 = 1 ∧
      (rowHook n).colLen 0 = 2 ∧ (rowHook n).colLen 1 = min n 1 := by
  simpa only [rowHook, rowLen_transpose, colLen_transpose] using lengths_colHook n

end Diagrams

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {X : YoungDiagram → C} {P : Param ℂ} {γ : ℂ}

/-- **The parameters for the diagrams of `O(N)`.** -/
theorem exists_hasFamilyData_orthogonal {N : ℕ} (hN : 3 ≤ N)
    (hcol : HasChain (permissibleOrthogonal N) P colDiagram colHook)
    (hrow : HasChain (permissibleOrthogonal N) P.transpose rowDiagram rowHook)
    (hγ : γ ^ 4 = 1) (hq : (P.q : ℂ) ^ 2 ≠ -1)
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol)
      (γ * P.q) (-γ * (P.q : ℂ)⁻¹) (γ * (P.r : ℂ)⁻¹))
    (hd : IsSelfDualityScalar ℂ (X oneBox) (γ ^ 2 * P.d)) :
    ∃ (q : ℂˣ) (γ' : ℂ), IsClassicalValue (q : ℂ) ∧ γ' ^ 4 = 1 ∧
      HasFamilyData 1 (N - 1) X q γ' := by
  have h2 := P.qz_two_ne_zero_of_sq_ne hq
  have hr : ∀ M, rowDiagram M ∈ permissibleOrthogonal N := fun M => by
    obtain ⟨-, -, a, b⟩ := lengths_rowDiagram M
    show _ + _ ≤ N
    omega
  obtain ⟨R₃, -⟩ := hrow 3 (by norm_num) (hr 3) (Or.inl le_rfl)
  have h1 := P.shifted_one_ne R₃ le_rfl h2
  obtain ⟨Cn, hside, -, -⟩ := hcol N (by omega) (by
    obtain ⟨a, b, -, -⟩ := lengths_colDiagram N
    show _ + _ ≤ N
    omega) (Or.inr h1)
  have hs : Cn.side N = 0 := hside fun h => by
    obtain ⟨a, b, -, -⟩ := lengths_colHook (N - 1)
    replace h : (colHook (N - 1)).colLen 0 + (colHook (N - 1)).colLen 1 ≤ N := h
    omega
  have h1' := Param.transpose_shifted_one_ne_of_orthogonal Cn hN h2 h1 hs
  have hgen := P.q_generic (Param.qz_ne_zero_of_rows h2 h1'
    fun M hM => (hrow M (by omega) (hr M) (Or.inr h1')).nonempty)
  have hcl : IsClassicalValue (P.q : ℂ) :=
    hgen.imp (fun h => by rw [h, Units.val_one])
      (Or.imp_left fun h => by rw [h, Units.val_neg, Units.val_one])
  rcases Param.eq_orth_or_neg Cn h2 h1 hs with ⟨h, hP⟩ | ⟨-, h, hP⟩
  · have hr' : (P.r : ℂ) = 1 * (P.q : ℂ) ^ (N - 1) := by
      rw [congrArg Param.r hP, one_mul]
      exact Units.val_pow_eq_pow_val _ _
    have hd' : P.d = 1 + 1 * qInt P.q (N - 1) := by
      rw [congrArg Param.d hP, one_mul]
      rfl
    exact ⟨P.q, γ, hcl, hγ, by rwa [← hr'], by rwa [← hd']⟩
  · have hr' : (P.r : ℂ) = -(1 * ((-P.q : ℂˣ) : ℂ) ^ (N - 1)) := by
      rw [congrArg Param.r hP, one_mul, Param.neg_r, Units.val_neg]
      exact congrArg Neg.neg (Units.val_pow_eq_pow_val _ _)
    have hd' : P.d = 1 + 1 * qInt (-P.q) (N - 1) := by
      rw [congrArg Param.d hP, one_mul]
      rfl
    refine ⟨-P.q, -γ, ?_, ?_, ?_, ?_⟩
    · rw [Units.val_neg]
      exact neg_one_or_not_isOfFinOrder hcl
    · rw [Even.neg_pow (by decide), hγ]
    · convert he using 1
      · rw [Units.val_neg, neg_mul_neg]
      · rw [Units.val_neg, inv_neg]; ring
      · rw [hr', inv_neg]; ring
    · rw [neg_sq, ← hd']
      exact hd

/-- **The parameters for the diagrams of `Sp(2N)`.** -/
theorem exists_hasFamilyData_symplectic {N : ℕ} (hN : 2 ≤ N)
    (hcol : HasChain (permissibleSymplectic N) P colDiagram colHook)
    (hrow : HasChain (permissibleSymplectic N) P.transpose rowDiagram rowHook)
    (hγ : γ ^ 4 = 1) (hq : (P.q : ℂ) ^ 2 ≠ -1)
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol)
      (γ * P.q) (-γ * (P.q : ℂ)⁻¹) (γ * (P.r : ℂ)⁻¹))
    (hd : IsSelfDualityScalar ℂ (X oneBox) (γ ^ 2 * P.d)) :
    ∃ (q : ℂˣ) (γ' : ℂ), IsClassicalValue (q : ℂ) ∧ γ' ^ 4 = 1 ∧
      HasFamilyData (-1) (2 * N + 1) X q γ' := by
  have h2 := P.qz_two_ne_zero_of_sq_ne hq
  have hr : ∀ M, rowDiagram M ∈ permissibleSymplectic N := fun M => by
    obtain ⟨-, -, a, -⟩ := lengths_rowDiagram M
    show _ ≤ N
    omega
  obtain ⟨R₃, -⟩ := hrow 3 (by norm_num) (hr 3) (Or.inl le_rfl)
  have h1 := P.shifted_one_ne R₃ le_rfl h2
  obtain ⟨Cn, -, hside, hout⟩ := hcol N hN (lengths_colDiagram N).1.le (Or.inr h1)
  have hs : Cn.side N ≠ 0 := hside (by
    obtain ⟨a, -, -, -⟩ := lengths_colHook (N - 1)
    show _ ≤ N
    omega)
  have ho : Cn.out N = 0 := hout fun h => by
    obtain ⟨a, -, -, -⟩ := lengths_colDiagram (N + 1)
    replace h : (colDiagram (N + 1)).colLen 0 ≤ N := h
    omega
  have h1' := Param.transpose_shifted_one_ne_of_symplectic Cn h2 h1 ho hs
  have hgen := P.q_generic (Param.qz_ne_zero_of_rows h2 h1'
    fun M hM => (hrow M (by omega) (hr M) (Or.inr h1')).nonempty)
  have hcl : IsClassicalValue (P.q : ℂ) :=
    hgen.imp (fun h => by rw [h, Units.val_one])
      (Or.imp_left fun h => by rw [h, Units.val_neg, Units.val_one])
  obtain ⟨h, hP⟩ := Param.eq_symp Cn h2 h1 ho hs
  have hr' : (P.r : ℂ) = -1 * (P.q : ℂ) ^ (2 * N + 1) := by
    rw [congrArg Param.r hP, neg_one_mul]
    exact congrArg Neg.neg (Units.val_pow_eq_pow_val _ _)
  have hd' : P.d = 1 + -1 * qInt P.q (2 * N + 1) := by
    rw [congrArg Param.d hP, neg_one_mul, ← sub_eq_add_neg]
    rfl
  exact ⟨P.q, γ, hcl, hγ, by rwa [← hr'], by rwa [← hd']⟩

/-- A parameter pair with `γ ^ 4 = 1` as a fusion triple with the same eigenvalues. -/
theorem exists_isFusionTriple_of_pair {S : Set YoungDiagram} {Y Y₂ Y₁₁ : C} {q r : ℂ}
    (h : IsFusionParameter S q r ∧ IsOfFinOrder q ∧ q ≠ 1 ∧ q ≠ -1 ∧
      ∃ n : ℤ, r = q ^ n ∨ r = -q ^ n)
    (hγ : γ ^ 4 = 1) (he : HasEigenvalues Y Y₂ Y₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) :
    ∃ q' r' γ' : ℂ, IsFusionTriple S q' r' γ' ∧
      HasEigenvalues Y Y₂ Y₁₁ (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹) := by
  obtain ⟨hp, hf, h1, hm1, n, hn⟩ := h
  obtain ⟨s, hs, hsγ⟩ := exists_normalised_sign hγ
  rcases hs with rfl | rfl
  · rw [one_mul] at hsγ
    exact ⟨q, r, γ, ⟨hsγ, hf, h1, hm1, ⟨n, hn⟩, Or.inl hp⟩, he⟩
  · rw [neg_one_mul] at hsγ
    refine ⟨-q, -r, -γ, ⟨hsγ, ?_, fun h => hm1 (by rw [← neg_neg q, h]), fun h => h1 (by
      rw [← neg_neg q, h, neg_neg]), ⟨n, ?_⟩, Or.inr (by rwa [neg_neg, neg_neg])⟩, ?_⟩
    · obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
      exact isOfFinOrder_iff_pow_eq_one.2
        ⟨2 * m, by omega, by rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, e, one_pow]⟩
    · rcases n.even_or_odd with hev | hod
      · rw [hev.neg_zpow]
        rcases hn with e | e
        exacts [Or.inr (by rw [e]), Or.inl (by rw [e, neg_neg])]
      · rw [hod.neg_zpow, neg_neg]
        rcases hn with e | e
        exacts [Or.inl (by rw [e]), Or.inr (by rw [e, neg_neg])]
    · convert he using 1 <;> simp [inv_neg]

/-- **The parameters for the three fusion label sets.** -/
theorem exists_isFusionTriple {N M : ℕ} {S : Set YoungDiagram}
    (hS : S = orthogonalLabels N M ∨ S = orthoSymplecticLabels N M ∨ S = symplecticLabels N M)
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ S)
    (hcol : HasChain S P colDiagram colHook) (hrow : HasChain S P.transpose rowDiagram rowHook)
    (hγ : γ ^ 4 = 1) (hq : (P.q : ℂ) ^ 2 ≠ -1)
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol)
      (γ * P.q) (-γ * (P.q : ℂ)⁻¹) (γ * (P.r : ℂ)⁻¹)) :
    ∃ q r γ' : ℂ, IsFusionTriple S q r γ' ∧
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ' * q) (-γ' * q⁻¹) (γ' * r⁻¹) := by
  refine exists_isFusionTriple_of_pair ?_ hγ he
  have h2 := P.qz_two_ne_zero_of_sq_ne hq
  obtain ⟨R₃, -⟩ := hrow 3 (by norm_num) (h3 _ (card_rowDiagram 3)) (Or.inl le_rfl)
  have h1 := P.shifted_one_ne R₃ le_rfl h2
  have hN : 3 ≤ N := by
    obtain ⟨a, b, c, d⟩ := lengths_colDiagram 3
    have := h3 _ (card_colDiagram 3)
    rcases hS with rfl | rfl | rfl <;>
      simp only [orthogonalLabels, orthoSymplecticLabels, symplecticLabels, Set.mem_ofPred_eq,
        a, b, c, d] at this <;> omega
  have hM : 3 ≤ M := by
    obtain ⟨a, b, c, d⟩ := lengths_rowDiagram 3
    have := h3 _ (card_rowDiagram 3)
    rcases hS with rfl | rfl | rfl <;>
      simp only [orthogonalLabels, orthoSymplecticLabels, symplecticLabels, Set.mem_ofPred_eq,
        a, b, c, d] at this <;> omega
  obtain ⟨hc0, hc1, hc2, hc3⟩ := lengths_colDiagram N
  obtain ⟨hd0, hd1, hd2, hd3⟩ := lengths_colDiagram (N + 1)
  obtain ⟨hh0, hh1, hh2, hh3⟩ := lengths_colHook (N - 1)
  obtain ⟨hr0, hr1, hr2, hr3⟩ := lengths_rowDiagram M
  obtain ⟨hs0, hs1, hs2, hs3⟩ := lengths_rowDiagram (M + 1)
  obtain ⟨hk0, hk1, hk2, hk3⟩ := lengths_rowHook (M - 1)
  have mem : colDiagram N ∈ S ∧ rowDiagram M ∈ S := by
    rcases hS with rfl | rfl | rfl <;>
      simp only [orthogonalLabels, orthoSymplecticLabels, symplecticLabels, Set.mem_ofPred_eq,
        hc0, hc1, hc2, hc3, hr0, hr1, hr2, hr3] <;> omega
  obtain ⟨Cn, hside, hside', hout⟩ := hcol N (by omega) mem.1 (Or.inr h1)
  rcases hS with rfl | rfl | rfl <;>
    simp only [orthogonalLabels, orthoSymplecticLabels, symplecticLabels, Set.mem_ofPred_eq,
      hd0, hd1, hd2, hd3, hh0, hh1, hh2, hh3] at hside hside' hout
  · have hs := hside (by omega)
    obtain ⟨R, hR, -, -⟩ := hrow M (by omega) mem.2
      (Or.inr (Param.transpose_shifted_one_ne_of_orthogonal Cn hN h2 h1 hs))
    exact Param.isFusionParameter_orthogonal Cn R hN hM h2 hs (hR fun h => by
      simp only [orthogonalLabels, Set.mem_ofPred_eq, hk0, hk1] at h; omega)
  · have hs := hside (by omega)
    obtain ⟨R, -, hR, hRo⟩ := hrow M (by omega) mem.2
      (Or.inr (Param.transpose_shifted_one_ne_of_orthogonal Cn hN h2 h1 hs))
    exact Param.isFusionParameter_orthoSymplectic Cn R hN hM h2 hs
      (hRo fun h => by simp only [orthoSymplecticLabels, Set.mem_ofPred_eq, hs0] at h; omega)
      (hR (by simp only [orthoSymplecticLabels, Set.mem_ofPred_eq, hk0, hk2, hk3]; omega))
  · have hs := hside' (by omega)
    have ho := hout (by omega)
    obtain ⟨R, -, hR, hRo⟩ := hrow M (by omega) mem.2
      (Or.inr (Param.transpose_shifted_one_ne_of_symplectic Cn h2 h1 ho hs))
    exact Param.isFusionParameter_symplectic Cn R hM h2 ho hs
      (hRo fun h => by simp only [symplecticLabels, Set.mem_ofPred_eq, hs0] at h; omega)
      (hR (by simp only [symplecticLabels, Set.mem_ofPred_eq, hk0, hk2]; omega))

end TubaWenzl
