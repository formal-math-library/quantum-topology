import Canon.Lemmas.Quantum.NLTS.Tanner.ProductExpansion
import Canon.Published.QuantumTanner.ProductExpansion

/-!
# Product expansion of two codes

The arrays whose columns are in a code are `QuantumTanner.colSpace` and
`Published.QuantumTanner.columnCode`, and the product expansion of two codes is
`QuantumTanner.ProductExpanding` and `Published.QuantumTanner.IsProductExpanding`. The second
definition counts the places in the nonzero columns and rows of an array and the first one counts
these columns and rows themselves. So they are the same for two codes of one length `n`, with
constants that differ by the factor `n`, and this is how quantum Tanner codes use them.

## Main results

* `Published.Links.ProductExpansion.colSpace_eq`, `Published.Links.ProductExpansion.rowSpace_eq`:
  the codes of arrays agree.
* `Published.Links.ProductExpansion.productExpanding_iff`: product expansion agrees for two codes of
  one length.
* `Published.Links.ProductExpansion.productExpanding_of_isProductExpanding`,
  `Published.Links.ProductExpansion.isProductExpanding_of_productExpanding`: for codes of two
  lengths each notion implies the other one, with another constant.
* `Published.Links.ProductExpansion.exists_forall_iff_iff`: there the notions differ, since no
  constant of the second kind serves all codes in place of a constant of the first kind.
-/

open Finset

namespace Published.Links.ProductExpansion

variable {A B F : Type*} [Field F]

/-- **The codes of columns agree.** The space `QuantumTanner.colSpace` of the arrays whose columns
are in the code `P` is `Published.QuantumTanner.columnCode`. -/
theorem colSpace_eq (P : Submodule F (A → F)) :
    _root_.QuantumTanner.colSpace P = QuantumTanner.columnCode P B := by
  ext M
  simp only [QuantumTanner.columnCode, Submodule.mem_iInf]
  rfl

/-- **The codes of rows agree.** The space `QuantumTanner.rowSpace` of the arrays whose rows are in
the code `Q` is `Published.QuantumTanner.rowCode`. -/
theorem rowSpace_eq (Q : Submodule F (B → F)) :
    _root_.QuantumTanner.rowSpace Q = QuantumTanner.rowCode A Q := by
  ext M
  simp only [QuantumTanner.rowCode, Submodule.mem_iInf]
  rfl

variable [Fintype A] [Fintype B] [DecidableEq F]

/-- The number of the nonzero columns is the weight of the array as a word of columns. -/
theorem card_colSupport (M : A × B → F) :
    #(_root_.QuantumTanner.colSupport M) = hammingNorm fun b a => M (a, b) :=
  congrArg card (filter_congr fun _ _ => Function.ne_iff.symm)

/-- The number of the nonzero rows is the weight of the array as a word of rows. -/
theorem card_rowSupport (M : A × B → F) :
    #(_root_.QuantumTanner.rowSupport M) = hammingNorm fun a b => M (a, b) :=
  congrArg card (filter_congr fun _ _ => Function.ne_iff.symm)

/-- Product expansion of two codes with a price `α` for a nonzero column and a price `β` for a
nonzero row. -/
def IsWeightedExpanding (P : Submodule F (A → F)) (Q : Submodule F (B → F)) (α β : ℝ) : Prop :=
  ∀ x ∈ QuantumTanner.columnCode P B ⊔ QuantumTanner.rowCode A Q,
    ∃ c ∈ QuantumTanner.columnCode P B, ∃ r ∈ QuantumTanner.rowCode A Q, c + r = x ∧
      α * (hammingNorm fun b a => c (a, b) : ℕ) + β * (hammingNorm fun a b => r (a, b) : ℕ) ≤
        hammingNorm x

variable {P : Submodule F (A → F)} {Q : Submodule F (B → F)}

/-- Lower prices make the condition weaker. -/
theorem IsWeightedExpanding.mono {α β α' β' : ℝ} (h : IsWeightedExpanding P Q α β) (hα : α' ≤ α)
    (hβ : β' ≤ β) : IsWeightedExpanding P Q α' β' := fun x hx => by
  obtain ⟨c, hc, r, hr, e, hle⟩ := h x hx
  exact ⟨c, hc, r, hr, e, le_trans (by gcongr) hle⟩

/-- In `QuantumTanner.ProductExpanding` columns and rows have the same price. -/
theorem productExpanding_iff_isWeightedExpanding (k : ℝ) :
    _root_.QuantumTanner.ProductExpanding P Q k ↔ IsWeightedExpanding P Q k k := by
  simp only [_root_.QuantumTanner.ProductExpanding, IsWeightedExpanding, colSpace_eq, rowSpace_eq,
    card_colSupport, card_rowSupport, Submodule.mem_sup, mul_add]
  exact ⟨fun h x ⟨c, hc, r, hr, e⟩ => e ▸ h c hc r hr, fun h c hc r hr => h _ ⟨c, hc, r, hr, rfl⟩⟩

/-- In `Published.QuantumTanner.IsProductExpanding` the price is proportional to the length. -/
theorem isProductExpanding_iff_isWeightedExpanding (ρ : ℝ) :
    QuantumTanner.IsProductExpanding P Q ρ ↔
      IsWeightedExpanding P Q (ρ * Fintype.card A) (ρ * Fintype.card B) := by
  simp only [QuantumTanner.IsProductExpanding, IsWeightedExpanding, mul_add, mul_assoc]

variable (P Q) in
/-- **Product expansion agrees for two codes of one length.** For words on two finite sets of the
same number `n` of elements, `QuantumTanner.ProductExpanding` with the constant `k` is
`Published.QuantumTanner.IsProductExpanding` with the constant `k / n`: the second one counts the
`n` places of a nonzero column or row where the first one counts the column or row. -/
theorem productExpanding_iff (hAB : Fintype.card A = Fintype.card B) (k : ℝ) :
    _root_.QuantumTanner.ProductExpanding P Q k ↔
      QuantumTanner.IsProductExpanding P Q (k / Fintype.card A) := by
  rw [productExpanding_iff_isWeightedExpanding, isProductExpanding_iff_isWeightedExpanding, ← hAB]
  rcases eq_or_ne (Fintype.card A) 0 with h | h
  · have : IsEmpty A := Fintype.card_eq_zero_iff.1 h
    have : IsEmpty B := Fintype.card_eq_zero_iff.1 (hAB ▸ h)
    simp [IsWeightedExpanding, hammingNorm]
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 h)]

/-- For codes of two lengths, `Published.QuantumTanner.IsProductExpanding` implies
`QuantumTanner.ProductExpanding`, with the constant multiplied by the smaller length. -/
theorem productExpanding_of_isProductExpanding {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : QuantumTanner.IsProductExpanding P Q ρ) :
    _root_.QuantumTanner.ProductExpanding P Q (ρ * (min (Fintype.card A) (Fintype.card B) : ℕ)) :=
  (productExpanding_iff_isWeightedExpanding _).2
    (((isProductExpanding_iff_isWeightedExpanding ρ).1 h).mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (min_le_left _ _)) hρ)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (min_le_right _ _)) hρ))

/-- For codes of two lengths, `QuantumTanner.ProductExpanding` implies
`Published.QuantumTanner.IsProductExpanding`, with the constant divided by the greater length. -/
theorem isProductExpanding_of_productExpanding {k : ℝ} (hk : 0 ≤ k)
    (h : _root_.QuantumTanner.ProductExpanding P Q k) :
    QuantumTanner.IsProductExpanding P Q (k / (max (Fintype.card A) (Fintype.card B) : ℕ)) := by
  refine (isProductExpanding_iff_isWeightedExpanding _).2
    (((productExpanding_iff_isWeightedExpanding k).1 h).mono ?_ ?_) <;>
  · rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) hk (by gcongr; simp)

/-- An array has at most as many nonzero columns as nonzero places. -/
theorem hammingNorm_columns_le (x : A × B → F) :
    (hammingNorm fun b a => x (a, b)) ≤ hammingNorm x := by
  classical
  refine (card_le_card fun b hb => ?_).trans (card_image_le (f := Prod.snd))
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (mem_filter.1 hb).2
  exact mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, ha⟩, rfl⟩

/-- An array has at most as many nonzero rows as nonzero places. -/
theorem hammingNorm_rows_le (x : A × B → F) :
    (hammingNorm fun a b => x (a, b)) ≤ hammingNorm x := by
  classical
  refine (card_le_card fun a ha => ?_).trans (card_image_le (f := Prod.fst))
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (mem_filter.1 ha).2
  exact mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hb⟩, rfl⟩

/-- An array with one nonzero place has weight `1`. -/
theorem hammingNorm_single [DecidableEq A] [DecidableEq B] (i : A × B) :
    hammingNorm (Pi.single i 1 : A × B → F) = 1 :=
  card_eq_one.2 ⟨i, by ext; simp [Pi.single_apply]⟩

/-- If the first code has all words and the second one only zero, the price of a nonzero column is
at most `1`. -/
theorem isWeightedExpanding_top_bot [Nonempty A] [Nonempty B] (α β : ℝ) :
    IsWeightedExpanding (⊤ : Submodule F (A → F)) (⊥ : Submodule F (B → F)) α β ↔ α ≤ 1 := by
  classical
  have hr : QuantumTanner.rowCode A (⊥ : Submodule F (B → F)) = ⊥ := by
    ext x
    simp [QuantumTanner.rowCode, funext_iff]
  have h0 : (hammingNorm fun (_ : A) (_ : B) => (0 : F)) = 0 := hammingNorm_zero
  have h : IsWeightedExpanding (⊤ : Submodule F (A → F)) (⊥ : Submodule F (B → F)) α β ↔
      ∀ x : A × B → F, α * (hammingNorm fun b a => x (a, b) : ℕ) ≤ hammingNorm x := by
    simp [IsWeightedExpanding, QuantumTanner.columnCode, hr, h0]
  refine h.trans ⟨fun h => ?_, fun hα x => (mul_le_of_le_one_left (Nat.cast_nonneg _) hα).trans
    (Nat.cast_le.2 (hammingNorm_columns_le x))⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have h1 : (hammingNorm fun b' a' => (Pi.single (a, b) 1 : A × B → F) (a', b')) = 1 :=
    card_eq_one.2 ⟨b, by ext; simp [Function.ne_iff, Pi.single_apply]⟩
  simpa [h1, hammingNorm_single] using h (Pi.single (a, b) 1)

/-- If the first code has only zero and the second one all words, the price of a nonzero row is at
most `1`. -/
theorem isWeightedExpanding_bot_top [Nonempty A] [Nonempty B] (α β : ℝ) :
    IsWeightedExpanding (⊥ : Submodule F (A → F)) (⊤ : Submodule F (B → F)) α β ↔ β ≤ 1 := by
  classical
  have hc : QuantumTanner.columnCode (⊥ : Submodule F (A → F)) B = ⊥ := by
    ext x
    simp only [QuantumTanner.columnCode, Submodule.mem_iInf, Submodule.mem_comap,
      Submodule.mem_bot, funext_iff, Prod.forall]
    exact forall_comm
  have h0 : (hammingNorm fun (_ : B) (_ : A) => (0 : F)) = 0 := hammingNorm_zero
  have h : IsWeightedExpanding (⊥ : Submodule F (A → F)) (⊤ : Submodule F (B → F)) α β ↔
      ∀ x : A × B → F, β * (hammingNorm fun a b => x (a, b) : ℕ) ≤ hammingNorm x := by
    simp [IsWeightedExpanding, QuantumTanner.rowCode, hc, h0]
  refine h.trans ⟨fun h => ?_, fun hβ x => (mul_le_of_le_one_left (Nat.cast_nonneg _) hβ).trans
    (Nat.cast_le.2 (hammingNorm_rows_le x))⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have h1 : (hammingNorm fun a' b' => (Pi.single (a, b) 1 : A × B → F) (a', b')) = 1 :=
    card_eq_one.2 ⟨a, by ext; simp [Function.ne_iff, Pi.single_apply]⟩
  simpa [h1, hammingNorm_single] using h (Pi.single (a, b) 1)

variable (A B F) in
/-- **The notions differ for codes of two lengths.** The conditions
`Published.QuantumTanner.IsProductExpanding` and `QuantumTanner.ProductExpanding` are equivalent for
all codes of words on `A` and on `B`, with the second constant a function `u` of the first one, only
if the two lengths are equal. -/
theorem exists_forall_iff_iff [Nonempty A] [Nonempty B] :
    (∃ u : ℝ → ℝ, ∀ (P : Submodule F (A → F)) (Q : Submodule F (B → F)) (ρ : ℝ),
      QuantumTanner.IsProductExpanding P Q ρ ↔ _root_.QuantumTanner.ProductExpanding P Q (u ρ)) ↔
      Fintype.card A = Fintype.card B := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun ⟨u, h⟩ => ?_, fun h => ⟨fun ρ => ρ * Fintype.card A, fun P Q ρ => ?_⟩⟩
  · have h' (ρ : ℝ) : ρ * Fintype.card A ≤ 1 ↔ ρ * Fintype.card B ≤ 1 := by
      have h1 := h ⊤ ⊥ ρ
      have h2 := h ⊥ ⊤ ρ
      rw [isProductExpanding_iff_isWeightedExpanding, productExpanding_iff_isWeightedExpanding,
        isWeightedExpanding_top_bot, isWeightedExpanding_top_bot] at h1
      rw [isProductExpanding_iff_isWeightedExpanding, productExpanding_iff_isWeightedExpanding,
        isWeightedExpanding_bot_top, isWeightedExpanding_bot_top] at h2
      exact h1.trans h2.symm
    have h1 := (h' (Fintype.card A : ℝ)⁻¹).1 (inv_mul_cancel₀ hA.ne').le
    have h2 := (h' (Fintype.card B : ℝ)⁻¹).2 (inv_mul_cancel₀ hB.ne').le
    rw [inv_mul_le_one₀ hA] at h1
    rw [inv_mul_le_one₀ hB] at h2
    exact_mod_cast le_antisymm h2 h1
  · rw [productExpanding_iff P Q h, mul_div_cancel_right₀ _ hA.ne']

end Published.Links.ProductExpansion
