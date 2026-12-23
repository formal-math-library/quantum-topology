/-
The determinant object of the orthogonal fusion categories.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedLabels
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.OrthogonalLabels
import Canon.Lemmas.Semisimple.FamilyEquivalence

/-!
# The determinant of an orthogonal fusion category

Let the simple objects of a semisimple braided tensor category be labelled by
`completedLabels N M`, `3 ≤ N`, `3 ≤ M`, under the one-box rule, and let `δ` be the object of the
column `[1 ^ N]`. The multiplicities of `τ` in `δ ⊗ μ` commute with the adjacency matrix of the
label set. The object of `[2]` is self-dual and its product with a column does not contain the
column with two boxes more, so `δ ⊗ [2]` does not contain `[1 ^ (N - 2)]`. Followed down the column
and along the row, the multiplicities then send `[1 ^ j]` to `[1 ^ (N - j)]` and `[j]`, for `j < M`,
to `[j, 1 ^ (N - 2)]`, and `[M]` to the label that is missing from `orthogonalLabels N M`.

* `FurtherNotions.TubaWenzl.sendsTo_of_commuting`: this for any such multiplicities.
* `FurtherNotions.TubaWenzl.nonempty_determinant_iso`: `δ ⊗ δ` is the unit object, and
  `[M] ⊗ δ` is the object of the missing label.
-/

open YoungDiagram TubaWenzl TubaWenzl.IsBoxRuleLabelling

namespace FurtherNotions.TubaWenzl

section Commuting

variable {S : Set YoungDiagram} {n : YoungDiagram → YoungDiagram → ℕ}

/-- Multiplicities that commute with adjacency are known along two neighbouring lines `a`, `b` of
diagrams from the first diagrams on. -/
theorem sendsTo_along_lines
    (hc : ∀ μ ∈ S, ∀ τ ∈ S, ∑ ν ∈ neighbours S μ, n ν τ = ∑ ρ ∈ neighbours S τ, n μ ρ)
    {a b a' b' : ℕ → YoungDiagram} {L : ℕ} (ha : ∀ i ≤ L + 1, a i ∈ S) (hb : ∀ i ≤ L, b i ∈ S)
    (haa : ∀ i, Adjacent (a i) (a (i + 1))) (hab : ∀ i, Adjacent (a i) (b i))
    (hbb : ∀ i, Adjacent (b i) (b (i + 1)))
    (hne : ∀ i, a (i + 2) ≠ b (i + 1) ∧ a (i + 2) ≠ a i ∧ b (i + 1) ≠ a i)
    (ha' : ∀ i < L, ∀ τ ∈ S, Adjacent (a' (i + 1)) τ →
      τ = a' (i + 2) ∨ τ = b' (i + 1) ∨ τ = a' i)
    (hb' : ∀ i < L, a' (i + 2) ∈ S ∧ ¬ Adjacent (b' i) (a' (i + 2)))
    (h₀ : SendsTo S n (a 0) (a' 0)) (h₁ : SendsTo S n (a 1) (a' 1))
    (h₂ : SendsTo S n (b 0) (b' 0)) : SendsTo S n (a (L + 1)) (a' (L + 1)) := by
  have key : ∀ i ≤ L, SendsTo S n (a i) (a' i) ∧ SendsTo S n (a (i + 1)) (a' (i + 1)) ∧
      SendsTo S n (b i) (b' i) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨h₀, h₁, h₂⟩
    | succ i ih =>
      intro hi
      obtain ⟨hz, hμ, hw⟩ := ih (by omega)
      exact ⟨hμ, hμ.split (ha _ (by omega)) hc
        (mem_neighbours.2 ⟨ha _ (by omega), haa _⟩) (mem_neighbours.2 ⟨hb _ hi, hab _⟩)
        (mem_neighbours.2 ⟨ha _ (by omega), (haa i).symm⟩) (hne i).1 (hne i).2.1 (hne i).2.2 hz
        (ha' i hi) ((hw.sum_eq (hb i (by omega)) hc (hb' i hi).1).2 (hb' i hi).2 _
          (mem_neighbours.2 ⟨hb _ hi, hbb i⟩))⟩
  exact (key L le_rfl).2.1

/-- The product with an object that sends the empty diagram to the row `[2]` sends no column to
the one with two boxes more. -/
theorem column_eq_zero_of_sendsTo (h : SendsTo S n ⊥ (hookShape 1 0)) (hbot : ⊥ ∈ S)
    (hc : ∀ μ ∈ S, ∀ τ ∈ S, ∑ ν ∈ neighbours S μ, n ν τ = ∑ ρ ∈ neighbours S τ, n μ ρ)
    {L : ℕ} (hS : ∀ i ≤ L, hookShape 0 i ∈ S) (hL : hookShape 0 (L + 2) ∈ S) :
    n (hookShape 0 L) (hookShape 0 (L + 2)) = 0 := by
  have step : ∀ {μ ν τ}, μ ∈ S → ν ∈ S → τ ∈ S → Adjacent μ ν → n ν τ ≠ 0 →
      ∃ ρ ∈ S, Adjacent τ ρ ∧ n μ ρ ≠ 0 := by
    intro μ ν τ hμ hν hτ hadj hne
    have h1 : n ν τ ≤ ∑ ν ∈ neighbours S μ, n ν τ :=
      Finset.single_le_sum (f := fun ν => n ν τ) (fun _ _ => Nat.zero_le _)
        (mem_neighbours.2 ⟨hν, hadj⟩)
    rw [hc μ hμ τ hτ] at h1
    obtain ⟨ρ, hρ, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ ρ ∈ neighbours S τ, n μ ρ ≠ 0 by omega)
    exact ⟨ρ, (mem_neighbours.1 hρ).1, (mem_neighbours.1 hρ).2, hne'⟩
  have card_le : ∀ {τ ρ : YoungDiagram} {c : ℕ}, Adjacent τ ρ → ρ.card ≤ c → τ.card ≤ c + 1 := by
    rintro τ ρ c (⟨-, e⟩ | ⟨-, e⟩) hρ <;> omega
  have key : ∀ j ≤ L, ∀ τ ∈ S, n (hookShape 0 j) τ ≠ 0 →
      τ.card ≤ j + 3 ∧ τ ≠ hookShape 0 (j + 2) := by
    intro j
    induction j with
    | zero =>
      intro hj τ hτ hne
      obtain ⟨ρ, hρ, hadj, hne'⟩ := step hbot (hS 0 hj) hτ
        (Or.inl ⟨bot_le, by rw [card_hookShape, card_bot]⟩) hne
      obtain rfl : ρ = hookShape 1 0 := by_contra fun e => hne' (h.2.2 ρ hρ e)
      refine ⟨card_le hadj (by rw [card_hookShape]), ?_⟩
      rintro rfl
      rcases adjacent_hookShape_cases hadj with e | e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨h', -⟩
      · exact absurd (hookShape_inj.1 e) (by omega)
      · exact absurd (hookShape_inj.1 e) (by omega)
      · exact absurd (hookShape_inj.1 e) (by omega)
      · exact absurd (hookShape_inj.1 e) (by omega)
      · exact hookShape_ne_bot _ _ e
      · omega
    | succ j ih =>
      intro hj τ hτ hne
      obtain ⟨ρ, hρ, hadj, hne'⟩ := step (hS j (by omega)) (hS _ hj) hτ
        (adjacent_hookShape_below 0 j) hne
      obtain ⟨h1, h2⟩ := ih (by omega) ρ hρ hne'
      refine ⟨card_le hadj h1, ?_⟩
      rintro rfl
      rcases adjacent_hookShape_cases hadj with rfl | rfl | ⟨h', -⟩ | ⟨-, e⟩ | ⟨-, -, h'⟩ | ⟨h', -⟩
      · rw [card_hookShape] at h1
        omega
      · rw [card_hookShape] at h1
        omega
      · omega
      · exact h2 e
      · omega
      · omega
  by_contra hne
  exact (key L le_rfl _ hL hne).2 rfl

end Commuting

variable {N M : ℕ}

/-- **The product with the determinant.** Multiplicities on the completed label set that commute
with adjacency and send the empty diagram to `[1 ^ N]` but not `[2]` to `[1 ^ (N - 2)]` send
`[1 ^ N]` to the empty diagram and `[M]` to the extra label. -/
theorem sendsTo_of_commuting (hN : 3 ≤ N) (hM : 3 ≤ M) {n : YoungDiagram → YoungDiagram → ℕ}
    (h0 : SendsTo (completedLabels N M) n ⊥ (hookShape 0 (N - 1)))
    (hc : ∀ μ ∈ completedLabels N M, ∀ τ ∈ completedLabels N M,
      ∑ ν ∈ neighbours (completedLabels N M) μ, n ν τ =
        ∑ ρ ∈ neighbours (completedLabels N M) τ, n μ ρ)
    (h2 : n (hookShape 1 0) (hookShape 0 (N - 3)) = 0) :
    SendsTo (completedLabels N M) n (hookShape 0 (N - 1)) ⊥ ∧
      SendsTo (completedLabels N M) n (hookShape (M - 1) 0) (extraLabel N M) := by
  set S := completedLabels N M with hS
  have mem : ∀ {a b}, b + 1 + min a 1 ≤ N → a + 1 + min b 1 ≤ M → hookShape a b ∈ S :=
    fun h h' => Or.inl (hookShape_mem_orthogonalLabels.2 ⟨h, h'⟩)
  have hbot : (⊥ : YoungDiagram) ∈ S :=
    Or.inl (show _ ∧ _ by simp [YoungDiagram.colLen_bot, YoungDiagram.rowLen_bot])
  have nb : ∀ {μ ν}, ν ∈ S → Adjacent μ ν → ν ∈ neighbours S μ := fun h h' =>
    mem_neighbours.2 ⟨h, h'⟩
  have hne : ∀ {a b a' b'}, ¬(a = a' ∧ b = b') → hookShape a b ≠ hookShape a' b' :=
    fun h e => h (hookShape_inj.1 e)
  have orth : ∀ {a b τ}, hookShape a b ∈ S → τ ∈ S → Adjacent (hookShape a b) τ →
      τ ∈ orthogonalLabels N M ∨ τ = extraLabel N M ∧ a = M - 2 ∧ b = N - 2 := by
    intro a b τ ha hτ h
    rw [hS, completedLabels_eq_insert hN hM] at hτ
    rcases hτ with rfl | hτ
    · exact Or.inr ⟨rfl, hookShape_inj.1 ((adjacent_extraLabel_iff hN hM).1 ⟨ha, h.symm⟩)⟩
    · exact Or.inl hτ
  -- the one-box diagram goes to `[1 ^ (N - 1)]`
  have hc' : hookShape 0 (N - 1) ∈ S := h0.1
  have adjTop : Adjacent (hookShape 0 (N - 1)) (hookShape 0 (N - 2)) := by
    have := (adjacent_hookShape_below 0 (N - 2)).symm
    rwa [show N - 2 + 1 = N - 1 by omega] at this
  have top : ∀ τ ∈ S, Adjacent (hookShape 0 (N - 1)) τ → τ = hookShape 0 (N - 2) := by
    intro τ hτ h
    have hτ' := (orth hc' hτ h).resolve_right (by omega)
    rcases adjacent_hookShape_cases h with rfl | rfl | ⟨h', -⟩ | ⟨-, rfl⟩ | ⟨-, -, h'⟩ | ⟨h', -⟩
    · obtain ⟨h1, -⟩ := hookShape_mem_orthogonalLabels.1 hτ'
      omega
    · obtain ⟨h1, -⟩ := hookShape_mem_orthogonalLabels.1 hτ'
      omega
    · omega
    · rw [show N - 1 - 1 = N - 2 by omega]
    · omega
    · omega
  have hone : hookShape 0 0 ∈ S := mem (by omega) (by omega)
  have onebox : hookShape 0 0 ∈ neighbours S ⊥ :=
    nb hone (Or.inl ⟨bot_le, by rw [card_hookShape, card_bot]⟩)
  have sum1 : ∀ τ, ∑ ν ∈ neighbours S ⊥, n ν τ = n (hookShape 0 0) τ := fun τ =>
    Finset.sum_eq_single_of_mem _ onebox fun ν hν hν' => absurd
      (((oneBox_bot_iff ν).1 (mem_neighbours.1 hν).2).trans hookShape_zero_zero.symm) hν'
  have h1 : SendsTo S n (hookShape 0 0) (hookShape 0 (N - 2)) := by
    refine ⟨mem (by omega) (by omega), ?_, fun τ hτ hτ' => ?_⟩
    · rw [← sum1]
      exact (h0.sum_eq hbot hc (mem (by omega) (by omega))).1 adjTop
    · exact (h0.sum_eq hbot hc hτ).2 (fun ha => hτ' (top τ hτ ha)) _ onebox
  -- the column of two boxes goes to `[1 ^ (N - 2)]` and the row to the hook
  obtain ⟨hcol, hrow⟩ : SendsTo S n (hookShape 0 1) (hookShape 0 (N - 3)) ∧
      SendsTo S n (hookShape 1 0) (hookShape 1 (N - 2)) := by
    refine h1.split hone hc (nb (mem (by omega) (by omega)) (adjacent_hookShape_below 0 0))
      (nb (mem (by omega) (by omega)) (adjacent_hookShape_right 0 0))
      (nb hbot (mem_neighbours.1 onebox).2.symm) (hne (by omega)) (hookShape_ne_bot _ _)
      (hookShape_ne_bot _ _) h0 (fun τ hτ h => ?_) h2
    rcases adjacent_hookShape_cases h with rfl | rfl | ⟨h', -⟩ | ⟨-, rfl⟩ | ⟨-, -, h'⟩ | ⟨h', -⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by rw [show N - 2 + 1 = N - 1 by omega]))
    · omega
    · exact Or.inl (by rw [show N - 2 - 1 = N - 3 by omega])
    · omega
    · omega
  constructor
  · -- down the column
    let t : ℕ → YoungDiagram := fun i => if i = N - 1 then ⊥ else hookShape 0 (N - 2 - i)
    have ht : ∀ {i}, i + 2 ≤ N → t i = hookShape 0 (N - 2 - i) := fun hi => if_neg (by omega)
    have htop : t (N - 2 + 1) = ⊥ := if_pos (by omega)
    have := sendsTo_along_lines hc (a := hookShape 0) (b := hookShape 1) (L := N - 2) (a' := t)
      (b' := fun i => hookShape 1 (N - 2 - i))
      (fun i hi => mem (by omega) (by omega)) (fun i hi => mem (by omega) (by omega))
      (adjacent_hookShape_below 0) (adjacent_hookShape_right 0) (adjacent_hookShape_below 1)
      (fun i => ⟨hne (by omega), hne (by omega), hne (by omega)⟩) (fun i hi τ _ h => ?_)
      (fun i hi => ?_) (by rwa [ht (by omega)]) (by rwa [ht (by omega)]) hrow
    · rwa [htop, show N - 2 + 1 = N - 1 by omega] at this
    · rw [ht (by omega)] at h
      rcases adjacent_hookShape_cases h with
        rfl | rfl | ⟨h', -⟩ | ⟨h', rfl⟩ | ⟨rfl, -, h'⟩ | ⟨h', -⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by rw [ht (by omega)]; congr 1; omega))
      · omega
      · exact Or.inl (by rw [ht (by omega)]; congr 1)
      · exact Or.inl (by rw [← htop]; congr 1; omega)
      · omega
    · by_cases hi' : i + 4 ≤ N
      · rw [ht (by omega)]
        refine ⟨mem (by omega) (by omega), fun h => not_adjacent_of_card_add_two_le ?_ h.symm⟩
        simp only [card_hookShape]
        omega
      · rw [show i + 2 = N - 2 + 1 by omega, htop]
        refine ⟨hbot, fun h => not_adjacent_of_card_add_two_le ?_ h.symm⟩
        simp only [card_hookShape, card_bot]
        omega
  · -- along the row
    let t : ℕ → YoungDiagram := fun i => if i = M - 1 then extraLabel N M else hookShape i (N - 2)
    have ht : ∀ {i}, i + 2 ≤ M → t i = hookShape i (N - 2) := fun hi => if_neg (by omega)
    have htop : t (M - 2 + 1) = extraLabel N M := if_pos (by omega)
    have := sendsTo_along_lines hc (a := fun i => hookShape i 0) (b := fun i => hookShape i 1)
      (L := M - 2) (a' := t) (b' := fun i => hookShape i (N - 3))
      (fun i hi => mem (by omega) (by omega)) (fun i hi => mem (by omega) (by omega))
      (fun i => adjacent_hookShape_right i 0) (fun i => adjacent_hookShape_below i 0)
      (fun i => adjacent_hookShape_right i 1)
      (fun i => ⟨hne (by omega), hne (by omega), hne (by omega)⟩) (fun i hi τ hτ h => ?_)
      (fun i hi => ?_) (by rwa [ht (by omega)]) (by rwa [ht (by omega)]) hcol
    · rwa [htop, show M - 2 + 1 = M - 1 by omega] at this
    · rw [ht (by omega)] at h
      rcases orth (mem (by omega) (by omega)) hτ h with hτ' | ⟨rfl, h', -⟩
      · rcases neighbours_hookShape_long hN (by omega) hτ' h with h' | h' | h'
        · exact Or.inl (by rw [h'.1, ht (by omega)])
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (by rw [h', ht (by omega), Nat.add_sub_cancel]))
      · exact Or.inl (by rw [← htop]; congr 1; omega)
    · by_cases hi' : i + 4 ≤ M
      · rw [ht (by omega)]
        refine ⟨mem (by omega) (by omega), not_adjacent_of_card_add_two_le ?_⟩
        simp only [card_hookShape]
        omega
      · rw [show i + 2 = M - 2 + 1 by omega, htop]
        refine ⟨by rw [hS, completedLabels_eq_insert hN hM]; exact Set.mem_insert _ _,
          not_adjacent_of_card_add_two_le ?_⟩
        rw [card_extraLabel hN hM, card_hookShape]
        omega

section Category

open CategoryTheory MonoidalCategory Limits TensorCat Module

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C] {S : Set YoungDiagram}
  {Y : YoungDiagram → C}

omit [IsAlgClosed k] [IsSemisimple C] in
/-- The multiplicities of the products with an object commute with adjacency. -/
theorem sum_finrank_neighbours (h : IsBoxRuleLabelling S Y) [ExactPairing (Y oneBox) (Y oneBox)]
    (D : C) {μ τ : YoungDiagram} (hμ : μ ∈ S) (hτ : τ ∈ S) :
    ∑ ν ∈ neighbours S μ, finrank k (Y τ ⟶ D ⊗ Y ν) =
      ∑ ρ ∈ neighbours S τ, finrank k (Y ρ ⟶ D ⊗ Y μ) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin := fun Z W : C => IsLocallyFinite.finite_hom (k := k) Z W
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have sumEq : ∀ (μ : YoungDiagram) (g : YoungDiagram → ℕ)
      [Fintype {ν // ν ∈ S ∧ Adjacent μ ν}],
      ∑ ν ∈ neighbours S μ, g ν = ∑ ν : {ν // ν ∈ S ∧ Adjacent μ ν}, g ν.1 :=
    fun μ g _ => Finset.sum_subtype _ (fun ν => mem_neighbours) g
  have fin : ∀ μ : YoungDiagram, Finite {ν // ν ∈ S ∧ Adjacent μ ν} := fun μ =>
    ((finite_setOf_oneBox μ).subset fun ρ hρ => hρ.2).to_subtype
  have : Fintype {ν // ν ∈ S ∧ Adjacent μ ν} := Fintype.ofFinite _
  have : Fintype {ν // ν ∈ S ∧ Adjacent τ ν} := Fintype.ofFinite _
  obtain ⟨hb, ⟨e⟩⟩ := h.2.2.2.2.2 μ hμ
  obtain ⟨hb', ⟨e'⟩⟩ := h.2.2.2.2.2 τ hτ
  rw [sumEq μ, sumEq τ, ← Semisimple.finrank_hom_biproduct_eq_sum,
    ← Semisimple.finrank_biproduct_hom_eq_sum,
    ← (Linear.homCongr k (Iso.refl (Y τ)) (whiskerLeftIso D e ≪≫ leftDistributor _ _)).finrank_eq,
    ← (Linear.homCongr k e' (Iso.refl (D ⊗ Y μ))).finrank_eq,
    finrank_hom_tensor_right k (Y τ) (Y oneBox) (Y oneBox)]
  exact (Linear.homCongr k (Iso.refl _) (α_ _ _ _).symm).finrank_eq

/-- An object is the labelled one with the same multiplicities. -/
theorem nonempty_iso_of_sendsTo (h : IsBoxRuleLabelling S Y) {D : C} {μ κ : YoungDiagram}
    (hs : SendsTo S (fun μ τ => finrank k (Y τ ⟶ D ⊗ Y μ)) μ κ) : Nonempty (D ⊗ Y μ ≅ Y κ) := by
  classical
  let X : S → C := fun i => Y i.1
  have hX : ∀ i, Simple (X i) := fun i => h.2.2.2.1 i.1 i.2
  have dec := fun Z : C => FSymbol.nonempty_decomposition_of_simple (k := k) X (fun W hW => by
    obtain ⟨μ, ⟨hμ, e⟩, -⟩ := h.2.2.2.2.1 W hW
    exact ⟨⟨μ, hμ⟩, e⟩) Z
  refine (dec _).some.nonempty_iso_of_finrank_hom_eq (k := k) (dec _).some
    (FSymbol.homOrthogonal_of_simple (k := k) X hX fun i j e => Subtype.ext (label_eq h i.2 j.2 e))
    (fun i f => FSymbol.exists_eq_smul_id_of_simple (k := k) (X i) f) (fun i => id_nonzero (X i))
    fun i => ?_
  rw [finrank_hom_label k h i.2 hs.1]
  split_ifs with e
  · subst e
    exact hs.2.1
  · exact hs.2.2 i.1 i.2 e

variable {N M : ℕ} [BraidedCategory C]

include k in
/-- **The determinant of an orthogonal fusion category.** The object of the column `[1 ^ N]` squares
to the unit object, and the object of the extra label is its product with the one of the row
`[M]`. -/
theorem nonempty_determinant_iso (hN : 3 ≤ N) (hM : 3 ≤ M)
    (h : IsBoxRuleLabelling (completedLabels N M) Y) :
    Nonempty (Y (hookShape 0 (N - 1)) ⊗ Y (hookShape 0 (N - 1)) ≅ 𝟙_ C) ∧
      Nonempty (Y (hookShape (M - 1) 0) ⊗ Y (hookShape 0 (N - 1)) ≅ Y (extraLabel N M)) := by
  classical
  set S := completedLabels N M with hS
  have mem : ∀ {a b}, b + 1 + min a 1 ≤ N → a + 1 + min b 1 ≤ M → hookShape a b ∈ S :=
    fun h h' => Or.inl (hookShape_mem_orthogonalLabels.2 ⟨h, h'⟩)
  have e₂ : twoRow = hookShape 1 0 := YoungDiagram.ext (by decide)
  have e₁₁ : twoCol = hookShape 0 1 := YoungDiagram.ext (by decide)
  have hq := hasThreeSummandSquare k h (e₂ ▸ mem (by omega) (by omega))
    (e₁₁ ▸ mem (by omega) (by omega))
  obtain ⟨p⟩ := hq.nonempty_exactPairing k
  let := p
  have start : ∀ {κ}, κ ∈ S → SendsTo S (fun μ τ => finrank k (Y τ ⟶ Y κ ⊗ Y μ)) ⊥ κ := by
    intro κ hκ
    have e : ∀ τ ∈ S, finrank k (Y τ ⟶ Y κ ⊗ Y ⊥) = if τ = κ then 1 else 0 := fun τ hτ =>
      (Linear.homCongr k (Iso.refl _) (whiskerLeftIso _ h.2.2.1.some.symm ≪≫ ρ_ _)).finrank_eq.trans
        (finrank_hom_label k h hτ hκ)
    exact ⟨hκ, (e κ hκ).trans (if_pos rfl), fun τ hτ hne => (e τ hτ).trans (if_neg hne)⟩
  have hδ : hookShape 0 (N - 1) ∈ S := mem (by omega) (by omega)
  have hrow : hookShape 1 0 ∈ S := mem (by omega) (by omega)
  have := h.2.2.2.1 _ hrow
  obtain ⟨q⟩ : Nonempty (ExactPairing (Y (hookShape 1 0)) (Y (hookShape 1 0))) := by
    have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (Y (hookShape 1 0) ⊗ Y (hookShape 1 0))
    refine nonempty_exactPairing_of_hom k (finrank_pos_iff_exists_ne_zero (R := k).1 ?_)
    rw [← e₂, hq.finrank_unit_left_self k]
    exact one_pos
  have h2 : finrank k (Y (hookShape 0 (N - 3)) ⟶ Y (hookShape 0 (N - 1)) ⊗ Y (hookShape 1 0)) =
      0 := by
    have := column_eq_zero_of_sendsTo (start hrow) h.1
      (fun μ hμ τ hτ => sum_finrank_neighbours k h _ hμ hτ) (L := N - 3)
      (fun i hi => mem (by omega) (by omega)) (mem (by omega) (by omega))
    rw [show N - 3 + 2 = N - 1 by omega] at this
    rw [← finrank_hom_tensor_right k _ (Y (hookShape 1 0)) (Y (hookShape 1 0)),
      finrank_hom_symm, (Linear.homCongr k (Iso.refl _) (β_ _ _)).finrank_eq]
    exact this
  obtain ⟨h3, h4⟩ := sendsTo_of_commuting hN hM (start hδ)
    (fun μ hμ τ hτ => sum_finrank_neighbours k h _ hμ hτ) h2
  obtain ⟨i⟩ := nonempty_iso_of_sendsTo k h h3
  obtain ⟨j⟩ := nonempty_iso_of_sendsTo k h h4
  exact ⟨⟨i ≪≫ h.2.2.1.some.symm⟩, ⟨β_ _ _ ≪≫ j⟩⟩

end Category

end FurtherNotions.TubaWenzl
