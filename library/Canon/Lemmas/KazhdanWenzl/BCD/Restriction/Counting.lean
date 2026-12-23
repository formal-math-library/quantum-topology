import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.YoungChains

/-!
# Four boxes in the product of the two diagrams of two boxes

In a category with the one-box rule the product of the objects of `[2]` and `[1, 1]` has a
constituent with four boxes, and `[2, 1, 1]` is one if it is a label: otherwise the dimensions of
the endomorphisms of `A ⊗ A`, `A ⊗ B`, `B ⊗ B` contradict each other, `A`, `B` being the two
objects. This uses multiplicities only, so it holds at every value of the parameters.

* `TubaWenzl.IsBoxRuleLabelling.false_of_hom_twoRow_twoCol_eq_zero`: the statement.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits TensorCat Module YoungDiagram

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C] {S : Set YoungDiagram}
  {Y : YoungDiagram → C}

/-- The parity of the number of boxes two steps away. -/
theorem card_two_steps {μ ν ρ : YoungDiagram} (h : Adjacent ν ρ) (h' : Adjacent ρ μ) :
    μ.card = ν.card ∨ μ.card = ν.card + 2 ∨ μ.card + 2 = ν.card := by
  rcases h with ⟨-, e⟩ | ⟨-, e⟩ <;> rcases h' with ⟨-, e'⟩ | ⟨-, e'⟩ <;> omega

omit [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] [MonoidalCategory C] in
/-- No morphisms means dimension zero. -/
theorem finrank_hom_eq_zero_of_forall {V W : C} (h : ∀ f : V ⟶ W, f = 0) :
    finrank k (V ⟶ W) = 0 := by
  have : Subsingleton (V ⟶ W) := ⟨fun f g => by rw [h f, h g]⟩
  exact finrank_zero_of_subsingleton

namespace IsBoxRuleLabelling

open Classical in
/-- Finitely many labels bound a dimension of morphisms from below. -/
theorem sum_label_le (h : IsBoxRuleLabelling S Y) (L : Finset YoungDiagram) (V W : C) :
    ∑ ρ ∈ L.filter (· ∈ S), finrank k (Y ρ ⟶ V) * finrank k (Y ρ ⟶ W) ≤ finrank k (V ⟶ W) := by
  rw [← Finset.sum_coe_sort]
  have : ∀ ρ : L.filter (· ∈ S), Simple (Y ρ.1) := fun ρ =>
    h.2.2.2.1 _ (Finset.mem_filter.1 ρ.2).2
  exact sum_mul_le_finrank_hom k (fun i j e => Subtype.ext (label_eq h (Finset.mem_filter.1 i.2).2
    (Finset.mem_filter.1 j.2).2 e)) V W

open Classical in
/-- Finitely many labels give the dimension of endomorphisms of an object without others. -/
theorem finrank_end_eq_sum_label (h : IsBoxRuleLabelling S Y) (L : Finset YoungDiagram) (W : C)
    (hL : ∀ ρ ∈ S, finrank k (Y ρ ⟶ W) ≠ 0 → ρ ∈ L) :
    finrank k (W ⟶ W) = ∑ ρ ∈ L.filter (· ∈ S), finrank k (Y ρ ⟶ W) ^ 2 := by
  rw [← Finset.sum_coe_sort]
  have : ∀ ρ : L.filter (· ∈ S), Simple (Y ρ.1) := fun ρ =>
    h.2.2.2.1 _ (Finset.mem_filter.1 ρ.2).2
  simp only [sq]
  refine finrank_hom_eq_sum_mul k (fun i j e => Subtype.ext (label_eq h (Finset.mem_filter.1 i.2).2
    (Finset.mem_filter.1 j.2).2 e)) fun T _ hT => Or.inl ?_
  obtain ⟨ρ, ⟨hρ, ⟨e⟩⟩, -⟩ := h.2.2.2.2.1 T ‹_›
  rw [(Linear.homCongr k e (Iso.refl W)).finrank_eq]
  by_contra h0
  exact (hT ⟨ρ, Finset.mem_filter.2 ⟨hL ρ hρ h0, hρ⟩⟩).false e

omit [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] in
/-- The empty diagram has the multiplicities of the unit object. -/
theorem finrank_hom_bot (h : IsBoxRuleLabelling S Y) (W : C) :
    finrank k (Y ⊥ ⟶ W) = finrank k (𝟙_ C ⟶ W) := by
  obtain ⟨-, -, ⟨u⟩, -⟩ := id h
  exact (Linear.homCongr k u.symm (Iso.refl W)).finrank_eq

variable [BraidedCategory C] {p q : YoungDiagram}

omit [BraidedCategory C] in
/-- A label in a product of a summand of the square of the one-box object with a summand is two
steps away from the former. -/
theorem exists_two_steps (h : IsBoxRuleLabelling S Y)
    (hs : HasThreeSummandSquare (Y oneBox) (Y p) (Y q)) (hp : p ∈ S) {ρ : YoungDiagram}
    (hρ : ρ ∈ S) (hne : finrank k (Y ρ ⟶ Y p ⊗ Y p) + finrank k (Y ρ ⟶ Y p ⊗ Y q) ≠ 0) :
    ∃ σ, Adjacent p σ ∧ Adjacent σ ρ := by
  have h1 := hs.finrank_hom_leftTensor k (Y ρ)
  rw [finrank_hom_box_box k h hp hρ] at h1
  obtain ⟨σ, ⟨-, h⟩, h'⟩ := Set.nonempty_of_ncard_ne_zero (s := {σ : YoungDiagram |
    (σ ∈ S ∧ Adjacent p σ) ∧ Adjacent σ ρ}) (by omega)
  exact ⟨σ, h, h'⟩

omit [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] in
/-- The product of two objects in the two orders. -/
theorem finrank_hom_comm (V W T : C) :
    finrank k (T ⟶ V ⊗ W) = finrank k (T ⟶ W ⊗ V) :=
  (Linear.homCongr k (Iso.refl _) (β_ V W)).finrank_eq

/-- The relations between the multiplicities as the two summands are self-dual. -/
theorem pair_relations (hs : HasThreeSummandSquare (Y oneBox) (Y p) (Y q)) :
    finrank k (𝟙_ C ⟶ Y p ⊗ Y p) = 1 ∧ finrank k (𝟙_ C ⟶ Y q ⊗ Y q) = 1 ∧
      finrank k (𝟙_ C ⟶ Y p ⊗ Y q) = 0 ∧
      finrank k (Y p ⟶ Y q ⊗ Y q) = finrank k (Y q ⟶ Y p ⊗ Y q) ∧
      finrank k (Y q ⟶ Y p ⊗ Y p) = finrank k (Y p ⟶ Y p ⊗ Y q) ∧
      finrank k (Y p ⊗ Y p ⟶ Y q ⊗ Y q) = finrank k (Y p ⊗ Y q ⟶ Y p ⊗ Y q) := by
  have hp1 := hs.finrank_unit_left_self k
  have hq1 := hs.swap.finrank_unit_left_self k
  rcases hs.selfDual_or_dual k with ⟨hA, hB, hAB, hpBB, hid⟩ | ⟨hA, -⟩
  · refine ⟨hA, hB, hAB, hpBB, ?_, hid⟩
    rcases hs.swap.selfDual_or_dual k with ⟨-, -, -, e, -⟩ | ⟨e, -⟩
    · rw [e, finrank_hom_comm k (Y q) (Y p)]
    · omega
  · omega

/-- **No four boxes in the product**, one of them twice above the first diagram. -/
theorem false_of_four_boxes (h : IsBoxRuleLabelling S Y)
    (hs : HasThreeSummandSquare (Y oneBox) (Y p) (Y q)) (hp : p ∈ S) (hq : q ∈ S)
    (hpc : p.card = 2) (htwo : ∀ ρ : YoungDiagram, ρ.card = 2 → ρ = p ∨ ρ = q)
    (hpp : finrank k (Y p ⟶ (Y p ⊗ Y oneBox) ⊗ Y oneBox) = 3)
    (hqp : finrank k (Y q ⟶ (Y p ⊗ Y oneBox) ⊗ Y oneBox) = 2)
    (hpq : finrank k (Y p ⟶ (Y q ⊗ Y oneBox) ⊗ Y oneBox) = 2)
    (hqq : 2 ≤ finrank k (Y q ⟶ (Y q ⊗ Y oneBox) ⊗ Y oneBox))
    (hqq' : finrank k (Y q ⟶ (Y q ⊗ Y oneBox) ⊗ Y oneBox) ≤ 3)
    {μ : YoungDiagram} (hμ : μ ∈ S) (hμ4 : μ.card = 4)
    (hμp : 2 ≤ finrank k (Y μ ⟶ (Y p ⊗ Y oneBox) ⊗ Y oneBox))
    (hμq : finrank k (Y μ ⟶ (Y q ⊗ Y oneBox) ⊗ Y oneBox) ≠ 0)
    (hv : ∀ ρ ∈ S, ρ.card = 4 → finrank k (Y ρ ⟶ Y p ⊗ Y q) = 0) : False := by
  classical
  have := hs.simple_left
  have := hs.simple_right
  have hpq' : p ≠ q := fun e => hs.left_right.false (eqToIso (congrArg Y e))
  have hne : ∀ {α β : YoungDiagram}, α.card ≠ β.card → α ≠ β := fun hc e => hc (e ▸ rfl)
  have hqc : q.card = 2 := by
    rcases htwo twoRow (by decide) with e | e <;> rcases htwo twoCol (by decide) with e' | e'
    · exact absurd (e.trans e'.symm) (ne_of_cells_ne (by decide))
    · rw [← e']; decide
    · rw [← e]; decide
    · exact absurd (e.trans e'.symm) (ne_of_cells_ne (by decide))
  have hb : (⊥ : YoungDiagram).card = 0 := YoungDiagram.card_bot
  have lab : ∀ {α β : YoungDiagram}, α ∈ S → β ∈ S →
      finrank k (Y α ⟶ Y β) = if α = β then 1 else 0 := finrank_hom_label k h
  have hc : ∀ T : C, finrank k (T ⟶ Y q ⊗ Y p) = finrank k (T ⟶ Y p ⊗ Y q) := fun T =>
    (Linear.homCongr k (Iso.refl _) (β_ (Y q) (Y p))).finrank_eq
  have e1 := hs.finrank_hom_leftTensor k (Y p)
  have e2 := hs.finrank_hom_leftTensor k (Y q)
  have e3 := hs.swap.finrank_hom_leftTensor k (Y p)
  have e4 := hs.swap.finrank_hom_leftTensor k (Y q)
  have e5 := hs.finrank_hom_leftTensor k (Y μ)
  have e6 := hs.swap.finrank_hom_leftTensor k (Y μ)
  have hμp' : μ ≠ p := hne (by omega)
  have hμq' : μ ≠ q := hne (by omega)
  simp only [hc, lab hp hp, lab hq hp, lab hp hq, lab hq hq, lab hμ hp, lab hμ hq, if_true,
    if_neg hpq', if_neg hpq'.symm, if_neg hμp', if_neg hμq', hv μ hμ hμ4] at e1 e2 e3 e4 e5 e6
  have hL : ∀ ρ ∈ S, finrank k (Y ρ ⟶ Y p ⊗ Y q) ≠ 0 → ρ ∈ ({⊥, p, q} : Finset YoungDiagram) := by
    intro ρ hρ h0
    obtain ⟨σ, hσ, hσ'⟩ := exists_two_steps k h hs hp hρ (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases card_two_steps hσ hσ' with e | e | e
    · exact Or.inr (htwo ρ (by omega))
    · exact absurd (hv ρ hρ (by omega)) h0
    · exact Or.inl (eq_bot_of_card_eq_zero (by omega))
  have hf : ({⊥, p, q} : Finset YoungDiagram).filter (· ∈ S) = {⊥, p, q} :=
    Finset.filter_true_of_mem fun ρ hρ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl | rfl
      exacts [h.1, hp, hq]
  have hbp : ⊥ ≠ p := hne (by omega)
  have hbq : ⊥ ≠ q := hne (by omega)
  have hend := finrank_end_eq_sum_label k h _ (Y p ⊗ Y q) hL
  rw [hf, Finset.sum_insert (by simp [hbp, hbq]), Finset.sum_pair hpq', finrank_hom_bot k h]
    at hend
  have hf' : ({⊥, p, q, μ} : Finset YoungDiagram).filter (· ∈ S) = {⊥, p, q, μ} :=
    Finset.filter_true_of_mem fun ρ hρ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl | rfl | rfl
      exacts [h.1, hp, hq, hμ]
  have low : ∀ V W : C, finrank k (𝟙_ C ⟶ V) * finrank k (𝟙_ C ⟶ W) +
      (finrank k (Y p ⟶ V) * finrank k (Y p ⟶ W) + (finrank k (Y q ⟶ V) * finrank k (Y q ⟶ W) +
        finrank k (Y μ ⟶ V) * finrank k (Y μ ⟶ W))) ≤ finrank k (V ⟶ W) := fun V W => by
    have h1 := sum_label_le k h {⊥, p, q, μ} V W
    rwa [hf', Finset.sum_insert (by simp [hbp, hbq, hne (show (⊥ : YoungDiagram).card ≠ μ.card by
      omega)]), Finset.sum_insert (by simp [hpq', hμp'.symm]), Finset.sum_pair hμq'.symm,
      finrank_hom_bot k h, finrank_hom_bot k h] at h1
  obtain ⟨hA, hB, hAB, hpBB, hqAA, hid⟩ := pair_relations k hs
  have h1 := low (Y p ⊗ Y p) (Y q ⊗ Y q)
  have hμ2 : 2 * 1 ≤ finrank k (Y μ ⟶ Y p ⊗ Y p) * finrank k (Y μ ⟶ Y q ⊗ Y q) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hA, hB, hid, hend, hAB, hpBB, hqAA] at h1
  rw [hqAA] at e2
  rw [hpBB] at e3
  generalize finrank k (Y p ⟶ Y p ⊗ Y q) = x at *
  generalize finrank k (Y q ⟶ Y p ⊗ Y q) = y at *
  have hy : y = 2 - x := by omega
  subst hy
  have ha : finrank k (Y p ⟶ Y p ⊗ Y p) = 2 - x := by omega
  rw [ha] at h1
  have hx : x ≤ 2 := by omega
  interval_cases x <;> omega

/-- **No four boxes in the product**, the counts at the two diagrams of two boxes being three
and two. -/
theorem false_of_no_four_boxes_in_product (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S)
    (h₁₁ : twoCol ∈ S)
    (hpp : finrank k (Y twoRow ⟶ (Y twoRow ⊗ Y oneBox) ⊗ Y oneBox) = 3)
    (hqp : finrank k (Y twoCol ⟶ (Y twoRow ⊗ Y oneBox) ⊗ Y oneBox) = 2)
    (hqq : finrank k (Y twoCol ⟶ (Y twoCol ⊗ Y oneBox) ⊗ Y oneBox) = 3)
    (hv : ∀ ρ ∈ S, ρ.card = 4 → finrank k (Y ρ ⟶ Y twoRow ⊗ Y twoCol) = 0) : False := by
  classical
  have hs := hasThreeSummandSquare k h h₂ h₁₁
  have hpq' : twoRow ≠ twoCol := ne_of_cells_ne (by decide)
  have hne : ∀ {α β : YoungDiagram}, α.card ≠ β.card → α ≠ β := fun hc e => hc (e ▸ rfl)
  have hpc : twoRow.card = 2 := by decide
  have hbp : ⊥ ≠ twoRow := hne (by rw [YoungDiagram.card_bot, hpc]; omega)
  have hbq : ⊥ ≠ twoCol := hne (by rw [YoungDiagram.card_bot]; decide)
  have hc := fun T : C => finrank_hom_comm k (Y twoCol) (Y twoRow) T
  have e1 := hs.finrank_hom_leftTensor k (Y twoRow)
  have e2 := hs.finrank_hom_leftTensor k (Y twoCol)
  have e3 := hs.swap.finrank_hom_leftTensor k (Y twoRow)
  have e4 := hs.swap.finrank_hom_leftTensor k (Y twoCol)
  simp only [hc, finrank_hom_label k h h₂ h₂, finrank_hom_label k h h₁₁ h₂,
    finrank_hom_label k h h₂ h₁₁, finrank_hom_label k h h₁₁ h₁₁, if_true, if_neg hpq',
    if_neg hpq'.symm] at e1 e2 e3 e4
  have hL : ∀ ρ ∈ S, finrank k (Y ρ ⟶ Y twoRow ⊗ Y twoCol) ≠ 0 →
      ρ ∈ ({⊥, twoRow, twoCol} : Finset YoungDiagram) := fun ρ hρ h0 => by
    obtain ⟨σ, hσ, hσ'⟩ := exists_two_steps k h hs h₂ hρ (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases card_two_steps hσ hσ' with e | e | e
    · exact Or.inr (eq_twoRow_or_twoCol (e.trans hpc))
    · exact absurd (hv ρ hρ (e.trans (congrArg (· + 2) hpc))) h0
    · exact Or.inl (eq_bot_of_card_eq_zero (by omega))
  have hf : ({⊥, twoRow, twoCol} : Finset YoungDiagram).filter (· ∈ S) = {⊥, twoRow, twoCol} :=
    Finset.filter_true_of_mem fun ρ hρ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl | rfl
      exacts [h.1, h₂, h₁₁]
  have sums : ∀ W : C, (∀ ρ ∈ S, finrank k (Y ρ ⟶ W) ≠ 0 →
      ρ ∈ ({⊥, twoRow, twoCol} : Finset YoungDiagram)) → finrank k (W ⟶ W) =
        finrank k (𝟙_ C ⟶ W) ^ 2 + (finrank k (Y twoRow ⟶ W) ^ 2 +
          finrank k (Y twoCol ⟶ W) ^ 2) := fun W hW => by
    rw [finrank_end_eq_sum_label k h _ W hW, hf, Finset.sum_insert (by simp [hbp, hbq]),
      Finset.sum_pair hpq', finrank_hom_bot k h]
  have hend := sums (Y twoRow ⊗ Y twoCol) hL
  obtain ⟨hA, hB, hAB, hpBB, hqAA, hid⟩ := pair_relations k hs
  have h1 := sum_label_le k h {⊥, twoRow, twoCol} (Y twoRow ⊗ Y twoRow) (Y twoCol ⊗ Y twoCol)
  rw [hf, Finset.sum_insert (by simp [hbp, hbq]), Finset.sum_pair hpq', finrank_hom_bot k h,
    finrank_hom_bot k h, hA, hB, hid, hend, hAB, hpBB, hqAA] at h1
  rw [hqAA] at e2
  rw [hpBB] at e3
  generalize finrank k (Y twoRow ⟶ Y twoRow ⊗ Y twoCol) = x at *
  generalize finrank k (Y twoCol ⟶ Y twoRow ⊗ Y twoCol) = y at *
  have hy : y = 2 - x := by omega
  subst hy
  have hx : x ≤ 2 := by omega
  have ha : finrank k (Y twoRow ⟶ Y twoRow ⊗ Y twoRow) = 2 - x := by omega
  have hb : finrank k (Y twoCol ⟶ Y twoCol ⊗ Y twoCol) = x := by omega
  rw [ha, hb] at h1
  interval_cases x <;> omega

omit [IsSemisimple C] [BraidedCategory C] in
/-- The multiplicity two steps away is the number of diagrams between, among given ones. -/
theorem finrank_two_steps_le (h : IsBoxRuleLabelling S Y) {μ ν : YoungDiagram} (hν : ν ∈ S)
    (hμ : μ ∈ S) (M : Finset YoungDiagram)
    (hM : ∀ σ ∈ S, Adjacent ν σ → Adjacent σ μ → σ ∈ M) :
    finrank k (Y μ ⟶ (Y ν ⊗ Y oneBox) ⊗ Y oneBox) ≤ M.card := by
  rw [finrank_hom_box_box k h hν hμ, ← Set.ncard_coe_finset M]
  exact Set.ncard_le_ncard fun σ hσ => hM σ hσ.1.1 hσ.1.2 hσ.2

omit [IsSemisimple C] [BraidedCategory C] in
/-- Diagrams between bound the multiplicity two steps away from below. -/
theorem le_finrank_two_steps (h : IsBoxRuleLabelling S Y) {μ ν : YoungDiagram} (hν : ν ∈ S)
    (hμ : μ ∈ S) (M : Finset YoungDiagram)
    (hM : ∀ σ ∈ M, (σ ∈ S ∧ Adjacent ν σ) ∧ Adjacent σ μ) :
    M.card ≤ finrank k (Y μ ⟶ (Y ν ⊗ Y oneBox) ⊗ Y oneBox) := by
  rw [finrank_hom_box_box k h hν hμ, ← Set.ncard_coe_finset M]
  exact Set.ncard_le_ncard (fun σ hσ => hM σ hσ)
    ((finite_setOf_oneBox ν).subset fun σ hσ => hσ.1.2)

omit [IsSemisimple C] [BraidedCategory C] in
/-- The diagrams between two diagrams of two boxes. -/
theorem finrank_two_steps_cases (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S)
    (h₁₁ : twoCol ∈ S) (h21 : hookThree ∈ S) :
    finrank k (Y twoCol ⟶ (Y twoRow ⊗ Y oneBox) ⊗ Y oneBox) = 2 ∧
      finrank k (Y twoRow ⟶ (Y twoCol ⊗ Y oneBox) ⊗ Y oneBox) = 2 ∧
      (2 ≤ finrank k (Y twoRow ⟶ (Y twoRow ⊗ Y oneBox) ⊗ Y oneBox) ∧
        finrank k (Y twoRow ⟶ (Y twoRow ⊗ Y oneBox) ⊗ Y oneBox) ≤ 3 ∧
        (threeRow ∈ S → finrank k (Y twoRow ⟶ (Y twoRow ⊗ Y oneBox) ⊗ Y oneBox) = 3)) ∧
      (2 ≤ finrank k (Y twoCol ⟶ (Y twoCol ⊗ Y oneBox) ⊗ Y oneBox) ∧
        finrank k (Y twoCol ⟶ (Y twoCol ⊗ Y oneBox) ⊗ Y oneBox) ≤ 3 ∧
        (threeCol ∈ S → finrank k (Y twoCol ⟶ (Y twoCol ⊗ Y oneBox) ⊗ Y oneBox) = 3)) := by
  classical
  have hrow := YoungDiagram.oneBox_row_two_iff
  have a1 : Adjacent twoRow oneBox := (hrow _).2 (Or.inr (Or.inr rfl))
  have a2 : Adjacent twoRow hookThree := (hrow _).2 (Or.inr (Or.inl rfl))
  have a3 : Adjacent twoRow threeRow := (hrow _).2 (Or.inl rfl)
  have b1 : Adjacent twoCol oneBox := (adjacent_twoCol_iff _).2 (Or.inr (Or.inr rfl))
  have b2 : Adjacent twoCol hookThree := (adjacent_twoCol_iff _).2 (Or.inr (Or.inl rfl))
  have b3 : Adjacent twoCol threeCol := (adjacent_twoCol_iff _).2 (Or.inl rfl)
  have sy : ∀ {α β : YoungDiagram}, Adjacent α β → Adjacent β α := Or.symm
  have ne1 : oneBox ≠ hookThree := ne_of_cells_ne (by decide)
  have cross : ∀ σ, Adjacent twoRow σ → Adjacent twoCol σ →
      σ ∈ ({hookThree, oneBox} : Finset YoungDiagram) := fun σ hσ hσ' => by
    rcases (hrow σ).1 hσ with rfl | rfl | rfl
    · rcases (adjacent_twoCol_iff threeRow).1 hσ' with e | e | e
      · exact absurd e (ne_of_cells_ne (by decide))
      · simp [e]
      · simp [e]
    · simp
    · simp
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, ⟨?_, ?_, fun h3 => le_antisymm ?_ ?_⟩,
    ?_, ?_, fun h3 => le_antisymm ?_ ?_⟩
  · exact (finrank_two_steps_le k h h₂ h₁₁ _ fun σ _ hσ hσ' => cross σ hσ (sy hσ')).trans
      Finset.card_le_two
  · refine le_of_eq_of_le (Finset.card_pair ne1).symm (le_finrank_two_steps k h h₂ h₁₁ _ ?_)
    simp [h.2.1, h21, a1, a2, sy b1, sy b2]
  · exact (finrank_two_steps_le k h h₁₁ h₂ _ fun σ _ hσ hσ' => cross σ (sy hσ') hσ).trans
      Finset.card_le_two
  · refine le_of_eq_of_le (Finset.card_pair ne1).symm (le_finrank_two_steps k h h₁₁ h₂ _ ?_)
    simp [h.2.1, h21, b1, b2, sy a1, sy a2]
  · refine le_of_eq_of_le (Finset.card_pair ne1).symm (le_finrank_two_steps k h h₂ h₂ _ ?_)
    simp [h.2.1, h21, a1, a2, sy a1, sy a2]
  iterate 2
    refine (finrank_two_steps_le k h h₂ h₂ {threeRow, hookThree, oneBox} fun σ _ hσ _ => ?_).trans
      Finset.card_le_three
    simpa using (hrow σ).1 hσ
  · refine le_of_eq_of_le (Finset.card_eq_three.2 ⟨oneBox, hookThree, threeRow, ne1,
      ne_of_cells_ne (by decide), ne_of_cells_ne (by decide), rfl⟩).symm
      (le_finrank_two_steps k h h₂ h₂ _ ?_)
    simp [h.2.1, h3, h21, a1, a2, a3, sy a1, sy a2, sy a3]
  · refine le_of_eq_of_le (Finset.card_pair ne1).symm (le_finrank_two_steps k h h₁₁ h₁₁ _ ?_)
    simp [h.2.1, h21, b1, b2, sy b1, sy b2]
  iterate 2
    refine (finrank_two_steps_le k h h₁₁ h₁₁ {threeCol, hookThree, oneBox}
      fun σ _ hσ _ => ?_).trans Finset.card_le_three
    simpa using (adjacent_twoCol_iff σ).1 hσ
  · refine le_of_eq_of_le (Finset.card_eq_three.2 ⟨oneBox, hookThree, threeCol, ne1,
      ne_of_cells_ne (by decide), ne_of_cells_ne (by decide), rfl⟩).symm
      (le_finrank_two_steps k h h₁₁ h₁₁ _ ?_)
    simp [h.2.1, h3, h21, b1, b2, b3, sy b1, sy b2, sy b3]

/-- **`[2, 1, 1]` occurs in the product**, when it is a label. -/
theorem false_of_colHook_two (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (h3 : threeRow ∈ S) (h21 : hookThree ∈ S) (h111 : threeCol ∈ S)
    (h211 : YoungDiagram.ofRowLens [2, 1, 1] (by decide) ∈ S)
    (hv : finrank k (Y (YoungDiagram.ofRowLens [2, 1, 1] (by decide)) ⟶ Y twoRow ⊗ Y twoCol) = 0) :
    False := by
  classical
  have hs := hasThreeSummandSquare k h h₂ h₁₁
  obtain ⟨hqp, hpq, ⟨-, -, hpp⟩, -, -, hqq⟩ := finrank_two_steps_cases k h h₂ h₁₁ h21
  have hpp := hpp h3
  have hqq := hqq h111
  set μ : YoungDiagram := YoungDiagram.ofRowLens [2, 1, 1] (by decide) with hμdef
  set a₀ : YoungDiagram := YoungDiagram.ofRowLens [3, 1] (by decide) with ha₀
  set b₀ : YoungDiagram := YoungDiagram.ofRowLens [2, 2] (by decide) with hb₀
  have hrow := YoungDiagram.oneBox_row_two_iff
  have hpq' : twoRow ≠ twoCol := ne_of_cells_ne (by decide)
  have hne : ∀ {α β : YoungDiagram}, α.card ≠ β.card → α ≠ β := fun hc e => hc (e ▸ rfl)
  have hb : (⊥ : YoungDiagram).card = 0 := YoungDiagram.card_bot
  have hpc : twoRow.card = 2 := by decide
  have hqc : twoCol.card = 2 := by decide
  have hμc : μ.card = 4 := by decide
  have up : ∀ {α β : YoungDiagram}, α.cells ⊆ β.cells → β.card = α.card + 1 → Adjacent α β :=
    fun hs hc => Or.inl ⟨cells_subset_iff.mp hs, hc⟩
  have hc := fun T : C => finrank_hom_comm k (Y twoCol) (Y twoRow) T
  have e1 := hs.finrank_hom_leftTensor k (Y twoRow)
  have e2 := hs.finrank_hom_leftTensor k (Y twoCol)
  have e3 := hs.swap.finrank_hom_leftTensor k (Y twoRow)
  have e4 := hs.swap.finrank_hom_leftTensor k (Y twoCol)
  have e5 := hs.finrank_hom_leftTensor k (Y μ)
  have e6 := hs.swap.finrank_hom_leftTensor k (Y μ)
  have hμp : μ ≠ twoRow := hne (by omega)
  have hμq : μ ≠ twoCol := hne (by omega)
  simp only [hc, finrank_hom_label k h h₂ h₂, finrank_hom_label k h h₁₁ h₂,
    finrank_hom_label k h h₂ h₁₁, finrank_hom_label k h h₁₁ h₁₁, finrank_hom_label k h h211 h₂,
    finrank_hom_label k h h211 h₁₁, if_true, if_neg hpq', if_neg hpq'.symm, if_neg hμp,
    if_neg hμq, hv] at e1 e2 e3 e4 e5 e6
  have hμA : 1 ≤ finrank k (Y μ ⟶ (Y twoRow ⊗ Y oneBox) ⊗ Y oneBox) := by
    refine le_of_eq_of_le (Finset.card_singleton hookThree).symm
      (le_finrank_two_steps k h h₂ h211 _ fun σ hσ => ?_)
    rw [Finset.mem_singleton] at hσ
    subst hσ
    exact ⟨⟨h21, up (by decide) (by decide)⟩, up (by decide) (by decide)⟩
  have hμB : 2 ≤ finrank k (Y μ ⟶ (Y twoCol ⊗ Y oneBox) ⊗ Y oneBox) := by
    refine le_of_eq_of_le (Finset.card_pair (a := hookThree) (b := threeCol)
      (ne_of_cells_ne (by decide))).symm (le_finrank_two_steps k h h₁₁ h211 _ fun σ hσ => ?_)
    rw [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl
    exacts [⟨⟨h21, up (by decide) (by decide)⟩, up (by decide) (by decide)⟩,
      ⟨⟨h111, up (by decide) (by decide)⟩, up (by decide) (by decide)⟩]
  have hbound : ∀ ρ ∈ S, ρ = a₀ ∨ ρ = b₀ → finrank k (Y ρ ⟶ Y twoRow ⊗ Y twoCol) ≤ 1 := by
    intro ρ hρ hab
    have hρc : ρ.card = 4 := by rcases hab with rfl | rfl <;> decide
    have h1 := hs.swap.finrank_hom_leftTensor k (Y ρ)
    rw [hc] at h1
    have hle : finrank k (Y ρ ⟶ (Y twoCol ⊗ Y oneBox) ⊗ Y oneBox) ≤ 1 := by
      refine (finrank_two_steps_le k h h₁₁ hρ {hookThree} fun σ _ hσ hσ' => ?_).trans
        (Finset.card_singleton hookThree).le
      rw [Finset.mem_singleton]
      rcases (adjacent_twoCol_iff σ).1 hσ with rfl | rfl | rfl
      · rcases hσ' with ⟨hle, -⟩ | ⟨-, hcc⟩
        · rcases hab with rfl | rfl <;> exact absurd (cells_subset_iff.mpr hle) (by decide)
        · rw [show threeCol.card = 3 by decide] at hcc; omega
      · rfl
      · rcases hσ' with ⟨-, hcc⟩ | ⟨-, hcc⟩ <;>
          rw [show oneBox.card = 1 by decide] at hcc <;> omega
    omega
  have hL : ∀ ρ ∈ S, finrank k (Y ρ ⟶ Y twoRow ⊗ Y twoCol) ≠ 0 →
      ρ ∈ ({⊥, twoRow, twoCol, a₀, b₀} : Finset YoungDiagram) := fun ρ hρ h0 => by
    obtain ⟨σ, hσ, hσ'⟩ := exists_two_steps k h hs h₂ hρ (by omega)
    obtain ⟨τ, hτ, hτ'⟩ := exists_two_steps k h hs.swap h₁₁ hρ (by rw [hc]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases card_two_steps hσ hσ' with e | e | e
    · rcases eq_twoRow_or_twoCol (e.trans hpc) with e' | e' <;> simp [e']
    · rw [hpc] at e
      have hhook : Adjacent hookThree ρ → ρ = a₀ ∨ ρ = b₀ := fun hA => by
        rcases (oneBox_hook_iff ρ).1 hA with e' | e' | e' | e' | e'
        · exact Or.inl e'
        · exact Or.inr e'
        · exact absurd hv (by rwa [e'] at h0)
        · rw [e', hpc] at e; omega
        · rw [e', hqc] at e; omega
      have hc3 : threeRow.card = 3 := by decide
      have hc3' : threeCol.card = 3 := by decide
      have hc1 : oneBox.card = 1 := by decide
      rcases (hrow σ).1 hσ with rfl | rfl | rfl
      · rcases (adjacent_twoCol_iff τ).1 hτ with rfl | rfl | rfl
        · rcases hσ' with ⟨hle, -⟩ | ⟨-, hcc⟩
          · rcases hτ' with ⟨hle', -⟩ | ⟨-, hcc⟩
            · have h5 := Finset.card_le_card
                (Finset.union_subset (cells_subset_iff.mpr hle) (cells_subset_iff.mpr hle'))
              rw [show (threeRow.cells ∪ threeCol.cells).card = 5 by decide] at h5
              change 5 ≤ ρ.card at h5
              omega
            · omega
          · (simp only [YoungDiagram.card, threeRow, oneBox] at *; omega)
        · rcases hhook hτ' with e' | e' <;> simp [e']
        · rcases hτ' with ⟨-, hcc⟩ | ⟨-, hcc⟩ <;> omega
      · rcases hhook hσ' with e' | e' <;> simp [e']
      · rcases hσ' with ⟨-, hcc⟩ | ⟨-, hcc⟩ <;>
          (simp only [YoungDiagram.card, threeRow, oneBox] at *; omega)
    · exact Or.inl (eq_bot_of_card_eq_zero (by omega))
  have hend : finrank k (Y twoRow ⊗ Y twoCol ⟶ Y twoRow ⊗ Y twoCol) ≤
      finrank k (𝟙_ C ⟶ Y twoRow ⊗ Y twoCol) ^ 2 +
        (finrank k (Y twoRow ⟶ Y twoRow ⊗ Y twoCol) ^ 2 +
          (finrank k (Y twoCol ⟶ Y twoRow ⊗ Y twoCol) ^ 2 + (1 + 1))) := by
    let g : YoungDiagram → ℕ := fun ρ =>
      if ρ = a₀ ∨ ρ = b₀ then 1 else finrank k (Y ρ ⟶ Y twoRow ⊗ Y twoCol) ^ 2
    rw [finrank_end_eq_sum_label k h _ _ hL]
    refine (Finset.sum_le_sum (g := g) fun ρ hρ => ?_).trans
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (le_of_eq ?_))
    · by_cases hab : ρ = a₀ ∨ ρ = b₀
      · simp only [g, if_pos hab]
        exact pow_le_one₀ (Nat.zero_le _) (hbound ρ (Finset.mem_filter.1 hρ).2 hab)
      · simp only [g, if_neg hab, le_refl]
    · have hac : a₀.card = 4 := by decide
      have hbc : b₀.card = 4 := by decide
      have i1 : ⊥ ≠ twoRow := hne (by omega)
      have i2 : ⊥ ≠ twoCol := hne (by omega)
      have i3 : ⊥ ≠ a₀ := hne (by omega)
      have i4 : ⊥ ≠ b₀ := hne (by omega)
      have i5 : twoRow ≠ a₀ := hne (by omega)
      have i6 : twoRow ≠ b₀ := hne (by omega)
      have i7 : twoCol ≠ a₀ := hne (by omega)
      have i8 : twoCol ≠ b₀ := hne (by omega)
      have i9 : a₀ ≠ b₀ := ne_of_cells_ne (by decide)
      rw [Finset.sum_insert (by simp [i1, i2, i3, i4]), Finset.sum_insert (by simp [hpq', i5, i6]),
        Finset.sum_insert (by simp [i7, i8]), Finset.sum_pair i9]
      simp only [g, i3, i4, i5, i6, i7, i8, or_self, or_true, true_or, if_true, if_false,
        finrank_hom_bot k h]
  have hf : ({⊥, twoRow, twoCol, μ} : Finset YoungDiagram).filter (· ∈ S) =
      {⊥, twoRow, twoCol, μ} :=
    Finset.filter_true_of_mem fun ρ hρ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
      rcases hρ with rfl | rfl | rfl | rfl
      exacts [h.1, h₂, h₁₁, h211]
  have low : ∀ V W : C, finrank k (𝟙_ C ⟶ V) * finrank k (𝟙_ C ⟶ W) +
      (finrank k (Y twoRow ⟶ V) * finrank k (Y twoRow ⟶ W) +
        (finrank k (Y twoCol ⟶ V) * finrank k (Y twoCol ⟶ W) +
          finrank k (Y μ ⟶ V) * finrank k (Y μ ⟶ W))) ≤ finrank k (V ⟶ W) := fun V W => by
    have h1 := sum_label_le k h {⊥, twoRow, twoCol, μ} V W
    rwa [hf, Finset.sum_insert (by simp [hne (show (⊥ : YoungDiagram).card ≠ twoRow.card by omega),
      hne (show (⊥ : YoungDiagram).card ≠ twoCol.card by omega),
      hne (show (⊥ : YoungDiagram).card ≠ μ.card by omega)]),
      Finset.sum_insert (by simp [hpq', hμp.symm]), Finset.sum_pair hμq.symm,
      finrank_hom_bot k h, finrank_hom_bot k h] at h1
  obtain ⟨hA, hB, hAB, hpBB, hqAA, hid⟩ := pair_relations k hs
  have h1 := low (Y twoRow ⊗ Y twoRow) (Y twoCol ⊗ Y twoCol)
  have hμ2 : 1 * 2 ≤ finrank k (Y μ ⟶ Y twoRow ⊗ Y twoRow) *
      finrank k (Y μ ⟶ Y twoCol ⊗ Y twoCol) := Nat.mul_le_mul (by omega) (by omega)
  rw [hA, hB, hid, hpBB, hqAA] at h1
  rw [hAB] at hend
  rw [hqAA] at e2
  rw [hpBB] at e3
  generalize finrank k (Y twoRow ⟶ Y twoRow ⊗ Y twoCol) = x at *
  generalize finrank k (Y twoCol ⟶ Y twoRow ⊗ Y twoCol) = y at *
  have hy : y = 2 - x := by omega
  subst hy
  have hx : x ≤ 2 := by omega
  have ha : finrank k (Y twoRow ⟶ Y twoRow ⊗ Y twoRow) = 2 - x := by omega
  have hb' : finrank k (Y twoCol ⟶ Y twoCol ⊗ Y twoCol) = x := by omega
  rw [ha, hb'] at h1
  interval_cases x <;> omega

include k in
/-- **Four boxes in the product of `[2]` and `[1, 1]`.** The product of the objects of these two
diagrams has a constituent with four boxes, and `[2, 1, 1]` is one if it is a label along with
`[3]` and `[1, 1, 1]`. -/
theorem false_of_hom_twoRow_twoCol_eq_zero (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S)
    (h₁₁ : twoCol ∈ S)
    (h₃ : (threeRow ∈ S ∧ hookThree ∈ S ∧ YoungDiagram.ofRowLens [3, 1] (by decide) ∈ S) ∨
      (hookThree ∈ S ∧ threeCol ∈ S ∧ YoungDiagram.ofRowLens [2, 1, 1] (by decide) ∈ S) ∨
      (threeRow ∈ S ∧ hookThree ∈ S ∧ threeCol ∈ S))
    (hv : (∀ μ ∈ S, μ.card = 4 → ∀ f : Y μ ⟶ Y twoRow ⊗ Y twoCol, f = 0) ∨
      (threeRow ∈ S ∧ threeCol ∈ S ∧ KazhdanWenzl.colHook 2 ∈ S ∧
        ∀ f : Y (KazhdanWenzl.colHook 2) ⟶ Y twoRow ⊗ Y twoCol, f = 0)) : False := by
  classical
  have h21 : hookThree ∈ S := by rcases h₃ with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ <;> exact h
  rcases hv with hv | ⟨h3, h111, h211, hv⟩
  · have hs := hasThreeSummandSquare k h h₂ h₁₁
    have hv' : ∀ ρ ∈ S, ρ.card = 4 → finrank k (Y ρ ⟶ Y twoRow ⊗ Y twoCol) = 0 :=
      fun ρ hρ hc => finrank_hom_eq_zero_of_forall k (hv ρ hρ hc)
    have up : ∀ {α β : YoungDiagram}, α.cells ⊆ β.cells → β.card = α.card + 1 → Adjacent α β :=
      fun hs hc => Or.inl ⟨cells_subset_iff.mp hs, hc⟩
    obtain ⟨hqp, hpq, ⟨hpp, hpp', hpp3⟩, hqq, hqq', hqq3⟩ :=
      finrank_two_steps_cases k h h₂ h₁₁ h21
    have pos : ∀ {μ ν : YoungDiagram}, μ ∈ S → ν ∈ S → ν.cells ⊆ hookThree.cells →
        hookThree.cells ⊆ μ.cells → μ.card = 4 → ν.card = 2 →
        finrank k (Y μ ⟶ (Y ν ⊗ Y oneBox) ⊗ Y oneBox) ≠ 0 := fun {μ ν} hμ hν hs1 hs2 hμc hνc => by
      have h1 := le_finrank_two_steps k h hν hμ {hookThree} fun σ hσ => by
        rw [Finset.mem_singleton] at hσ
        subst hσ
        exact ⟨⟨h21, up hs1 (by rw [hνc]; decide)⟩, up hs2 (by rw [hμc]; decide)⟩
      rw [Finset.card_singleton] at h1
      omega
    rcases h₃ with ⟨h3, -, h31⟩ | ⟨-, h111, h211⟩ | ⟨h3, -, h111⟩
    · refine false_of_four_boxes k h hs h₂ h₁₁ (by decide) (fun ρ => eq_twoRow_or_twoCol)
        (hpp3 h3) hqp hpq hqq hqq' h31 (by decide) ?_
        (pos h31 h₁₁ (by decide) (by decide) (by decide) (by decide)) hv'
      refine le_of_eq_of_le (Finset.card_pair (a := threeRow) (b := hookThree)
        (ne_of_cells_ne (by decide))).symm (le_finrank_two_steps k h h₂ h31 _ fun σ hσ => ?_)
      rw [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl
      exacts [⟨⟨h3, up (by decide) (by decide)⟩, up (by decide) (by decide)⟩,
        ⟨⟨h21, up (by decide) (by decide)⟩, up (by decide) (by decide)⟩]
    · refine false_of_four_boxes k h hs.swap h₁₁ h₂ (by decide)
        (fun ρ hρ => (eq_twoRow_or_twoCol hρ).symm) (hqq3 h111) hpq hqp hpp hpp' h211 (by decide) ?_
        (pos h211 h₂ (by decide) (by decide) (by decide) (by decide))
        (fun ρ hρ hc => (finrank_hom_comm k _ _ _).trans (hv' ρ hρ hc))
      refine le_of_eq_of_le (Finset.card_pair (a := threeCol) (b := hookThree)
        (ne_of_cells_ne (by decide))).symm (le_finrank_two_steps k h h₁₁ h211 _ fun σ hσ => ?_)
      rw [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl
      exacts [⟨⟨h111, up (by decide) (by decide)⟩, up (by decide) (by decide)⟩,
        ⟨⟨h21, up (by decide) (by decide)⟩, up (by decide) (by decide)⟩]
    · exact false_of_no_four_boxes_in_product k h h₂ h₁₁ (hpp3 h3) hqp (hqq3 h111) hv'
  · have e : KazhdanWenzl.colHook 2 = YoungDiagram.ofRowLens [2, 1, 1] (by decide) :=
      YoungDiagram.ext (by decide)
    rw [e] at h211
    exact false_of_colHook_two k h h₂ h₁₁ h3 h21 h111 h211
      (by rw [← e]; exact finrank_hom_eq_zero_of_forall k hv)

end IsBoxRuleLabelling

end TubaWenzl
