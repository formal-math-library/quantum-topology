import Canon.Lemmas.BoxRule.IsingRule
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.SelfDualSummands
import Canon.Lemmas.Semisimple.TensorClass
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The tensor square of the one-box object of a labelled category

Let the simple objects of a semisimple braided tensor category be labelled by a set `S` of
diagrams under the one-box rule, with the diagrams `[2]` and `[1, 1]` in `S`, and let `X` be the
object of the one-box diagram.

* `TubaWenzl.IsBoxRuleLabelling.finrank_hom_box`, `finrank_hom_box_box`: the multiplicities in
  products with one and with two copies of `X`.
* `TubaWenzl.IsBoxRuleLabelling.hasThreeSummandSquare`: `X ⊗ X` has the three summands `[2]`,
  `[1, 1]` and the empty diagram.
* `TubaWenzl.IsBoxRuleLabelling.eigenvalue_ne`: the braiding has different eigenvalues on `[2]`
  and on `[1, 1]` when `S` contains `[3]`, `[2, 1]`, `[3, 1]`, or `[2, 1]`, `[1, 1, 1]`,
  `[2, 1, 1]`, or the three diagrams with three boxes.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits TensorCat Module YoungDiagram

universe w v u

/-- The diagram of three boxes in one row. -/
abbrev threeRow : YoungDiagram :=
  YoungDiagram.ofRowLens [3] (by decide)

/-- The hook of three boxes. -/
abbrev hookThree : YoungDiagram :=
  YoungDiagram.ofRowLens [2, 1] (by decide)

/-- The diagram of three boxes in one column. -/
abbrev threeCol : YoungDiagram :=
  YoungDiagram.ofRowLens [1, 1, 1] (by decide)

/-- A diagram of two boxes is a row or a column. -/
theorem eq_twoRow_or_twoCol {μ : YoungDiagram} (h : μ.card = 2) : μ = twoRow ∨ μ = twoCol := by
  obtain ⟨ν, hle, hc⟩ := exists_lower_adjacent (μ := μ) (by omega)
  obtain ⟨ρ, hle', hc'⟩ := exists_lower_adjacent (μ := ν) (by omega)
  obtain rfl := YoungDiagram.eq_bot_of_card_eq_zero (show ρ.card = 0 by omega)
  obtain rfl := (oneBox_bot_iff ν).1 (Or.inl ⟨hle', by omega⟩)
  rcases (oneBox_box_iff μ).1 (Or.inl ⟨hle, hc⟩) with h' | h' | h'
  · subst h'
    simp [YoungDiagram.card_bot] at h
  · exact Or.inl h'
  · exact Or.inr h'

/-- The diagrams one box away from the column of two boxes. -/
theorem adjacent_twoCol_iff (ν : YoungDiagram) :
    Adjacent twoCol ν ↔ ν = threeCol ∨ ν = hookThree ∨ ν = oneBox := by
  have hcard : twoCol.card = 2 := by decide
  constructor
  · rintro (⟨hle, hc⟩ | ⟨hle, hc⟩)
    · obtain ⟨⟨i, j⟩, hcμ, hins, h1, h2⟩ := exists_cell_of_le_of_card hle hc
      simp only [← mem_cells, show twoCol.cells = {(0, 0), (1, 0)} by decide, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq] at hcμ h1 h2
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 2 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
      · exact Or.inl (YoungDiagram.ext (by rw [hins]; decide))
      · exact Or.inr (Or.inl (YoungDiagram.ext (by rw [hins]; decide)))
    · obtain ⟨ρ, hle', hc'⟩ := exists_lower_adjacent (μ := ν) (by omega)
      obtain rfl := YoungDiagram.eq_bot_of_card_eq_zero (show ρ.card = 0 by omega)
      exact Or.inr (Or.inr ((oneBox_bot_iff ν).1 (Or.inl ⟨hle', by omega⟩)))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨cells_subset_iff.mp (by decide), by decide⟩
    · exact Or.inl ⟨cells_subset_iff.mp (by decide), by decide⟩
    · exact Or.inr ⟨cells_subset_iff.mp (by decide), by decide⟩

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C] {S : Set YoungDiagram}
  {Y : YoungDiagram → C}

namespace IsBoxRuleLabelling

omit [IsAlgClosed k] [Linear k C] [IsTensor k C] [IsSemisimple C] in
/-- Labels with isomorphic objects are equal. -/
theorem label_eq (h : IsBoxRuleLabelling S Y) {μ ν : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S)
    (e : Nonempty (Y μ ≅ Y ν)) : μ = ν :=
  (h.2.2.2.2.1 (Y μ) (h.2.2.2.1 μ hμ)).unique ⟨hμ, ⟨Iso.refl _⟩⟩ ⟨hν, e⟩

variable (k)

open Classical in
omit [IsSemisimple C] in
/-- The multiplicity of a labelled object in another. -/
theorem finrank_hom_label (h : IsBoxRuleLabelling S Y) {μ ν : YoungDiagram} (hμ : μ ∈ S)
    (hν : ν ∈ S) : finrank k (Y μ ⟶ Y ν) = if μ = ν then 1 else 0 := by
  have := h.2.2.2.1 μ hμ
  have := h.2.2.2.1 ν hν
  split_ifs with e
  · subst e
    exact finrank_end_simple k _
  · exact finrank_hom_simple_eq_zero k ⟨fun i => e (label_eq h hμ hν ⟨i⟩)⟩

open Classical in
omit [IsSemisimple C] in
/-- The multiplicity of a labelled object in the product of another with the one-box object. -/
theorem finrank_hom_box (h : IsBoxRuleLabelling S Y) {μ ν : YoungDiagram} (hν : ν ∈ S)
    (hμ : μ ∈ S) :
    finrank k (Y μ ⟶ Y ν ⊗ Y oneBox) = if Adjacent ν μ then 1 else 0 := by
  have hfin := fun Z W : C => IsLocallyFinite.finite_hom (k := k) Z W
  obtain ⟨hb, ⟨e⟩⟩ := h.2.2.2.2.2 ν hν
  have : Finite {ρ // ρ ∈ S ∧ Adjacent ν ρ} :=
    ((finite_setOf_oneBox ν).subset fun ρ hρ => hρ.2).to_subtype
  have : Fintype {ρ // ρ ∈ S ∧ Adjacent ν ρ} := Fintype.ofFinite _
  rw [(Linear.homCongr k (Iso.refl _) e).finrank_eq,
    Semisimple.finrank_hom_biproduct_eq_sum]
  rw [Finset.sum_congr rfl fun ρ _ => finrank_hom_label k h hμ ρ.2.1]
  split_ifs with ha
  · rw [Finset.sum_eq_single ⟨μ, hμ, ha⟩]
    · simp
    · exact fun ρ _ hρ => if_neg fun e => hρ (Subtype.ext e.symm)
    · exact fun hc => absurd (Finset.mem_univ _) hc
  · exact Finset.sum_eq_zero fun ρ _ => if_neg fun e => ha (by rw [e]; exact ρ.2.2)

open Classical in
omit [IsSemisimple C] in
/-- The multiplicity of a labelled object in the product of another with two one-box objects is
the number of diagrams in between. -/
theorem finrank_hom_box_box (h : IsBoxRuleLabelling S Y) {μ ν : YoungDiagram} (hν : ν ∈ S)
    (hμ : μ ∈ S) :
    finrank k (Y μ ⟶ (Y ν ⊗ Y oneBox) ⊗ Y oneBox) =
      {ρ : YoungDiagram | (ρ ∈ S ∧ Adjacent ν ρ) ∧ Adjacent ρ μ}.ncard := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin := fun Z W : C => IsLocallyFinite.finite_hom (k := k) Z W
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨hb, ⟨e⟩⟩ := h.2.2.2.2.2 ν hν
  have : Finite {ρ // ρ ∈ S ∧ Adjacent ν ρ} :=
    ((finite_setOf_oneBox ν).subset fun ρ hρ => hρ.2).to_subtype
  have : Fintype {ρ // ρ ∈ S ∧ Adjacent ν ρ} := Fintype.ofFinite _
  rw [(Linear.homCongr k (Iso.refl _) (whiskerRightIso e (Y oneBox) ≪≫
    rightDistributor _ _)).finrank_eq, Semisimple.finrank_hom_biproduct_eq_sum]
  rw [Finset.sum_congr rfl fun ρ _ => finrank_hom_box k h ρ.2.1 hμ, Finset.sum_boole,
    Nat.cast_id, ← Nat.card_coe_set_eq]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun ρ => Adjacent ρ μ)

omit [IsAlgClosed k] [IsSemisimple C] in
include k in
/-- The one-box object squares to three summands. -/
theorem hasThreeSummandSquare (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) :
    HasThreeSummandSquare (Y oneBox) (Y twoRow) (Y twoCol) := by
  classical
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨h0, h1, ⟨u⟩, hs, -, hrule⟩ := id h
  have hne : ∀ {μ : YoungDiagram}, μ.card ≠ 0 → μ ∈ S → IsEmpty (𝟙_ C ≅ Y μ) := fun hc hμ =>
    ⟨fun e => hc (by rw [← label_eq h h0 hμ ⟨u.symm ≪≫ e⟩, YoungDiagram.card_bot])⟩
  refine ⟨hs _ h1, hs _ h₂, hs _ h₁₁, hne (by decide) h₂, hne (by decide) h₁₁,
    ⟨fun e => ne_of_cells_ne (by decide) (label_eq h h₂ h₁₁ ⟨e⟩)⟩, ?_⟩
  obtain ⟨hb, ⟨e⟩⟩ := hrule oneBox h1
  let g : Fin 3 → {ρ // ρ ∈ S ∧ Adjacent oneBox ρ} :=
    ![⟨⊥, h0, (oneBox_box_iff _).2 (Or.inl rfl)⟩,
      ⟨twoRow, h₂, (oneBox_box_iff _).2 (Or.inr (Or.inl rfl))⟩,
      ⟨twoCol, h₁₁, (oneBox_box_iff _).2 (Or.inr (Or.inr rfl))⟩]
  have hg : Function.Bijective g := by
    refine ⟨fun i j hij => ?_, fun ρ => ?_⟩
    · have hij' : (g i).1.cells = (g j).1.cells := by rw [hij]
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij' (by simp [g, YoungDiagram.cells_bot]; decide)
    · rcases (oneBox_box_iff ρ.1).1 ρ.2.2 with hρ | hρ | hρ
      exacts [⟨0, Subtype.ext hρ.symm⟩, ⟨1, Subtype.ext hρ.symm⟩, ⟨2, Subtype.ext hρ.symm⟩]
  let w : ⨁ (fun i => Y (g i).1) ≅ ⨁ fun ρ : {ρ // ρ ∈ S ∧ Adjacent oneBox ρ} => Y ρ.1 :=
    biproduct.whiskerEquiv (f := fun i => Y (g i).1)
      (g := fun ρ : {ρ // ρ ∈ S ∧ Adjacent oneBox ρ} => Y ρ.1) (Equiv.ofBijective g hg)
      fun _ => Iso.refl _
  rw [GrothendieckRing.mk_eq_of_iso (e ≪≫ w.symm)]
  change (GrothendieckRing.mk (biproduct.bicone fun i => Y (g i).1).pt : GrothendieckRing C) = _
  rw [GrothendieckRing.mk_eq_sum_of_bicone _ (biproduct.isBilimit _), Fin.sum_univ_three,
    ← GrothendieckRing.mk_unit, GrothendieckRing.mk_eq_of_iso u]
  rfl

variable [BraidedCategory C]

/-- **The eigenvalues on `[2]` and on `[1, 1]` differ**, for the label sets of orthogonal and
symplectic type. -/
theorem eigenvalue_ne (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (hP : (threeRow ∈ S ∧ hookThree ∈ S ∧ YoungDiagram.ofRowLens [3, 1] (by decide) ∈ S) ∨
      (hookThree ∈ S ∧ threeCol ∈ S ∧ YoungDiagram.ofRowLens [2, 1, 1] (by decide) ∈ S) ∨
      (threeRow ∈ S ∧ hookThree ∈ S ∧ threeCol ∈ S))
    {a b c : k} (he : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) a b c) : a ≠ b := by
  classical
  have hq := hasThreeSummandSquare k h h₂ h₁₁
  obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, -, hc⟩ := he
  have h1 : oneBox ∈ S := h.2.1
  have hout : ∀ {μ : YoungDiagram}, μ ∈ S → μ.card = 4 →
      finrank k (Y μ ⟶ Y oneBox ⊗ Y oneBox) = 0 := fun {μ} hμ h4 => by
    rw [finrank_hom_box k h h1 hμ, if_neg]
    have hc1 : oneBox.card = 1 := by decide
    rintro (⟨-, e⟩ | ⟨-, e⟩) <;> omega
  have hrow := YoungDiagram.oneBox_row_two_iff
  have up : ∀ {μ ν : YoungDiagram}, μ.cells ⊆ ν.cells → ν.card = μ.card + 1 → Adjacent μ ν :=
    fun hs hc => Or.inl ⟨cells_subset_iff.mp hs, hc⟩
  have two : ∀ {μ ν ρ₁ ρ₂ : YoungDiagram}, ν ∈ S → μ ∈ S → ρ₁ ≠ ρ₂ →
      ((ρ₁ ∈ S ∧ Adjacent ν ρ₁) ∧ Adjacent ρ₁ μ) → ((ρ₂ ∈ S ∧ Adjacent ν ρ₂) ∧ Adjacent ρ₂ μ) →
      2 ≤ finrank k (Y μ ⟶ (Y ν ⊗ Y oneBox) ⊗ Y oneBox) := fun {μ ν ρ₁ ρ₂} hν hμ hne h₁ h₂ => by
    rw [finrank_hom_box_box k h hν hμ, ← Set.ncard_pair hne]
    exact Set.ncard_le_ncard (Set.insert_subset h₁ (Set.singleton_subset_iff.2 h₂))
      ((finite_setOf_oneBox ν).subset fun ρ hρ => hρ.1.2)
  have one : ∀ {μ ν ρ : YoungDiagram}, ν ∈ S → μ ∈ S →
      ((ρ ∈ S ∧ Adjacent ν ρ) ∧ Adjacent ρ μ) →
      finrank k (Y μ ⟶ (Y ν ⊗ Y oneBox) ⊗ Y oneBox) ≠ 0 := fun {μ ν ρ} hν hμ hρ => by
    rw [finrank_hom_box_box k h hν hμ]
    exact ((Set.ncard_pos ((finite_setOf_oneBox ν).subset fun ρ hρ => hρ.1.2)).2 ⟨ρ, hρ⟩).ne'
  have count : ∀ {ν : YoungDiagram} {p q : YoungDiagram}, ν ∈ S → p ∈ S → q ∈ S →
      p ≠ q → oneBox ≠ p → oneBox ≠ q →
      (∀ ρ, Adjacent ν ρ ↔ ρ = p ∨ ρ = q ∨ ρ = oneBox) →
      finrank k (Y ν ⟶ (Y ν ⊗ Y oneBox) ⊗ Y oneBox) = 3 := fun {ν p q} hν hp hq hpq hop hoq hi => by
    have hset : {ρ : YoungDiagram | (ρ ∈ S ∧ Adjacent ν ρ) ∧ Adjacent ρ ν} = {oneBox, p, q} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨-, hρ⟩, -⟩
        rcases (hi ρ).1 hρ with e | e | e <;> simp [e]
      · intro hρ
        have hadj : Adjacent ν ρ := (hi ρ).2 (by tauto)
        refine ⟨⟨?_, hadj⟩, hadj.symm⟩
        rcases hρ with rfl | rfl | rfl <;> assumption
    rw [finrank_hom_box_box k h hν hν, hset]
    exact Set.ncard_eq_three.2 ⟨_, _, _, hop, hoq, hpq, rfl⟩
  rcases hP with ⟨h3, h21, h31⟩ | ⟨h21, h111, h211⟩ | ⟨h3, h21, h111⟩
  · have := h.2.2.2.1 _ h31
    refine hq.eigenvalue_ne_of_outside k ha hb hc (μ := Y (YoungDiagram.ofRowLens [3, 1] _))
      (hout h31 (by decide))
      (two h₂ h31 (ne_of_cells_ne (by decide))
        ⟨⟨h3, (hrow _).2 (Or.inl rfl)⟩, up (by decide) (by decide)⟩
        ⟨⟨h21, (hrow _).2 (Or.inr (Or.inl rfl))⟩, up (by decide) (by decide)⟩)
      (one h₁₁ h31 ⟨⟨h21, (adjacent_twoCol_iff _).2 (Or.inr (Or.inl rfl))⟩,
        up (by decide) (by decide)⟩) ?_
    exact (count h₂ h3 h21 (ne_of_cells_ne (by decide)) (ne_of_cells_ne (by decide))
      (ne_of_cells_ne (by decide)) hrow).ge
  · have := h.2.2.2.1 _ h211
    refine (hq.swap.eigenvalue_ne_of_outside k hb ha hc
      (μ := Y (YoungDiagram.ofRowLens [2, 1, 1] _))
      (hout h211 (by decide))
      (two h₁₁ h211 (ne_of_cells_ne (by decide))
        ⟨⟨h111, (adjacent_twoCol_iff _).2 (Or.inl rfl)⟩, up (by decide) (by decide)⟩
        ⟨⟨h21, (adjacent_twoCol_iff _).2 (Or.inr (Or.inl rfl))⟩, up (by decide) (by decide)⟩)
      (one h₂ h211 ⟨⟨h21, (hrow _).2 (Or.inr (Or.inl rfl))⟩, up (by decide) (by decide)⟩) ?_).symm
    exact (count h₁₁ h111 h21 (ne_of_cells_ne (by decide)) (ne_of_cells_ne (by decide))
      (ne_of_cells_ne (by decide)) adjacent_twoCol_iff).ge
  · have hset₂ : {ρ : YoungDiagram | (ρ ∈ S ∧ Adjacent twoRow ρ) ∧ Adjacent ρ twoCol} =
        {oneBox, hookThree} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨-, h₁⟩, h₂'⟩
        rcases (hrow ρ).1 h₁ with rfl | rfl | rfl
        · rcases (adjacent_twoCol_iff threeRow).1 h₂'.symm with e | e | e
          · exact absurd e (ne_of_cells_ne (by decide))
          · exact Or.inr e
          · exact Or.inl e
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨h1, (hrow _).2 (Or.inr (Or.inr rfl))⟩, up (by decide) (by decide)⟩
        · exact ⟨⟨h21, (hrow _).2 (Or.inr (Or.inl rfl))⟩,
            Or.symm (up (by decide) (by decide))⟩
    have hBA : finrank k (Y twoCol ⟶ (Y twoRow ⊗ Y oneBox) ⊗ Y oneBox) = 2 := by
      rw [finrank_hom_box_box k h h₂ h₁₁, hset₂]
      exact Set.ncard_pair (ne_of_cells_ne (by decide))
    have hAB : finrank k (Y twoRow ⟶ (Y twoCol ⊗ Y oneBox) ⊗ Y oneBox) = 2 := by
      have hsymm : {ρ : YoungDiagram | (ρ ∈ S ∧ Adjacent twoCol ρ) ∧ Adjacent ρ twoRow} =
          {oneBox, hookThree} := by
        rw [← hset₂]
        ext ρ
        exact ⟨fun hρ => ⟨⟨hρ.1.1, hρ.2.symm⟩, hρ.1.2.symm⟩,
          fun hρ => ⟨⟨hρ.1.1, hρ.2.symm⟩, hρ.1.2.symm⟩⟩
      rw [finrank_hom_box_box k h h₁₁ h₂, hsymm]
      exact Set.ncard_pair (ne_of_cells_ne (by decide))
    exact hq.eigenvalue_ne_of_selfDual k ha hb hc
      (count h₂ h3 h21 (ne_of_cells_ne (by decide)) (ne_of_cells_ne (by decide))
        (ne_of_cells_ne (by decide)) hrow) hBA hAB
      (count h₁₁ h111 h21 (ne_of_cells_ne (by decide)) (ne_of_cells_ne (by decide))
        (ne_of_cells_ne (by decide)) adjacent_twoCol_iff) (hq.finrank_unit_left_self k)

end IsBoxRuleLabelling

end TubaWenzl
