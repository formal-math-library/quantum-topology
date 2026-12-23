/-
Two one-box labellings of one braided category whose generators have isomorphic squares.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.SquareSteps
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.TwoNeighbours

/-!
# Generators with isomorphic squares

Let the simple objects of a semisimple braided tensor category be labelled under the one-box rule in
two ways, with the same objects of two boxes.

* `TubaWenzl.ncard_between_eq`: the numbers of paths of two steps from the second generator.
* `TubaWenzl.IsRegularLabelling.exists_tensor_iso`: the second generator is the product of the first
  with a labelled object.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl Module

universe w v u

section

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C] {S S' : Set YoungDiagram}
  {X Y : YoungDiagram → C}

/-- The labels between the generator and a label. -/
theorem between_oneBox_iff (τ σ : YoungDiagram) : Adjacent oneBox τ ∧ Adjacent τ σ ↔
    (τ = ⊥ ∧ σ = oneBox) ∨ (τ = twoRow ∧ (σ = threeRow ∨ σ = hookThree ∨ σ = oneBox)) ∨
      (τ = twoCol ∧ (σ = threeCol ∨ σ = hookThree ∨ σ = oneBox)) := by
  rw [show Adjacent oneBox τ ↔ _ from YoungDiagram.oneBox_box_iff τ]
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩
    · exact .inl ⟨rfl, (YoungDiagram.oneBox_bot_iff σ).1 h⟩
    · exact .inr (.inl ⟨rfl, (YoungDiagram.oneBox_row_two_iff σ).1 h⟩)
    · exact .inr (.inr ⟨rfl, (adjacent_twoCol_iff σ).1 h⟩)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨.inl rfl, (YoungDiagram.oneBox_bot_iff σ).2 h⟩
    · exact ⟨.inr (.inl rfl), (YoungDiagram.oneBox_row_two_iff σ).2 h⟩
    · exact ⟨.inr (.inr rfl), (adjacent_twoCol_iff σ).2 h⟩

/-- The numbers of diagrams between the generator and the diagrams two steps away. -/
theorem ncard_between_oneBox (h₀ : ⊥ ∈ S) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) :
    {τ | (τ ∈ S ∧ Adjacent oneBox τ) ∧ Adjacent τ threeRow}.ncard ≤ 1 ∧
      {τ | (τ ∈ S ∧ Adjacent oneBox τ) ∧ Adjacent τ threeCol}.ncard ≤ 1 ∧
      {τ | (τ ∈ S ∧ Adjacent oneBox τ) ∧ Adjacent τ hookThree}.ncard ≤ 2 ∧
      3 ≤ {τ | (τ ∈ S ∧ Adjacent oneBox τ) ∧ Adjacent τ oneBox}.ncard := by
  have ne : ∀ {μ ν : YoungDiagram}, μ.cells ≠ ν.cells → μ = ν → False :=
    fun h e => h (congrArg _ e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_singleton twoRow]
    refine Set.ncard_le_ncard fun τ hτ => ?_
    rcases (between_oneBox_iff τ _).1 ⟨hτ.1.2, hτ.2⟩ with ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e | e | e⟩
    exacts [(ne (by decide) e).elim, e, (ne (by decide) e).elim, (ne (by decide) e).elim,
      (ne (by decide) e).elim]
  · rw [← Set.ncard_singleton twoCol]
    refine Set.ncard_le_ncard fun τ hτ => ?_
    rcases (between_oneBox_iff τ _).1 ⟨hτ.1.2, hτ.2⟩ with ⟨-, e⟩ | ⟨-, e | e | e⟩ | ⟨e, -⟩
    exacts [(ne (by decide) e).elim, (ne (by decide) e).elim, (ne (by decide) e).elim,
      (ne (by decide) e).elim, e]
  · refine (Set.ncard_le_ncard (t := {twoRow, twoCol}) fun τ hτ => ?_).trans
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    rcases (between_oneBox_iff τ _).1 ⟨hτ.1.2, hτ.2⟩ with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
    exacts [(ne (by decide) e).elim, .inl e, .inr e]
  · rw [← Set.ncard_eq_three.2 ⟨⊥, twoRow, twoCol, fun e => ne (by decide) e,
      fun e => ne (by decide) e, fun e => ne (by decide) e, rfl⟩]
    have key : ∀ {τ : YoungDiagram}, τ ∈ S → _ → (τ ∈ S ∧ Adjacent oneBox τ) ∧ Adjacent τ oneBox :=
      fun {τ} hτ h => and_assoc.2 ⟨hτ, (between_oneBox_iff τ oneBox).2 h⟩
    refine Set.ncard_le_ncard (fun τ hτ => ?_)
      ((YoungDiagram.finite_setOf_oneBox oneBox).subset fun τ hτ => hτ.1.2)
    rcases hτ with rfl | rfl | rfl
    exacts [key h₀ (.inl ⟨rfl, rfl⟩), key h₂ (.inr (.inl ⟨rfl, .inr (.inr rfl)⟩)),
      key h₁₁ (.inr (.inr ⟨rfl, .inr (.inr rfl)⟩))]

variable (k) in
include k in
/-- If the generators have isomorphic squares, the number of paths of two steps from the second
generator to an object is the same in both labellings. -/
theorem ncard_between_eq (h : IsBoxRuleLabelling S X) (h' : IsBoxRuleLabelling S' Y)
    (hsq : (GrothendieckRing.mk (X oneBox ⊗ X oneBox) : GrothendieckRing C) =
      GrothendieckRing.mk (Y oneBox ⊗ Y oneBox)) {lam κ σ : YoungDiagram} (hl : lam ∈ S)
    (e : Y oneBox ≅ X lam) (hκ : κ ∈ S) (hσ : σ ∈ S') (f : Y σ ≅ X κ) :
    {ν | (ν ∈ S ∧ Adjacent lam ν) ∧ Adjacent ν κ}.ncard =
      {τ | (τ ∈ S' ∧ Adjacent oneBox τ) ∧ Adjacent τ σ}.ncard := by
  obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom k (Y σ)
  rw [← IsBoxRuleLabelling.finrank_hom_box_box k h hl hκ,
    ← IsBoxRuleLabelling.finrank_hom_box_box k h' h'.2.1 hσ,
    (Linear.homCongr k f.symm (Iso.refl _)).finrank_eq, ← Nat.cast_inj (R := ℤ), ← hm, ← hm]
  simp only [GrothendieckRing.mk_tensor, mul_assoc] at hsq ⊢
  rw [hsq, GrothendieckRing.mk_eq_of_iso e]

omit [IsAlgClosed k] [Linear k C] [IsTensor k C] [IsSemisimple C] in
/-- The product of the generator with the object of a label with one neighbour. -/
theorem IsBoxRuleLabelling.nonempty_iso_of_forall_eq (h : IsBoxRuleLabelling S X)
    {μ κ : YoungDiagram} (hμ : μ ∈ S) (hκ : κ ∈ S) (ha : Adjacent μ κ)
    (hN : ∀ ν ∈ S, Adjacent μ ν → ν = κ) : Nonempty (X μ ⊗ X oneBox ≅ X κ) := by
  obtain ⟨s, hs⟩ := exists_boxRetracts h hμ
  let _ : Unique (BoxNbr S μ) := ⟨⟨⟨κ, hκ, ha⟩⟩, fun ν => Subtype.ext (hN ν.1 ν.2.1 ν.2.2)⟩
  rw [Fintype.sum_unique] at hs
  exact ⟨⟨(s ⟨κ, hκ, ha⟩).r, (s ⟨κ, hκ, ha⟩).i, hs, (s ⟨κ, hκ, ha⟩).retract⟩⟩

end

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsTensor ℂ C] [IsSemisimple C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {S S' : Set YoungDiagram} {X Y : YoungDiagram → C} {l n n' : ℕ} {q r γ q' r' γ' : ℂ}

/-- A neighbour `ν` of the label `lam` has no further neighbour `ρ` alone, if the double braidings
along the steps to `ν` and to `ρ` differ by the square of an eigenvalue. -/
theorem IsRegularLabelling.false_of_two_neighbours (R : IsRegularLabelling S X l n q r γ) {V : C}
    {lam ν ρ : YoungDiagram} (hl : lam ∈ S) (hν : ν ∈ S) (hρ : ρ ∈ S) (e : V ≅ X lam)
    (hne : lam ≠ ρ) (hN : ∀ κ ∈ S, (Adjacent ν κ ↔ κ = lam ∨ κ = ρ)) {s : ℂ}
    (hs : s = γ * q ∨ s = -γ * q⁻¹)
    (hv : ∀ {m z : ℂ}, (∀ f : X ν ⟶ V ⊗ X oneBox, f ≫ monodromy V (X oneBox) = m • f) →
      (∀ f : X ρ ⟶ X ν ⊗ X oneBox, f ≫ monodromy (X ν) (X oneBox) = z • f) → z = s ^ 2 * m) :
    False := by
  have h := R.labelling
  have := h.2.2.2.1 ν hν
  have := h.2.2.2.1 ρ hρ
  obtain ⟨_, δ, hX⟩ := R.exists_crossingData
  have h1 : Adjacent lam ν := ((hN lam hl).2 (.inl rfl)).symm
  obtain ⟨t, w, -, hti, htr⟩ := exists_stepValues (k := ℂ) h hl e
  set ν₀ : BoxNbr S lam := ⟨ν, hν, h1⟩
  obtain ⟨m, hm⟩ := exists_forall_comp_monodromy_eq (k := ℂ) h hl e hν
  obtain ⟨m₁, hm₁⟩ := exists_forall_comp_monodromy_eq (k := ℂ) h hν (Iso.refl _) hl
  obtain ⟨m₂, hm₂⟩ := exists_forall_comp_monodromy_eq (k := ℂ) h hν (Iso.refl _) hρ
  have hi : (t ν₀).i ≠ 0 := fun h0 => id_nonzero (X ν) (by
    rw [← (t ν₀).retract, h0, Limits.zero_comp])
  have hr : (t ν₀).r ≠ 0 := fun h0 => id_nonzero (X ν) (by
    rw [← (t ν₀).retract, h0, Limits.comp_zero])
  have hw : w ν₀ = m := smul_left_injective ℂ hi ((hti ν₀).symm.trans (hm _))
  let u := IsBoxRuleLabelling.boxRetract h hν ⟨ρ, hρ, (hN ρ hρ).2 (.inr rfl)⟩
  have hu : u.i ≠ 0 := fun h0 => id_nonzero (X ρ) (by rw [← u.retract, h0, Limits.zero_comp])
  have hf : e.inv ≫ coevRight V (X oneBox) ≫ (t ν₀).r ▷ X oneBox ≠ 0 := fun h0 =>
    hr (eq_zero_of_coevRight_comp (by rw [← cancel_epi e.inv, h0, Limits.comp_zero]))
  have hback : m * m₁ = (γ * r⁻¹) ^ 2 := by
    have e1 := congrArg (e.inv ≫ ·) (monodromy_back hX (htr ν₀))
    simp only [Linear.comp_smul, hw] at e1
    rw [← Category.assoc e.inv, hm₁, smul_smul] at e1
    exact smul_left_injective ℂ hf e1
  obtain ⟨x, hx, e2⟩ := R.exists_mul_mul_eq_neg hν hl hρ hne hN hf (hm₁ _) hu (hm₂ _)
  refine R.triple.mul_sq_mul_ne hs hx (mul_left_cancel₀ hX.mu_ne_zero ?_)
  rw [hv hm hm₂] at e2
  linear_combination e2 - s ^ 2 * x * hback

/-- If `q ^ 2` has the order four, no label has exactly two neighbours. -/
theorem IsRegularLabelling.false_of_order_four (R : IsRegularLabelling S X 4 n q r γ)
    {ν κ ρ : YoungDiagram} (hν : ν ∈ S) (hκ : κ ∈ S) (hρ : ρ ∈ S) (hne : κ ≠ ρ)
    (hN : ∀ σ ∈ S, (Adjacent ν σ ↔ σ = κ ∨ σ = ρ)) : False := by
  have h := R.labelling
  obtain ⟨_, δ, hX⟩ := R.exists_crossingData
  obtain ⟨hq, hr, hγ⟩ := R.triple.ne_zero
  have key : ∀ {τ : YoungDiagram}, τ ∈ S → Adjacent ν τ → ∃ f : X τ ⟶ X ν ⊗ X oneBox, f ≠ 0 ∧
      ∃ j : ℤ, f ≫ monodromy (X ν) (X oneBox) = ((γ ^ 2) ^ ν.card * (q ^ 2) ^ j) • f :=
    fun {τ} hτ ha => by
    have := h.2.2.2.1 τ hτ
    let u := IsBoxRuleLabelling.boxRetract h hν ⟨τ, hτ, ha⟩
    have hu : u.i ≠ 0 := fun h0 => id_nonzero (X τ) (by rw [← u.retract, h0, Limits.zero_comp])
    obtain ⟨m, hm⟩ := exists_forall_comp_monodromy_eq (k := ℂ) h hν (Iso.refl _) hτ
    obtain ⟨j, rfl⟩ := exists_value_eq_zpow h R.lower hX (g := γ ^ 2) (pow_ne_zero 2 hq)
      (by rw [← R.triple.gamma_pow]; ring) (by field_simp) (by ring)
      ⟨-n, by rw [zpow_neg, zpow_natCast, ← R.triple.sq_eq]; field_simp⟩ _ hν rfl (Iso.refl _) hu
      (hm _)
    exact ⟨u.i, hu, j, hm _⟩
  obtain ⟨f, hf, i, hi⟩ := key hκ ((hN κ hκ).2 (.inl rfl))
  obtain ⟨g, hg, j, hj⟩ := key hρ ((hN ρ hρ).2 (.inr rfl))
  obtain ⟨x, hx, e⟩ := R.exists_mul_mul_eq_neg hν hκ hρ hne hN hf hi hg hj
  refine R.triple.zpow_mul_ne hx (i + j) ?_
  have hc : (γ ^ 2) ^ ν.card * (γ ^ 2) ^ ν.card = 1 := by
    rw [← mul_pow, ← pow_add, R.triple.gamma_pow, one_pow]
  rw [← e, zpow_add₀ (pow_ne_zero 2 hq)]
  linear_combination -((q ^ 2) ^ i * (q ^ 2) ^ j * x) * hc

/-- **Generators with isomorphic squares.** If two labellings have the same objects of two boxes,
the generator of the second is the product of that of the first with a labelled object. -/
theorem IsRegularLabelling.exists_tensor_iso (R : IsRegularLabelling S X l n q r γ)
    (R' : IsRegularLabelling S' Y l n' q' r' γ') (i : X twoRow ≅ Y twoRow)
    (j : X twoCol ≅ Y twoCol) : ∃ μ ∈ S, Nonempty (X μ ⊗ X oneBox ≅ Y oneBox) := by
  classical
  have h := R.labelling
  have h' := R'.labelling
  have hs := h.hasThreeSummandSquare ℂ (R.mem _ (by decide)) (R.mem _ (by decide))
  have hs' := h'.hasThreeSummandSquare ℂ (R'.mem _ (by decide)) (R'.mem _ (by decide))
  have hsq : (GrothendieckRing.mk (X oneBox ⊗ X oneBox) : GrothendieckRing C) =
      GrothendieckRing.mk (Y oneBox ⊗ Y oneBox) := by
    rw [hs.mk_sq, hs'.mk_sq, GrothendieckRing.mk_eq_of_iso i, GrothendieckRing.mk_eq_of_iso j]
  have lab : ∀ {σ : YoungDiagram}, σ.card ≤ 3 → ∃ κ ∈ S, Nonempty (Y σ ≅ X κ) := fun {σ} hσ => by
    obtain ⟨κ, hκ, -⟩ := h.2.2.2.2.1 (Y σ) (h'.2.2.2.1 σ (R'.mem σ hσ))
    exact ⟨κ, hκ⟩
  obtain ⟨lam, hl, ⟨e⟩⟩ := lab (σ := oneBox) (by decide)
  obtain ⟨ρ₃, h₃, ⟨e₃⟩⟩ := lab (σ := threeRow) (by decide)
  obtain ⟨ρ₂₁, h₂₁, ⟨e₂₁⟩⟩ := lab (σ := hookThree) (by decide)
  obtain ⟨ρ₁₁₁, h₁₁₁, ⟨e₁₁₁⟩⟩ := lab (σ := threeCol) (by decide)
  have lne : ∀ {σ τ κ ρ : YoungDiagram}, σ.card ≤ 3 → τ.card ≤ 3 → (Y σ ≅ X κ) → (Y τ ≅ X ρ) →
      σ.cells ≠ τ.cells → κ ≠ ρ := by
    rintro σ τ κ _ hσ hτ f g hne rfl
    exact hne (congrArg _ (h'.label_eq (R'.mem σ hσ) (R'.mem τ hτ) ⟨f ≪≫ g.symm⟩))
  -- the labels between that of the generator and the others
  let F : YoungDiagram → Set YoungDiagram := fun κ => {ν | (ν ∈ S ∧ Adjacent lam ν) ∧ Adjacent ν κ}
  have fin : ∀ κ, (F κ).Finite := fun κ =>
    (YoungDiagram.finite_setOf_oneBox lam).subset fun ν hν => hν.1.2
  have cnt : ∀ {κ σ : YoungDiagram}, κ ∈ S → σ ∈ S' → (Y σ ≅ X κ) → (F κ).ncard =
      {τ | (τ ∈ S' ∧ Adjacent oneBox τ) ∧ Adjacent τ σ}.ncard :=
    fun hκ hσ f => ncard_between_eq ℂ h h' hsq hl e hκ hσ f
  obtain ⟨c₃, c₁₁₁, c₂₁, c₁⟩ := ncard_between_oneBox h'.1 (R'.mem twoRow (by decide))
    (R'.mem twoCol (by decide))
  rw [← cnt h₃ (R'.mem _ (by decide)) e₃] at c₃
  rw [← cnt h₁₁₁ (R'.mem _ (by decide)) e₁₁₁] at c₁₁₁
  rw [← cnt h₂₁ (R'.mem _ (by decide)) e₂₁] at c₂₁
  rw [← cnt hl h'.2.1 e] at c₁
  have nbr : ∀ {ν κ : YoungDiagram}, ν ∈ S → Adjacent lam ν → κ ∈ S → Adjacent ν κ →
      κ = lam ∨ κ = ρ₃ ∨ κ = ρ₂₁ ∨ κ = ρ₁₁₁ := fun {ν κ} hν h1 hκ h2 => by
    obtain ⟨σ, ⟨hσ, ⟨f⟩⟩, -⟩ := h'.2.2.2.2.1 (X κ) (h.2.2.2.1 κ hκ)
    have h0 : (F κ).ncard ≠ 0 := ((Set.ncard_pos (fin κ)).2 ⟨ν, ⟨hν, h1⟩, h2⟩).ne'
    rw [cnt hκ hσ f.symm] at h0
    obtain ⟨τ, ⟨-, hτ⟩, hτ'⟩ := Set.nonempty_of_ncard_ne_zero h0
    have key : ∀ {ρ δ : YoungDiagram}, ρ ∈ S → (Y δ ≅ X ρ) → σ = δ → κ = ρ := by
      rintro ρ _ hρ g rfl
      exact h.label_eq hκ hρ ⟨f ≪≫ g⟩
    rcases (between_oneBox_iff τ σ).1 ⟨hτ, hτ'⟩ with
      ⟨-, hσ⟩ | ⟨-, hσ | hσ | hσ⟩ | ⟨-, hσ | hσ | hσ⟩
    exacts [.inl (key hl e hσ), .inr (.inl (key h₃ e₃ hσ)), .inr (.inr (.inl (key h₂₁ e₂₁ hσ))),
      .inl (key hl e hσ), .inr (.inr (.inr (key h₁₁₁ e₁₁₁ hσ))),
      .inr (.inr (.inl (key h₂₁ e₂₁ hσ))), .inl (key hl e hσ)]
  obtain ⟨ν, hν, h1, hν'⟩ : ∃ ν ∈ S, Adjacent lam ν ∧ ¬Adjacent ν ρ₂₁ := by
    by_contra! hc
    have := Set.ncard_le_ncard (s := F lam) (t := F ρ₂₁)
      (fun ν hν => ⟨hν.1, hc ν hν.1.1 hν.1.2⟩) (fin _)
    omega
  -- the double braidings along the steps to the two other neighbours
  obtain ⟨hq, -, hγ⟩ := R.triple.ne_zero
  obtain ⟨hq', -, hγ'⟩ := R'.triple.ne_zero
  have cne : ∀ {μ κ : YoungDiagram}, μ.cells ≠ κ.cells → μ ≠ κ := fun hne e => hne (congrArg _ e)
  have row : Adjacent ν ρ₃ → ∀ {m z : ℂ},
      (∀ f : X ν ⟶ Y oneBox ⊗ X oneBox, f ≫ monodromy (Y oneBox) (X oneBox) = m • f) →
      (∀ f : X ρ₃ ⟶ X ν ⊗ X oneBox, f ≫ monodromy (X ν) (X oneBox) = z • f) →
      z = (γ * q) ^ 2 * m ∧ m ^ 2 = (γ' * q') ^ 4 := fun h2 {m z} hm hz =>
    eq_of_two_steps h h' (R'.mem _ (by decide)) (R'.mem _ (by decide)) (R'.mem _ (by decide))
      (by rw [adjacent_twoCol_iff]; rintro (e | e | e) <;> exact cne (by decide) e)
      (cne (by decide)) hs' R'.eigenvalues i j hs R.eigenvalues (mul_ne_zero hγ hq) hl hν h₃ e e₃
      h1 h2 hm hz
  have col : Adjacent ν ρ₁₁₁ → ∀ {m z : ℂ},
      (∀ f : X ν ⟶ Y oneBox ⊗ X oneBox, f ≫ monodromy (Y oneBox) (X oneBox) = m • f) →
      (∀ f : X ρ₁₁₁ ⟶ X ν ⊗ X oneBox, f ≫ monodromy (X ν) (X oneBox) = z • f) →
      z = (-γ * q⁻¹) ^ 2 * m ∧ m ^ 2 = (-γ' * q'⁻¹) ^ 4 := fun h2 {m z} hm hz =>
    eq_of_two_steps h h' (R'.mem _ (by decide)) (R'.mem _ (by decide)) (R'.mem _ (by decide))
      (fun h3 => by
        rcases (YoungDiagram.oneBox_row_two_iff _).1 h3 with e | e | e <;> exact cne (by decide) e)
      (cne (by decide)) hs'.swap ⟨R'.eigenvalues.2.1, R'.eigenvalues.1, R'.eigenvalues.2.2⟩ j i
      hs.swap ⟨R.eigenvalues.2.1, R.eigenvalues.1, R.eigenvalues.2.2⟩
      (mul_ne_zero (neg_ne_zero.2 hγ) (inv_ne_zero hq)) hl hν h₁₁₁ e e₁₁₁ h1 h2 hm hz
  have one : ∀ {μ : YoungDiagram}, μ ∈ S → Adjacent lam μ → (∀ κ ∈ S, Adjacent μ κ → κ = lam) →
      ∃ μ ∈ S, Nonempty (X μ ⊗ X oneBox ≅ Y oneBox) := fun {μ} hμ h3 hN =>
    ⟨μ, hμ, (h.nonempty_iso_of_forall_eq hμ hl h3.symm hN).map (· ≪≫ e.symm)⟩
  by_cases a₃ : Adjacent ν ρ₃ <;> by_cases a₁₁₁ : Adjacent ν ρ₁₁₁
  · obtain ⟨m, hm⟩ := exists_forall_comp_monodromy_eq (k := ℂ) h hl e hν
    obtain ⟨z, hz⟩ := exists_forall_comp_monodromy_eq (k := ℂ) h hν (Iso.refl _) h₃
    obtain ⟨z', hz'⟩ := exists_forall_comp_monodromy_eq (k := ℂ) h hν (Iso.refl _) h₁₁₁
    obtain rfl : l = 4 := by
      have h2 := R'.triple.two_le
      have h3 := R'.triple.add_two_le
      have e1 := (row a₃ hm hz).2.symm.trans (col a₁₁₁ hm hz').2
      have := Nat.le_of_dvd (by norm_num) (R'.triple.isPrimitiveRoot.dvd_of_pow_eq_one 4 (by
        field_simp at e1
        linear_combination e1))
      omega
    obtain ⟨μ, ⟨⟨hμ, h2⟩, h3⟩, hne⟩ := Set.exists_ne_of_one_lt_ncard (s := F lam) (by omega) ν
    have n₃ : ¬Adjacent μ ρ₃ := fun h4 =>
      hne ((Set.ncard_le_one (fin _)).1 c₃ μ ⟨⟨hμ, h2⟩, h4⟩ ν ⟨⟨hν, h1⟩, a₃⟩)
    have n₁₁₁ : ¬Adjacent μ ρ₁₁₁ := fun h4 =>
      hne ((Set.ncard_le_one (fin _)).1 c₁₁₁ μ ⟨⟨hμ, h2⟩, h4⟩ ν ⟨⟨hν, h1⟩, a₁₁₁⟩)
    by_cases a₂₁ : Adjacent μ ρ₂₁
    · refine (R.false_of_order_four hμ hl h₂₁ (lne (by decide) (by decide) e e₂₁ (by decide))
        fun κ hκ => ⟨fun h4 => ?_, ?_⟩).elim
      · rcases nbr hμ h2 hκ h4 with e | rfl | e | rfl
        exacts [.inl e, (n₃ h4).elim, .inr e, (n₁₁₁ h4).elim]
      · rintro (rfl | rfl)
        exacts [h3, a₂₁]
    · refine one hμ h2 fun κ hκ h4 => ?_
      rcases nbr hμ h2 hκ h4 with e | rfl | rfl | rfl
      exacts [e, (n₃ h4).elim, (a₂₁ h4).elim, (n₁₁₁ h4).elim]
  · refine (R.false_of_two_neighbours hl hν h₃ e (lne (by decide) (by decide) e e₃ (by decide))
      (fun κ hκ => ⟨fun h2 => ?_, ?_⟩) (.inl rfl) fun hm hz => (row a₃ hm hz).1).elim
    · rcases nbr hν h1 hκ h2 with e | e | rfl | rfl
      exacts [.inl e, .inr e, (hν' h2).elim, (a₁₁₁ h2).elim]
    · rintro (rfl | rfl)
      exacts [h1.symm, a₃]
  · refine (R.false_of_two_neighbours hl hν h₁₁₁ e
      (lne (by decide) (by decide) e e₁₁₁ (by decide)) (fun κ hκ => ⟨fun h2 => ?_, ?_⟩) (.inr rfl)
      fun hm hz => (col a₁₁₁ hm hz).1).elim
    · rcases nbr hν h1 hκ h2 with e | rfl | rfl | e
      exacts [.inl e, (a₃ h2).elim, (hν' h2).elim, .inr e]
    · rintro (rfl | rfl)
      exacts [h1.symm, a₁₁₁]
  · refine one hν h1 fun κ hκ h2 => ?_
    rcases nbr hν h1 hκ h2 with e | rfl | rfl | rfl
    exacts [e, (a₃ h2).elim, (hν' h2).elim, (a₁₁₁ h2).elim]

end TubaWenzl
