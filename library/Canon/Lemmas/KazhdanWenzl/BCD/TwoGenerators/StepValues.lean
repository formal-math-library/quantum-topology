/-
The double braidings of the labelled objects with the object of one box.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Labelled
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.TwoStep
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.TwoSummands

/-!
# The double braidings along the steps of the one-box rule

Let the simple objects of a semisimple braided tensor category be labelled under the one-box rule.

* `TubaWenzl.exists_stepValues`: the double braiding with the object of one box is diagonal.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory TensorCat KazhdanWenzl KazhdanWenzl.SelfDual

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsTensor k C] {S : Set YoungDiagram}
  {X : YoungDiagram → C}

/-- The product of an object with that of one box, split into the objects of the diagrams one box
away, on which the double braiding acts by scalars. -/
theorem exists_stepValues (h : IsBoxRuleLabelling S X) {lam : YoungDiagram} (hl : lam ∈ S) {V : C}
    (e : V ≅ X lam) :
    ∃ (s : ∀ ν : BoxNbr S lam, Retract (X ν.1) (V ⊗ X oneBox)) (m : BoxNbr S lam → k),
      ∑ ν, (s ν).r ≫ (s ν).i = 𝟙 (V ⊗ X oneBox) ∧
      (∀ ν, (s ν).i ≫ monodromy V (X oneBox) = m ν • (s ν).i) ∧
      ∀ ν, monodromy V (X oneBox) ≫ (s ν).r = m ν • (s ν).r := by
  classical
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨t, ht⟩ := IsBoxRuleLabelling.exists_boxRetracts h hl
  let s : ∀ ν : BoxNbr S lam, Retract (X ν.1) (V ⊗ X oneBox) := fun ν =>
    (t ν).trans (Retract.ofIso (whiskerRightIso e.symm (X oneBox)))
  have hs : ∑ ν, (s ν).r ≫ (s ν).i = 𝟙 (V ⊗ X oneBox) := by
    calc ∑ ν, (s ν).r ≫ (s ν).i
        = e.hom ▷ X oneBox ≫ (∑ ν, (t ν).r ≫ (t ν).i) ≫ e.inv ▷ X oneBox := by
          simp [s, Retract.ofIso, Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 _ := by rw [ht, Category.id_comp, ← comp_whiskerRight, e.hom_inv_id, id_whiskerRight]
  have hm : ∀ ν : BoxNbr S lam, ∃ c : k,
      (s ν).i ≫ monodromy V (X oneBox) ≫ (s ν).r = c • 𝟙 (X ν.1) := fun ν => by
    have := h.2.2.2.1 ν.1 ν.2.1
    exact FSymbol.exists_eq_smul_id_of_simple (k := k) _ _
  choose m hm using hm
  refine ⟨s, m, hs, fun ν => ?_, fun ν => ?_⟩
  · rw [← Category.comp_id ((s ν).i ≫ _), ← hs, Preadditive.comp_sum, Finset.sum_eq_single ν]
    · rw [Category.assoc, ← Category.assoc _ (s ν).r, ← Category.assoc, hm, Linear.smul_comp,
        Category.id_comp]
    · intro ρ _ hρ
      rw [← Category.assoc, IsBoxRuleLabelling.hom_eq_zero k h ν.2.1 ρ.2.1
        (fun he => hρ (Subtype.ext he.symm)) (((s ν).i ≫ _) ≫ (s ρ).r), Limits.zero_comp]
    · exact fun hν => (hν (Finset.mem_univ ν)).elim
  · rw [← Category.id_comp (_ ≫ (s ν).r), ← hs, Preadditive.sum_comp, Finset.sum_eq_single ν]
    · rw [Category.assoc, hm, Linear.comp_smul, Category.comp_id]
    · intro ρ _ hρ
      rw [Category.assoc, IsBoxRuleLabelling.hom_eq_zero k h ρ.2.1 ν.2.1
        (fun he => hρ (Subtype.ext he)) ((s ρ).i ≫ _), Limits.comp_zero]
    · exact fun hν => (hν (Finset.mem_univ ν)).elim

omit [IsAlgClosed k] [MonoidalCategory C] [BraidedCategory C] [IsTensor k C] in
/-- An eigenvalue of an endomorphism is its value on a summand. -/
theorem exists_comp_ne_zero_and_eq {ι : Type*} [Fintype ι] {Z U : C} {W : ι → C}
    {M : Z ⟶ Z} {r : ∀ i, Z ⟶ W i} {s : ∀ i, W i ⟶ Z} {m : ι → k} (hs : ∑ i, r i ≫ s i = 𝟙 Z)
    (hm : ∀ i, M ≫ r i = m i • r i) {f : U ⟶ Z} (hf : f ≠ 0) {z : k} (hz : f ≫ M = z • f) :
    ∃ i, f ≫ r i ≠ 0 ∧ z = m i := by
  obtain ⟨i, hi⟩ : ∃ i, f ≫ r i ≠ 0 := by
    by_contra! h0
    refine hf ?_
    rw [← Category.comp_id f, ← hs, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, h0, Limits.zero_comp]
  refine ⟨i, hi, smul_left_injective k hi ?_⟩
  change z • (f ≫ r i) = m i • (f ≫ r i)
  rw [← Linear.smul_comp, ← hz, Category.assoc, hm, Linear.comp_smul]

/-- The double braiding of a labelled object and that of one box is a scalar on each label. -/
theorem exists_forall_comp_monodromy_eq (h : IsBoxRuleLabelling S X) {lam : YoungDiagram}
    (hl : lam ∈ S) {V : C} (e : V ≅ X lam) {ν : YoungDiagram} (hν : ν ∈ S) :
    ∃ m : k, ∀ f : X ν ⟶ V ⊗ X oneBox, f ≫ monodromy V (X oneBox) = m • f := by
  classical
  obtain ⟨s, m, hs, hm, -⟩ := exists_stepValues (k := k) h hl e
  have key : ∀ (f : X ν ⟶ V ⊗ X oneBox) (ρ : BoxNbr S lam), ρ.1 ≠ ν → f ≫ (s ρ).r = 0 :=
    fun f ρ hρ => IsBoxRuleLabelling.hom_eq_zero k h hν ρ.2.1 (Ne.symm hρ) _
  have sum : ∀ f : X ν ⟶ V ⊗ X oneBox, f = ∑ ρ, (f ≫ (s ρ).r) ≫ (s ρ).i := fun f => by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, hs, Category.comp_id]
  by_cases hadj : Adjacent lam ν
  · refine ⟨m ⟨ν, hν, hadj⟩, fun f => ?_⟩
    have e1 : f = (f ≫ (s ⟨ν, hν, hadj⟩).r) ≫ (s ⟨ν, hν, hadj⟩).i := by
      rw [← Finset.sum_eq_single_of_mem (f := fun ρ => (f ≫ (s ρ).r) ≫ (s ρ).i) _
        (Finset.mem_univ _) fun ρ _ hρ => by
          rw [key f ρ fun e => hρ (Subtype.ext e), Limits.zero_comp]]
      exact sum f
    rw [e1, Category.assoc, hm, Linear.comp_smul]
  · refine ⟨0, fun f => ?_⟩
    have e1 : f = 0 := (sum f).trans (Finset.sum_eq_zero fun ρ _ => by
      rw [key f ρ fun e => hadj (e ▸ ρ.2.2), Limits.zero_comp])
    rw [e1, Limits.zero_comp, smul_zero]

/-- If a label has two neighbours, its double braiding with the object of one box has two
summands. -/
theorem exists_idempotent_of_card_eq_two (h : IsBoxRuleLabelling S X) {lam : YoungDiagram}
    (hl : lam ∈ S) (h2 : Fintype.card (BoxNbr S lam) = 2) {V : C} (e : V ≅ X lam) :
    ∃ (p : V ⊗ X oneBox ⟶ V ⊗ X oneBox) (P Q : k), p ≫ p = p ∧ p ≠ 0 ∧ p ≠ 𝟙 _ ∧
      monodromy V (X oneBox) = P • p + Q • (𝟙 _ - p) := by
  classical
  obtain ⟨s, m, hs, hsi, -⟩ := exists_stepValues (k := k) h hl e
  obtain ⟨κ, ρ, hne, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans h2)
  rw [huniv, Finset.sum_pair hne] at hs
  have hs0 : ∀ ν, (s ν).i ≠ 0 := fun ν h0 => by
    have := h.2.2.2.1 ν.1 ν.2.1
    exact id_nonzero (X ν.1) (by rw [← (s ν).retract, h0, Limits.zero_comp])
  have hρ : 𝟙 _ - (s κ).r ≫ (s κ).i = (s ρ).r ≫ (s ρ).i := by rw [← hs, add_sub_cancel_left]
  have h0 : ∀ ν, (s ν).r ≫ (s ν).i ≠ 0 := fun ν h0 => hs0 ν (by
    rw [← Category.id_comp (s ν).i, ← (s ν).retract, Category.assoc, h0, Limits.comp_zero])
  refine ⟨(s κ).r ≫ (s κ).i, m κ, m ρ, by simp, h0 κ, fun h1 => h0 ρ ?_, ?_⟩
  · rw [← hρ, h1, sub_self]
  · rw [hρ, ← Category.id_comp (monodromy _ _), ← hs, Preadditive.add_comp, Category.assoc,
      Category.assoc, hsi, hsi, Linear.comp_smul, Linear.comp_smul]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The values of the double braiding with one box.** On the object of a diagram with `n` boxes
they are `g ^ n` times a power of `u`, if the braiding has the eigenvalues `a`, `b` and `c` on the
unit object with `a * b = -g`, `g ^ 2 = 1`, `a ^ 2 = g * u` and `c ^ 2` is `g` times a power of
`u`. -/
theorem exists_value_eq_zpow (h : IsBoxRuleLabelling S X) (hS : IsConnectedBelow S)
    [ExactPairing (X oneBox) (X oneBox)] {a b c δ g u : k} (hX : CrossingData (X oneBox) a b c δ)
    (hu : u ≠ 0) (hg : g ^ 2 = 1) (hab : a * b = -g) (ha : a ^ 2 = g * u)
    (hc : ∃ j : ℤ, c ^ 2 = g * u ^ j) (n : ℕ) :
    ∀ {lam : YoungDiagram}, lam ∈ S → lam.card = n → ∀ {V U : C}, (V ≅ X lam) →
      ∀ {f : U ⟶ V ⊗ X oneBox}, f ≠ 0 → ∀ {m : k}, f ≫ monodromy V (X oneBox) = m • f →
        ∃ j : ℤ, m = g ^ n * u ^ j := by
  induction n with
  | zero =>
    intro lam hl hn V U e f hf m hm
    obtain rfl := YoungDiagram.eq_bot_of_card_eq_zero hn
    obtain ⟨i⟩ := h.2.2.1
    refine ⟨0, smul_left_injective k hf ?_⟩
    change m • f = _ • f
    rw [← hm, monodromy_eq_id_of_iso (e ≪≫ i.symm)]
    simp
  | succ n ih =>
    intro lam hl hn V U e f hf m hm
    obtain ⟨κ, hκ, hle, hcard⟩ := hS lam hl (by omega)
    have hg0 : g ≠ 0 := fun h0 => by simp [h0] at hg
    have hb : b ^ 2 = g * u⁻¹ := by
      refine mul_left_cancel₀ (mul_ne_zero hg0 hu) ?_
      rw [← ha, ← mul_pow, hab, neg_sq, hg, ha]
      field_simp
      rw [hg]
    have hne : ∀ {μ : YoungDiagram} {Z : C} (_ : μ ∈ S) (t : Retract (X μ) Z), t.i ≠ 0 :=
      fun {μ Z} hμ t h0 => by
        have := h.2.2.2.1 μ hμ
        exact id_nonzero (X μ) (by rw [← t.retract, h0, Limits.zero_comp])
    -- the summands of the products with one box below and at the diagram
    obtain ⟨s, z, hs, hsi, hsr⟩ := exists_stepValues (k := k) h hκ (Iso.refl (X κ))
    obtain ⟨t, w, ht, hti, htr⟩ := exists_stepValues (k := k) h hl (Iso.refl (X lam))
    let ν₀ : BoxNbr S κ := ⟨lam, hl, Or.inl ⟨hle, hcard⟩⟩
    have hz : ∀ ν, ∃ j : ℤ, z ν = g ^ n * u ^ j := fun ν =>
      ih hκ (by omega) (Iso.refl _) (hne ν.2.1 (s ν)) (hsi ν)
    have hf' : f ≫ e.hom ▷ X oneBox ≠ 0 := fun h0 => hf (by
      rw [← cancel_mono (e.hom ▷ X oneBox), h0, Limits.zero_comp])
    obtain ⟨ρ, -, rfl⟩ := exists_comp_ne_zero_and_eq ht htr hf' (z := m) (by
      rw [Category.assoc, monodromy_naturality_left, ← Category.assoc, hm, Linear.smul_comp])
    by_cases hρ : ρ.1 = κ
    · -- the step back
      have hp : (s ν₀).r ≠ 0 := fun h0 => by
        have := h.2.2.2.1 lam hl
        exact id_nonzero (X lam) (by rw [← (s ν₀).retract, h0, Limits.comp_zero])
      obtain ⟨j, hj⟩ := hz ν₀
      have hz0 : z ν₀ ≠ 0 := by rw [hj]; exact mul_ne_zero (pow_ne_zero n hg0) (zpow_ne_zero j hu)
      obtain ⟨σ, hσ, e1⟩ := exists_comp_ne_zero_and_eq ht htr (mt eq_zero_of_coevRight_comp hp)
        (z := (z ν₀)⁻¹ * c ^ 2) (by
          rw [mul_smul, ← monodromy_back hX (hsr ν₀), inv_smul_smul₀ hz0])
      obtain rfl : σ = ρ := Subtype.ext (by
        by_contra hne'
        exact hσ (IsBoxRuleLabelling.hom_eq_zero k h hκ σ.2.1 (fun e => hne' (e ▸ hρ.symm)) _))
      obtain ⟨i, hi⟩ := hc
      have hgn : (g ^ n)⁻¹ = g ^ n := inv_eq_of_mul_eq_one_right (by
        rw [← mul_pow, ← sq, hg, one_pow])
      exact ⟨i - j, by rw [← e1, hi, hj, mul_inv, hgn, zpow_sub₀ hu]; ring⟩
    · have hj : (t ρ).i ≫ (s ν₀).i ▷ X oneBox ≠ 0 := fun h0 => hne ρ.2.1 (t ρ) (by
        rw [← Category.comp_id (t ρ).i, ← id_whiskerRight, ← (s ν₀).retract, comp_whiskerRight,
          reassoc_of% h0, Limits.zero_comp])
      obtain ⟨j, hj'⟩ := hz ν₀
      rcases monodromy_step hX (hsi ν₀) (hti ρ) hj
        (IsBoxRuleLabelling.hom_eq_zero k h ρ.2.1 hκ hρ) with e1 | e1 | ⟨f', hf0, hf1⟩
      · exact ⟨j + 1, by rw [e1, hj', ha, zpow_add₀ hu, zpow_one]; ring⟩
      · exact ⟨j - 1, by rw [e1, hj', hb, zpow_sub₀ hu, zpow_one]; ring⟩
      · have hs' : ∑ ν, (s ν).r ▷ X oneBox ≫ (s ν).i ▷ X oneBox =
            𝟙 ((X κ ⊗ X oneBox) ⊗ X oneBox) := by
          simp only [← comp_whiskerRight]
          rw [← sum_whiskerRight, hs, id_whiskerRight]
        obtain ⟨ν, -, e1⟩ := exists_comp_ne_zero_and_eq hs' (m := z) (fun ν => by
          rw [← comp_whiskerRight, hsr, MonoidalLinear.smul_whiskerRight]) hf0 hf1
        obtain ⟨i, hi⟩ := hz ν
        exact ⟨i, by
          rw [hab, hi, neg_mul, neg_neg] at e1
          rw [pow_succ', mul_assoc, ← e1, ← mul_assoc, ← sq, hg, one_mul]⟩

end TubaWenzl
