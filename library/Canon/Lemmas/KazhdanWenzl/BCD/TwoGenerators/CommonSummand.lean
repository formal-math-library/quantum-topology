/-
Two one-box labellings of one braided category: squares of the generators with a common summand.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.Neighbours
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.Parity
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.RegularLabelling
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.ScalarRelations
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.ThreeBoxes

/-!
# Generators with one common summand of two boxes

Let the simple objects of a semisimple braided tensor category be labelled under the one-box rule in
two ways, each with the eigenvalues of a regular triple for the braiding of the object of one box.

* `TubaWenzl.IsRegularLabelling.values_of_common_row`: the two values of the double braiding of the
  objects of one box, if their squares have only the object of `[2]` and the unit in common.
* `TubaWenzl.IsRegularLabelling.exists_eq_zpow`: these values are powers of `q ^ 2` up to sign.
* `TubaWenzl.exists_sign_of_common_row`: the eigenvalues of the two braidings agree up to a common
  sign.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory TensorCat KazhdanWenzl KazhdanWenzl.SelfDual
  Module

universe w v u

section

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C]

include k in
/-- An object that does not occur in the square of the self-dual object `y` gives a product without
`y`. -/
theorem HasThreeSummandSquare.hom_tensor_eq_zero {y A B Z : C} (h : HasThreeSummandSquare y A B)
    [Simple Z] (h0 : IsEmpty (Z ≅ 𝟙_ C)) (hA : IsEmpty (Z ≅ A)) (hB : IsEmpty (Z ≅ B))
    (f : y ⟶ y ⊗ Z) : f = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := h.simple_left
  have := h.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have := IsLocallyFinite.finite_hom (k := k) y (y ⊗ Z)
  obtain ⟨p⟩ := h.nonempty_exactPairing k
  have e : finrank k (y ⟶ y ⊗ Z) = 0 := by
    rw [← (Semisimple.tensorLeftHomLinearEquiv (k := k) y y y Z).finrank_eq, finrank_hom_symm,
      h.finrank_hom k, finrank_hom_simple_eq_zero k h0, finrank_hom_simple_eq_zero k hA,
      finrank_hom_simple_eq_zero k hB]
  exact (finrank_zero_iff.1 e).elim f 0

end

/-- Two powers in a regular triple that are not `1`. -/
theorem IsRegularTriple.pow_ne_one {l n : ℕ} {q r γ : ℂ} (h : IsRegularTriple l n q r γ) :
    (q ^ 2) ^ 2 ≠ 1 ∧ (q ^ 2) ^ 3 ≠ 1 := by
  have h2 := h.two_le
  have h2' := h.add_two_le
  exact ⟨h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt two_ne_zero (by omega),
    h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt three_ne_zero (by omega)⟩

/-- The number `-(q * r)⁻¹` of a regular triple satisfies neither of these relations. -/
theorem IsRegularTriple.sq_ne_one_of_mul_eq {l n : ℕ} {q r γ : ℂ} (h : IsRegularTriple l n q r γ)
    {K : ℂ} (hK : K * q = -r⁻¹) : K ^ 2 ≠ 1 ∧ K * (q ^ 2) ^ 3 ≠ 1 := by
  have h2 := h.two_le
  have h2' := h.add_two_le
  obtain ⟨hq, hr, -⟩ := h.ne_zero
  have hK' : K * (q * r) = -1 := by
    rw [← mul_assoc, hK, neg_mul, inv_mul_cancel₀ hr]
  refine ⟨fun e => h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt n.succ_ne_zero (by omega) ?_,
    fun e => h.ne_neg_pow_five ?_⟩
  · rw [pow_succ, ← h.sq_eq]
    linear_combination (K * (q * r) - 1) * hK' - (q * r) ^ 2 * e
  · linear_combination q ^ 5 * hK' - r * e

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsTensor ℂ C] [IsSemisimple C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {S S' : Set YoungDiagram} {X Y : YoungDiagram → C} {l n n' : ℕ} {q r γ q' r' γ' : ℂ}

/-- **The values of the double braiding of two generators.** If the squares of the objects of one
box of two labellings have, besides the unit object, only the object of `[2]` in common, and their
product has two summands, the two values of their double braiding satisfy these equations. -/
theorem IsRegularLabelling.values_of_common_row (R : IsRegularLabelling S X l n q r γ)
    (R' : IsRegularLabelling S' Y l n' q' r' γ') (i : X twoRow ≅ Y twoRow)
    (hne : IsEmpty (X twoCol ≅ Y twoCol)) {e : Y oneBox ⊗ X oneBox ⟶ Y oneBox ⊗ X oneBox}
    (he : e ≫ e = e) (h0 : e ≠ 0) (h1 : e ≠ 𝟙 _) {P Q : ℂ}
    (hM : monodromy (Y oneBox) (X oneBox) = P • e + Q • (𝟙 _ - e)) :
    P * Q * q = -r⁻¹ ∧
      ((q' ^ 2) ^ 2 = P ^ 2 ∨ (q' ^ 2) ^ 2 = Q ^ 2 ∨ (q' ^ 2) ^ 2 * q ^ 2 = P * Q) ∧
      (q' ^ 2 * P ^ 2 = 1 ∨ q' ^ 2 * Q ^ 2 = 1 ∨ q ^ 2 = P * Q * q' ^ 2) := by
  have hS := R.labelling
  have hS' := R'.labelling
  have h₂ := R.mem twoRow (by decide)
  have h₁₁ := R.mem twoCol (by decide)
  have h₂' := R'.mem twoRow (by decide)
  have h₁₁' := R'.mem twoCol (by decide)
  have h₃' := R'.mem threeRow (by decide)
  have h₂₁' := R'.mem hookThree (by decide)
  have hsq := IsBoxRuleLabelling.hasThreeSummandSquare ℂ hS h₂ h₁₁
  have hsq' := IsBoxRuleLabelling.hasThreeSummandSquare ℂ hS' h₂' h₁₁'
  obtain ⟨_, δ, cX⟩ := R.exists_crossingData
  obtain ⟨_, δ', cY⟩ := R'.exists_crossingData
  obtain ⟨hab, hac, hbc, hcab⟩ := R.triple.sq_ne
  obtain ⟨hab', hac', hbc', hcab'⟩ := R'.triple.sq_ne
  obtain ⟨hq, hr, hγ⟩ := R.triple.ne_zero
  obtain ⟨hq', hr', hγ'⟩ := R'.triple.ne_zero
  have := hsq'.simple
  have := hsq.simple_right
  have := IsLocallyFinite.hasKernels ℂ C
  have hB := hsq'.hom_tensor_eq_zero ℂ (Z := X twoCol) ⟨fun f => hsq.unit_right.false f.symm⟩
    ⟨fun f => hsq.left_right.false (i ≪≫ f.symm)⟩ hne
  have e1 := mul_mul_eq_neg_of_idempotent cX (mt (congrArg (· ^ 2)) hac) (mt (congrArg (· ^ 2)) hbc)
    (fun f => FSymbol.exists_eq_smul_id_of_simple (k := ℂ) _ f)
    (fun f hf => hsq.eq_zero_of_comp_lastTwo_eq R.eigenvalues (mt (congrArg (· ^ 2)) hab)
      (mt (congrArg (· ^ 2)) hbc.symm) hB hf) he h0 h1 hM
  have hPQ : P * Q ≠ 0 := fun h => by
    rw [h, zero_mul, eq_comm, neg_eq_zero] at e1
    exact cX.mu_ne_zero e1
  have hquad : monodromy (Y oneBox) (X oneBox) ≫ monodromy (Y oneBox) (X oneBox) + (P * Q) • 𝟙 _ =
      (P + Q) • monodromy (Y oneBox) (X oneBox) := by
    rw [hM]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
      Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp,
      he]
    module
  obtain ⟨p, -, -, -, hp, -⟩ := hsq.exists_eigenRetracts R.eigenvalues
  have hrow := YoungDiagram.oneBox_row_two_iff
  have key : ∀ {ν : YoungDiagram}, ν ∈ S' → ν ≠ oneBox → Adjacent twoRow ν → ∀ {m : ℂ},
      (∀ f : Y ν ⟶ Y twoRow ⊗ Y oneBox, f ≫ monodromy (Y twoRow) (Y oneBox) = m • f) →
      m = P ^ 2 ∨ m = Q ^ 2 ∨ m * (γ * q) = -(P * Q * (-γ * q⁻¹)) := by
    intro ν hν hν1 hadj m hm
    let s := IsBoxRuleLabelling.boxRetract hS' h₂' ⟨ν, hν, hadj⟩
    have hs : s.i ≫ (β_ (Y twoRow) (Y oneBox)).hom ≠ 0 := fun h => by
      have := hS'.2.2.2.1 ν hν
      refine id_nonzero (Y ν) ?_
      rw [← s.retract, ← Category.comp_id s.i, ← (β_ (Y twoRow) (Y oneBox)).hom_inv_id,
        reassoc_of% h, Limits.zero_comp, Limits.zero_comp]
    refine monodromy_summand cX (ι := i.inv ≫ p.i) (V := Y oneBox)
      (f := s.i ≫ (β_ (Y twoRow) (Y oneBox)).hom) (by
        rw [Category.assoc, hp, Linear.comp_smul]) ?_ (fun h => hs ?_)
      (IsBoxRuleLabelling.hom_eq_zero ℂ hS' hν hS'.2.1 hν1) hPQ hquad
    · have e := hm s.i
      rw [monodromy, ← Category.assoc] at e
      rw [monodromy, ← Category.assoc, e, Linear.smul_comp]
    · have e := congrArg (· ≫ Y oneBox ◁ (p.r ≫ i.hom)) h
      simpa [← whiskerLeft_comp] using e
  refine ⟨?_, ?_, ?_⟩
  · refine mul_left_cancel₀ hγ ?_
    linear_combination e1
  · have h0 : ¬Adjacent twoCol threeRow := fun h => by
      rcases (adjacent_twoCol_iff _).1 h with e | e | e <;>
        exact YoungDiagram.ne_of_cells_ne (by decide) e
    have e2 := key h₃' (YoungDiagram.ne_of_cells_ne (by decide)) ((hrow _).2 (Or.inl rfl))
      (comp_monodromy_eq_of_not_adjacent hS' h₂' h₁₁' h₃' hsq' R'.eigenvalues h0
        (YoungDiagram.ne_of_cells_ne (by decide)))
    have e3 : (γ' * q') ^ 4 = (q' ^ 2) ^ 2 := by linear_combination q' ^ 4 * R'.triple.gamma_pow
    rw [e3] at e2
    refine e2.imp_right (.imp_right fun e => mul_left_cancel₀ hγ ?_)
    field_simp at e
    linear_combination γ * e
  · have e2 := key h₂₁' (YoungDiagram.ne_of_cells_ne (by decide)) ((hrow _).2 (Or.inr (Or.inl rfl)))
      (comp_monodromy_hookThree hS' h₂' h₁₁' h₂₁' cY R'.eigenvalues hac' hbc' hcab')
    have e3 : -(γ' * q' * (-γ' * q'⁻¹) ^ 3) = (q' ^ 2)⁻¹ := by
      field_simp
      linear_combination R'.triple.gamma_pow
    rw [e3] at e2
    have h2 := pow_ne_zero 2 hq'
    refine e2.imp (fun e => ?_) (.imp (fun e => ?_) fun e => ?_)
    · rw [← e, mul_inv_cancel₀ h2]
    · rw [← e, mul_inv_cancel₀ h2]
    · field_simp at e
      linear_combination e

/-- If the values of the double braidings of two generators are as in
`TubaWenzl.IsRegularLabelling.values_of_common_row`, the eigenvalues agree up to a common sign. -/
theorem IsRegularTriple.exists_sign (h : IsRegularTriple l n q r γ)
    (h' : IsRegularTriple l n' q' r' γ') (hq : q' ^ 2 = q ^ 2) {P Q : ℂ} (hP : q ^ 2 * P ^ 2 = 1)
    (hPj : ∃ j : ℤ, P = γ ^ 2 * (q ^ 2) ^ j) (hPj' : ∃ j : ℤ, P = γ' ^ 2 * (q ^ 2) ^ j)
    (hr : P * Q * q = -r⁻¹) (hr' : P * Q * q' = -r'⁻¹) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ γ' * q' = s * (γ * q) ∧ -γ' * q'⁻¹ = s * (-γ * q⁻¹) ∧
      γ' * r'⁻¹ = s * (γ * r⁻¹) := by
  obtain ⟨hq0, -, hγ0⟩ := h.ne_zero
  obtain ⟨hq0', -, -⟩ := h'.ne_zero
  have hu := pow_ne_zero 2 hq0
  obtain ⟨i, hi⟩ := hPj
  obtain ⟨j, hj⟩ := hPj'
  have hsq : ∀ m : ℤ, ((q ^ 2) ^ m) ^ 2 = (q ^ 2) ^ (2 * m) := fun m => by
    rw [mul_comm, zpow_mul, zpow_ofNat]
  have h1 : (l : ℤ) ∣ 2 * i + 1 := by
    rw [← h.isPrimitiveRoot.zpow_eq_one_iff_dvd, zpow_add₀ hu, zpow_one, ← hsq, ← hP, hi]
    linear_combination -q ^ 2 * ((q ^ 2) ^ i) ^ 2 * h.gamma_pow
  have h2 : (l : ℤ) ∣ 2 * (j - i) := by
    rw [← h.isPrimitiveRoot.zpow_eq_one_iff_dvd, mul_sub, zpow_sub₀ hu, ← hsq, ← hsq,
      div_eq_one_iff_eq (pow_ne_zero 2 (zpow_ne_zero i hu))]
    linear_combination -((q ^ 2) ^ j) ^ 2 * h'.gamma_pow + ((q ^ 2) ^ i) ^ 2 * h.gamma_pow +
      (γ' ^ 2 * (q ^ 2) ^ j + γ ^ 2 * (q ^ 2) ^ i) * (hi - hj)
  have h3 : (l : ℤ) ∣ j - i := by
    have e : j - i = (j - i) * (2 * i + 1) - 2 * (j - i) * i := by ring
    rw [e]
    exact dvd_sub (h1.mul_left _) (h2.mul_right _)
  have hγ : γ' ^ 2 = γ ^ 2 := by
    rw [← h.isPrimitiveRoot.zpow_eq_one_iff_dvd, zpow_sub₀ hu,
      div_eq_one_iff_eq (zpow_ne_zero i hu)] at h3
    refine mul_right_cancel₀ (zpow_ne_zero i hu) ?_
    rw [← hi, hj, h3]
  have key : ∀ s : ℂ, γ' * q' = s * (γ * q) → γ' * q' = s * (γ * q) ∧
      -γ' * q'⁻¹ = s * (-γ * q⁻¹) ∧ γ' * r'⁻¹ = s * (γ * r⁻¹) := fun s hs => by
    refine ⟨hs, ?_, ?_⟩
    · field_simp
      refine mul_left_cancel₀ hq0 ?_
      linear_combination γ' * hq - q' * hs
    · linear_combination γ' * hr' - s * γ * hr - P * Q * hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (γ' * q') ^ 2 = (γ * q) ^ 2 by
    rw [mul_pow, mul_pow, hγ, hq]) with e | e
  · exact ⟨1, .inl rfl, key 1 (by rw [e, one_mul])⟩
  · exact ⟨-1, .inr rfl, key (-1) (by rw [e, neg_one_mul])⟩

/-- The values of the double braiding of the object of one box with that of a diagram with an odd
number of boxes. -/
theorem IsRegularLabelling.exists_eq_zpow (R : IsRegularLabelling S X l n q r γ)
    {lam : YoungDiagram} (hl : lam ∈ S) (hodd : Odd lam.card) {V U : C} (e : V ≅ X lam)
    {f : U ⟶ V ⊗ X oneBox} (hf : f ≠ 0) {m : ℂ} (hm : f ≫ monodromy V (X oneBox) = m • f) :
    ∃ j : ℤ, m = γ ^ 2 * (q ^ 2) ^ j := by
  obtain ⟨_, δ, cX⟩ := R.exists_crossingData
  obtain ⟨hq, hr, hγ⟩ := R.triple.ne_zero
  have hg : (γ ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact R.triple.gamma_pow
  obtain ⟨j, hj⟩ := exists_value_eq_zpow R.labelling R.lower cX (g := γ ^ 2) (u := q ^ 2)
    (pow_ne_zero 2 hq) hg (by field_simp) (mul_pow γ q 2)
    ⟨-n, by rw [zpow_neg, zpow_natCast, ← R.triple.sq_eq, mul_pow, inv_pow]⟩ _ hl rfl e hf hm
  obtain ⟨i, hi⟩ := hodd
  exact ⟨j, by rw [hj, hi, pow_succ, pow_mul, hg, one_pow, one_mul]⟩

/-- **One common summand of two boxes.** If the squares of the objects of one box of two labellings
have, besides the unit object, only the object of `[2]` in common, the eigenvalues agree up to a
common sign. -/
theorem exists_sign_of_common_row (R : IsRegularLabelling S X l n q r γ)
    (R' : IsRegularLabelling S' Y l n' q' r' γ') (i : X twoRow ≅ Y twoRow)
    (hne : IsEmpty (X twoCol ≅ Y twoCol)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ γ' * q' = s * (γ * q) ∧ -γ' * q'⁻¹ = s * (-γ * q⁻¹) ∧
      γ' * r'⁻¹ = s * (γ * r⁻¹) := by
  have hS := R.labelling
  have hS' := R'.labelling
  have hsq := IsBoxRuleLabelling.hasThreeSummandSquare ℂ hS (R.mem twoRow (by decide))
    (R.mem twoCol (by decide))
  have hsq' := IsBoxRuleLabelling.hasThreeSummandSquare ℂ hS' (R'.mem twoRow (by decide))
    (R'.mem twoCol (by decide))
  have := hsq.simple
  have := hsq'.simple
  have := hsq.simple_left
  have := hsq.simple_right
  have := hsq'.simple_left
  have := hsq'.simple_right
  obtain ⟨_⟩ := hsq'.nonempty_exactPairing ℂ
  obtain ⟨lam, ⟨hl, ⟨e⟩⟩, -⟩ := hS.2.2.2.2.1 (Y oneBox) inferInstance
  obtain ⟨lam', ⟨hl', ⟨e'⟩⟩, -⟩ := hS'.2.2.2.2.1 (X oneBox) inferInstance
  have hodd := odd_card_of_iso ℂ hS R.lower hS' R'.lower hl e
  have hodd' := odd_card_of_iso ℂ hS' R'.lower hS R.lower hl' e'
  -- the product of the two objects has two summands
  obtain ⟨p, P, Q, hp, h0, h1, hM⟩ := exists_idempotent_of_card_eq_two (k := ℂ) hS hl (by
    rw [← hS.finrank_hom_square_eq_card ℂ hl e, hsq.finrank_hom_square ℂ hsq',
      (Linear.homCongr ℂ (Iso.refl (X twoRow)) i.symm).finrank_eq, finrank_end_simple,
      finrank_hom_simple_eq_zero ℂ hne,
      finrank_hom_simple_eq_zero ℂ ⟨fun f => hsq'.left_right.false (i.symm ≪≫ f)⟩,
      finrank_hom_simple_eq_zero ℂ ⟨fun f => hsq.left_right.false (i ≪≫ f.symm)⟩]) e
  let β := β_ (X oneBox) (Y oneBox)
  obtain ⟨p', hp', h0', h1', hM'⟩ : ∃ p' : X oneBox ⊗ Y oneBox ⟶ X oneBox ⊗ Y oneBox,
      p' ≫ p' = p' ∧ p' ≠ 0 ∧ p' ≠ 𝟙 _ ∧
        monodromy (X oneBox) (Y oneBox) = P • p' + Q • (𝟙 _ - p') := by
    refine ⟨β.hom ≫ p ≫ β.inv, by simp [reassoc_of% hp], fun h => h0 ?_, fun h => h1 ?_, ?_⟩
    · simpa using congrArg (β.inv ≫ · ≫ β.hom) h
    · simpa using congrArg (β.inv ≫ · ≫ β.hom) h
    · have e1 : monodromy (X oneBox) (Y oneBox) =
          β.hom ≫ monodromy (Y oneBox) (X oneBox) ≫ β.inv := by simp [monodromy, β]
      rw [e1, hM]
      simp
  obtain ⟨a1, a2, a3⟩ := R.values_of_common_row R' i hne hp h0 h1 hM
  obtain ⟨b1, b2, b3⟩ :=
    R'.values_of_common_row R i.symm ⟨fun f => hne.false f.symm⟩ hp' h0' h1' hM'
  obtain ⟨hu2, hu3⟩ := R.triple.pow_ne_one
  obtain ⟨hv2, hv3⟩ := R'.triple.pow_ne_one
  obtain ⟨hK, hK3⟩ := R.triple.sq_ne_one_of_mul_eq a1
  obtain ⟨-, hK3'⟩ := R'.triple.sq_ne_one_of_mul_eq b1
  obtain ⟨hq, hP⟩ := eq_and_eq_inv_of_values (pow_ne_zero 2 R.triple.ne_zero.1)
    (pow_ne_zero 2 R'.triple.ne_zero.1) hu3 hv2 hv3 hK hK3 hK3' a2 a3 b2 b3
  rcases hP with hP | hP
  · refine R.triple.exists_sign R'.triple hq hP (R.exists_eq_zpow hl hodd e h0 (by simp [hM, hp]))
      ?_ a1 b1
    rw [← hq]
    exact R'.exists_eq_zpow hl' hodd' e' h0' (by simp [hM', hp'])
  · rw [mul_comm P Q] at a1 b1
    refine R.triple.exists_sign R'.triple hq hP (R.exists_eq_zpow hl hodd e
      (sub_ne_zero.2 h1.symm) (by simp [hM, hp])) ?_ a1 b1
    rw [← hq]
    exact R'.exists_eq_zpow hl' hodd' e' (sub_ne_zero.2 h1'.symm) (by simp [hM', hp'])

end TubaWenzl
