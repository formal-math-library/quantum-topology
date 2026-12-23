/-
Labels with two neighbours under the one-box rule.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.RegularLabelling
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.SquareComponents
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.StepValues

/-!
# Labels with two neighbours

* `TubaWenzl.IsRegularTriple.mul_sq_mul_ne`, `TubaWenzl.IsRegularTriple.zpow_mul_ne`: relations that
  the eigenvalues of a regular triple do not satisfy.
* `TubaWenzl.IsRegularLabelling.exists_mul_mul_eq_neg`: the product of the two values of the double
  braiding with the object of one box at a label with two neighbours.
-/

namespace KazhdanWenzl.SelfDual

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {X : C} [ExactPairing X X] {a b c δ : k}

/-- The two roots of the skein relation can be exchanged. -/
theorem CrossingData.swap (h : CrossingData X a b c δ) : CrossingData X b a c δ where
  mu_ne_zero := h.mu_ne_zero
  mul_sq_eq_one := by rw [mul_comm, h.mul_sq_eq_one]
  loop := h.loop
  loop_relation := by linear_combination h.loop_relation
  coev_braiding := h.coev_braiding
  braiding_ev := h.braiding_ev
  quadratic := by rw [mul_comm b a, add_comm b a, h.quadratic]

end KazhdanWenzl.SelfDual

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl KazhdanWenzl.SelfDual

universe v u

variable {l n : ℕ} {q r γ : ℂ}

/-- A relation that the eigenvalues of a regular triple do not satisfy. -/
theorem IsRegularTriple.mul_sq_mul_ne (h : IsRegularTriple l n q r γ) {s t : ℂ}
    (hs : s = γ * q ∨ s = -γ * q⁻¹) (ht : t = γ * q ∨ t = -γ * q⁻¹) :
    γ * r⁻¹ * s ^ 2 * t ≠ -1 := by
  have h2 := h.two_le
  have h2' := h.add_two_le
  obtain ⟨hq, hr, -⟩ := h.ne_zero
  have hγ := h.gamma_pow
  intro e
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> field_simp at e
  · exact h.ne_neg_pow_three (by linear_combination e - q ^ 3 * hγ)
  · obtain rfl : r = q := by linear_combination e + q * hγ
    have := h.isPrimitiveRoot.pow_inj (i := 1) (by omega) (by omega) ((pow_one _).trans h.sq_eq)
    omega
  · have e1 : r * q = -1 := by linear_combination e - hγ
    have := Nat.le_of_dvd (by omega) (h.isPrimitiveRoot.dvd_of_pow_eq_one (n + 1) (by
      rw [pow_succ, ← h.sq_eq]
      linear_combination (r * q - 1) * e1))
    omega
  · exact h.mul_pow_three_ne (by linear_combination e + hγ)

/-- If `q ^ 2` has the order `4`, the quotient of two eigenvalues is no power of `q ^ 2`. -/
theorem IsRegularTriple.zpow_mul_ne (h : IsRegularTriple 4 n q r γ) {t : ℂ}
    (ht : t = γ * q ∨ t = -γ * q⁻¹) (j : ℤ) : (q ^ 2) ^ j * t ≠ -(γ * r⁻¹) := by
  obtain ⟨hq, -⟩ := h.ne_zero
  have h4 := h.isPrimitiveRoot.pow_eq_one
  have hγ := h.gamma_pow
  intro e
  have hr : r ^ 4 = 1 := by
    have := h.two_le
    have := h.add_two_le
    obtain rfl : n = 2 := by omega
    linear_combination (r ^ 2 + (q ^ 2) ^ 2) * h.sq_eq + h4
  have hj : ((q ^ 2) ^ j) ^ 4 = 1 := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast, h4, one_zpow]
  have ht4 : t ^ 4 = 1 := by
    have e1 := congrArg (· ^ 4) e
    simpa only [mul_pow, hj, one_mul, Even.neg_pow (by decide : Even 4), inv_pow, hr, inv_one,
      mul_one, hγ] using e1
  refine h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num) ?_
  rcases ht with rfl | rfl
  · linear_combination ht4 - q ^ 4 * hγ
  · field_simp at ht4
    linear_combination -ht4 + hγ

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] {S : Set YoungDiagram} {X : YoungDiagram → C}

/-- If the label `μ` has at most two neighbours, it does not occur in both of its products with the
objects of two boxes. -/
theorem IsBoxRuleLabelling.eq_zero_or_eq_zero (h : IsBoxRuleLabelling S X) (h₂ : twoRow ∈ S)
    (h₁₁ : twoCol ∈ S) {μ κ ρ : YoungDiagram} (hμ : μ ∈ S)
    (hN : ∀ ν ∈ S, Adjacent μ ν → ν = κ ∨ ν = ρ) :
    (∀ g : X μ ⟶ X μ ⊗ X twoCol, g = 0) ∨ ∀ g : X μ ⟶ X μ ⊗ X twoRow, g = 0 := by
  have hfin := fun Z W : C => IsLocallyFinite.finite_hom (k := ℂ) Z W
  have := h.2.2.2.1 μ hμ
  obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom ℂ (X μ)
  have e1 := congrArg m (congrArg (GrothendieckRing.mk (X μ) * ·)
    (hasThreeSummandSquare ℂ h h₂ h₁₁).mk_sq)
  simp only [mul_add, mul_one, ← GrothendieckRing.mk_tensor, map_add, hm,
    finrank_end_simple ℂ] at e1
  have e2 := finrank_hom_box_box ℂ h hμ hμ
  have e3 : {ρ : YoungDiagram | (ρ ∈ S ∧ Adjacent μ ρ) ∧ Adjacent ρ μ}.ncard ≤ 2 :=
    (Set.ncard_le_ncard (t := {κ, ρ}) (fun ν hν => hN ν hν.1.1 hν.1.2) (Set.toFinite _)).trans
      ((Set.ncard_insert_le κ {ρ}).trans (by rw [Set.ncard_singleton]))
  rw [(Linear.homCongr ℂ (Iso.refl _) (α_ _ _ _)).finrank_eq] at e2
  have e4 : Module.finrank ℂ (X μ ⟶ X μ ⊗ X twoCol) = 0 ∨
      Module.finrank ℂ (X μ ⟶ X μ ⊗ X twoRow) = 0 := by omega
  exact e4.imp (fun e g => (Module.finrank_zero_iff.1 e).elim g 0)
    fun e g => (Module.finrank_zero_iff.1 e).elim g 0

variable [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **Two neighbours.** If a label `μ` has the two neighbours `κ` and `ρ`, the product of the values
there of the double braiding with the object of one box is determined by the eigenvalues of the
braiding. -/
theorem IsRegularLabelling.exists_mul_mul_eq_neg (R : IsRegularLabelling S X l n q r γ)
    {μ κ ρ : YoungDiagram} (hμ : μ ∈ S) (hκ : κ ∈ S) (hρ : ρ ∈ S) (hne : κ ≠ ρ)
    (hN : ∀ ν ∈ S, (Adjacent μ ν ↔ ν = κ ∨ ν = ρ)) {m₁ m₂ : ℂ} {f₁ : X κ ⟶ X μ ⊗ X oneBox}
    (hf₁ : f₁ ≠ 0) (h₁ : f₁ ≫ monodromy (X μ) (X oneBox) = m₁ • f₁)
    {f₂ : X ρ ⟶ X μ ⊗ X oneBox} (hf₂ : f₂ ≠ 0)
    (h₂ : f₂ ≫ monodromy (X μ) (X oneBox) = m₂ • f₂) :
    ∃ t : ℂ, (t = γ * q ∨ t = -γ * q⁻¹) ∧ m₁ * m₂ * t = -(γ * r⁻¹) := by
  classical
  have h := R.labelling
  have := IsLocallyFinite.hasKernels ℂ C
  have := h.2.2.2.1 μ hμ
  obtain ⟨_, δ, hX⟩ := R.exists_crossingData
  obtain ⟨hab, hac, hbc, -⟩ := R.triple.sq_ne
  have hsq : ∀ {x y : ℂ}, x ^ 2 ≠ y ^ 2 → x ≠ y := fun hxy => mt (congrArg (· ^ 2)) hxy
  have hX₂ := R.mem twoRow (by decide)
  have hX₁₁ := R.mem twoCol (by decide)
  have sq := h.hasThreeSummandSquare ℂ hX₂ hX₁₁
  have hV := FSymbol.exists_eq_smul_id_of_simple (k := ℂ) (X μ)
  -- the two summands of the product and the double braiding on them
  obtain ⟨s, m, hs, hsi, -⟩ := exists_stepValues (k := ℂ) h hμ (Iso.refl (X μ))
  have hs0 : ∀ ν, (s ν).i ≠ 0 := fun ν h0 => by
    have := h.2.2.2.1 ν.1 ν.2.1
    exact id_nonzero (X ν.1) (by rw [← (s ν).retract, h0, Limits.zero_comp])
  have hm : ∀ (ν : BoxNbr S μ) {f : X ν.1 ⟶ X μ ⊗ X oneBox} {z : ℂ}, f ≠ 0 →
      f ≫ monodromy (X μ) (X oneBox) = z • f → m ν = z := fun ν f z hf hz => by
    obtain ⟨y, hy⟩ := exists_forall_comp_monodromy_eq (k := ℂ) h hμ (Iso.refl (X μ)) ν.2.1
    exact (smul_left_injective ℂ (hs0 ν) ((hsi ν).symm.trans (hy _))).trans
      (smul_left_injective ℂ hf ((hy f).symm.trans hz))
  let κ' : BoxNbr S μ := ⟨κ, hκ, (hN κ hκ).2 (.inl rfl)⟩
  let ρ' : BoxNbr S μ := ⟨ρ, hρ, (hN ρ hρ).2 (.inr rfl)⟩
  have huniv : (Finset.univ : Finset (BoxNbr S μ)) = {κ', ρ'} := by
    refine (Finset.eq_univ_of_forall fun ν => ?_).symm
    rcases (hN ν.1 ν.2.1).1 ν.2.2 with e | e
    · exact Finset.mem_insert.2 (.inl (Subtype.ext e))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Subtype.ext e))
  rw [huniv, Finset.sum_pair fun e => hne (congrArg Subtype.val e)] at hs
  set e := (s κ').r ≫ (s κ').i with he
  have he' : 𝟙 _ - e = (s ρ').r ≫ (s ρ').i := by rw [← hs, add_sub_cancel_left]
  have hM : monodromy (X μ) (X oneBox) = m₁ • e + m₂ • (𝟙 _ - e) := by
    rw [he', ← Category.id_comp (monodromy _ _), ← hs, Preadditive.add_comp, Category.assoc,
      Category.assoc, hsi, hsi, hm κ' hf₁ h₁, hm ρ' hf₂ h₂, Linear.comp_smul, Linear.comp_smul]
  have hee : e ≫ e = e := by simp [he]
  have h0 : e ≠ 0 := fun h0 => hs0 κ' (by
    rw [← Category.id_comp (s κ').i, ← (s κ').retract, Category.assoc, ← he, h0, Limits.comp_zero])
  have h1 : e ≠ 𝟙 _ := fun h1 => hs0 ρ' (by
    rw [← Category.id_comp (s ρ').i, ← (s ρ').retract, Category.assoc, ← he', h1, sub_self,
      Limits.comp_zero])
  rcases h.eq_zero_or_eq_zero hX₂ hX₁₁ hμ fun ν hν => (hN ν hν).1 with hB | hA
  · exact ⟨_, .inl rfl, mul_mul_eq_neg_of_idempotent hX (hsq hac) (hsq hbc) hV
      (fun f hf => sq.eq_zero_of_comp_lastTwo_eq R.eigenvalues (hsq hab) (hsq hbc).symm hB hf)
      hee h0 h1 hM⟩
  · exact ⟨_, .inr rfl, mul_mul_eq_neg_of_idempotent hX.swap (hsq hbc) (hsq hac) hV
      (fun f hf => sq.swap.eq_zero_of_comp_lastTwo_eq ⟨R.eigenvalues.2.1, R.eigenvalues.1,
        R.eigenvalues.2.2⟩ (hsq hab).symm (hsq hac).symm hA hf) hee h0 h1 hM⟩

end TubaWenzl
