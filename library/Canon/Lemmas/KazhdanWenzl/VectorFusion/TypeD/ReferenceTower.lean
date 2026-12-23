/-
The reference category of type D for every scalar of the braiding.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionClassified
import Canon.Lemmas.KazhdanWenzl.VectorFusion.TypeD.Reference

/-!
# Reference categories of type D with a scalar

* `TubaWenzl.exists_reference_typeD`: for every `γ` with `γ ^ 4 = 1` some category labelled by the
  completed orthogonal label set has a power tower with the parameters of type `D` and the scalar
  `γ` that is reached by its generators.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl TensorCat

universe v u

namespace TubaWenzl

variable {n M : ℕ} {P : Param ℂ} {γ : ℂ}

/-- The parameters of type `D` with a scalar `γ`, as a fusion triple up to a common sign. -/
theorem exists_isFusionTriple_typeD (hn : 3 ≤ n) (hM : 3 ≤ M)
    (hq : IsPrimitiveRoot ((P.q : ℂ) ^ 2) (2 * n + M - 2))
    (hr : (P.r : ℂ) = (P.q : ℂ) ^ (2 * n - 1)) (hγ : γ ^ 4 = 1) :
    ∃ s γ₁ : ℂ, s ^ 2 = 1 ∧ γ = s * γ₁ ∧
      IsFusionTriple (labelSet true true (2 * n) M) (s * P.q) (s * P.r) γ₁ := by
  have hparam := isFusionParameter_typeD (by omega) hM hq hr
  obtain ⟨s, γ₁, hs, hγs, hγ₁⟩ : ∃ s γ₁ : ℂ, (s = 1 ∨ s = -1) ∧ γ = s * γ₁ ∧
      (γ₁ = 1 ∨ γ₁ = Complex.I) := by
    have h : (γ - 1) * (γ + 1) * ((γ - Complex.I) * (γ + Complex.I)) = 0 := by
      linear_combination hγ - (γ ^ 2 - 1) * Complex.I_sq
    rcases mul_eq_zero.1 h with h | h <;> rcases mul_eq_zero.1 h with h | h
    · exact ⟨1, 1, .inl rfl, by linear_combination h, .inl rfl⟩
    · exact ⟨-1, 1, .inr rfl, by linear_combination h, .inl rfl⟩
    · exact ⟨1, Complex.I, .inl rfl, by linear_combination h, .inr rfl⟩
    · exact ⟨-1, Complex.I, .inr rfl, by linear_combination h, .inr rfl⟩
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hq2 : (s * P.q) ^ 2 = (P.q : ℂ) ^ 2 := by rw [mul_pow, hs2, one_mul]
  have hne : (P.q : ℂ) ^ 2 ≠ 1 := fun h =>
    hq.pow_ne_one_of_pos_of_lt one_ne_zero (by omega) (by rw [pow_one, h])
  refine ⟨s, γ₁, hs2, hγs, hγ₁, ?_, ?_, ?_, ?_, ?_⟩
  · refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * (2 * n + M - 2), by omega, ?_⟩
    rw [pow_mul, hq2, hq.pow_eq_one]
  · exact fun h => hne (by rw [← hq2, h, one_pow])
  · exact fun h => hne (by rw [← hq2, h, neg_one_sq])
  · refine ⟨(2 * n - 1 : ℕ), ?_⟩
    rw [zpow_natCast, mul_pow, hr]
    rcases hs with rfl | rfl
    · exact .inl (by simp)
    · rcases neg_one_pow_eq_or ℂ (2 * n - 1) with h | h
      · exact .inr (by rw [h]; ring)
      · exact .inl (by rw [h])
  · rcases hs with rfl | rfl
    · exact .inl (by rwa [one_mul, one_mul])
    · exact .inr (by rwa [neg_one_mul, neg_one_mul, neg_neg, neg_neg])

/-- **The reference category of type `D` with the scalar `γ`.** -/
theorem exists_reference_typeD (hn : 3 ≤ n) (hM : 3 ≤ M)
    (hq : IsPrimitiveRoot ((P.q : ℂ) ^ 2) (2 * n + M - 2))
    (hr : (P.r : ℂ) = (P.q : ℂ) ^ (2 * n - 1)) (hγ : γ ^ 4 = 1) :
    ∃ (A : Type) (_ : Ring A) (B : Set A) (𝒪 : BraidedCategorification.{0, 0, v, u} ℂ B)
      (Y : YoungDiagram → 𝒪.C) (p : ExactPairing (Y oneBox) (Y oneBox))
      (T : Tower P fun n => End (lpow (Y oneBox) n)),
      IsBoxRuleLabelling (completedLabels (2 * n) M) Y ∧ T.IsPowerTower p γ ∧
      (∀ m, Function.Surjective (T.genHom m)) ∧
      rSymbol ℂ (Y oneBox) (Y oneBox) (Y twoCol) = (γ * -(P.q : ℂ)⁻¹) • LinearMap.id ∧
      (∀ m m', ¬ m ≡ m' [MOD 2] → ∀ f : lpow (Y oneBox) m ⟶ lpow (Y oneBox) m', f = 0) ∧
      RetractPres.Generates (lpow (Y oneBox)) := by
  have hN : 3 ≤ 2 * n := by omega
  have h3 := forall_card_three_mem_labelSet (o := true) (o' := true) hN hM
  have hsub : labelSet true true (2 * n) M ⊆ completedLabels (2 * n) M :=
    labelSet_true_true _ _ ▸ orthogonalLabels_subset_completedLabels _ _
  have h3' : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ completedLabels (2 * n) M :=
    fun μ hμ => hsub (h3 μ hμ)
  obtain ⟨h₂, h₁₁⟩ := (two_mem_labelSet h3).imp (@hsub _) (@hsub _)
  obtain ⟨s, γ₁, hs, rfl, hok⟩ := exists_isFusionTriple_typeD hn hM hq hr hγ
  obtain ⟨A, _, B, 𝒪, Y, hY, he⟩ := completed_realised.{0, v, u} (hasCompletedRules h3) h3 hok
  have := 𝒪.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒪.C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ 𝒪.C := IsMultitensor.monoidalLinear
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [← sq, hs])
  have hγ0 : s * γ₁ ≠ 0 := fun h => by simp [h] at hγ
  have heta : P.eta ≠ 0 := fun h => by
    refine hq.pow_ne_one_of_pos_of_lt one_ne_zero (by omega) ?_
    rw [pow_one, sq]
    nth_rw 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ P.q.ne_zero
  replace he : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (s * γ₁ * P.q)
      (-(s * γ₁) * (P.q : ℂ)⁻¹) (s * γ₁ * (P.r : ℂ)⁻¹) := by
    convert he using 1
    · ring
    · rw [mul_inv, hs']
      ring
    · rw [mul_inv, hs']
      ring
  obtain ⟨P', γ', -, he₁, hd⟩ := exists_loop_of_labelling h₂ h₁₁ h3' 𝒪 Y hY
  obtain ⟨ea, eb, ec⟩ := he.unique he₁
  rw [Param.loop_eq_of_eigenvalues hγ0 heta ea eb ec] at hd
  obtain ⟨p, T, hT, hbot, -⟩ := exists_powerTower_of_eigenvalues
    (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hY h₂ h₁₁) P hγ
    (fun e => by
      refine IsBoxRuleLabelling.eigenvalue_ne ℂ hY h₂ h₁₁ (Or.inr (Or.inr
        ⟨h3' _ (by decide), h3' _ (by decide), h3' _ (by decide)⟩)) he ?_
      have := P.q.ne_zero
      field_simp
      linear_combination e * (s * γ₁)) he hd
  obtain ⟨A₀, _, B₀, 𝒵, Z, T₀, hZ, h₀, hgen⟩ : HasReference.{0, v, u} _ P :=
    (hasModel_completed.{v, u} (by omega) hM hq hr).hasReference
  have hfin : ∀ U V : 𝒪.C, FiniteDimensional ℂ (U ⟶ V) := 𝒪.isTensor.finite_hom
  have : ∀ U V : 𝒵.C, FiniteDimensional ℂ (U ⟶ V) := 𝒵.isTensor.finite_hom
  have : ∀ n, Module.Finite ℂ (End (lpow (Y oneBox) n)) := fun n => hfin _ _
  exact ⟨A, inferInstance, B, 𝒪, Y, p, T, hY, hT,
    T.genHom_surjective_of_finrank_le T₀ hbot.injective h₀ hgen fun n =>
      ((finrank_end_lpow ℂ hY n).trans (finrank_end_lpow ℂ hZ n).symm).le,
    by rw [he.2.1.2, neg_mul, mul_neg],
    fun m m' hm f => hom_lpow_eq_zero_of_not_modEq ℂ hY hm f,
    generates_of_simple_retract ℂ _ (exists_retract_lpow ℂ hY
      (isConnectedBelow_completedLabels hN hM))⟩

end TubaWenzl
