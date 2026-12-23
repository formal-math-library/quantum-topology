/-
Models of the categories with the fusion rules of the fusion categories of rank at least two.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Determination
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.LabelledBoundModel
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientLabelling

/-!
# Fusion categories of rank at least two

The simple objects of a quotient of the Kauffman category with two bounds of rank at least two,
other than two orthogonal ones of rank two, are labelled by the diagrams of the bounds. A category
with such labels has a model with the same bounds.

* `TubaWenzl.IsKauffmanQuotient.exists_labelling_labelSet`,
  `TubaWenzl.IsKauffmanQuotient.exists_labelling_completedLabels`: the labels of a quotient.
* `TubaWenzl.hasBoundModel_fusion`, `TubaWenzl.hasBoundModel_completed`,
  `TubaWenzl.hasBoundModel_twoColumns`: the models of a labelled category.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe v u

/-- With a symplectic bound on the rows an orthogonal bound on the columns is odd. -/
theorem Bound.odd_of_symplectic {l N M : ℕ} {q r : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l)
    (hb : Bound true l N q r) (hb' : Bound false l M q (-r⁻¹)) : Odd N := by
  by_contra hev
  obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.1 hev
  have hl' := order_eq_exponent_add hl hb hb'
  simp only [exponent] at hl'
  obtain ⟨h1, -, h3⟩ := hb
  have hr : r = q ^ (t + t - 1) := h3.resolve_right fun h => hev h.1
  have hr' : r⁻¹ = q ^ (2 * M + 1) := neg_inj.1 hb'.2
  have hq : q ≠ 0 := fun h0 => by
    have h := hl.pow_eq_one
    rw [h0, zero_pow two_ne_zero, zero_pow (by omega)] at h
    exact zero_ne_one h
  have e : (q ^ 2) ^ (t + M) = 1 := by
    rw [← pow_mul, show 2 * (t + M) = t + t - 1 + (2 * M + 1) by omega, pow_add, ← hr, ← hr',
      mul_inv_cancel₀ (by rw [hr]; exact pow_ne_zero _ hq)]
  have := Nat.le_of_dvd (by omega) (hl.dvd_of_pow_eq_one _ e)
  omega

/-- The parameters of a family with a nonzero loop value have a category. -/
theorem exists_familyParam {o : Bool} {l N : ℕ} {q : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l)
    (hl1 : 1 < l) (hN : 1 ≤ N)
    (hd : 1 + (familyValue o N q - (familyValue o N q)⁻¹) / (q - q⁻¹) ≠ 0) :
    ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue o N q ∧ P.eta ≠ 0 ∧
      HasPowerCategory.{v, u} P := by
  have hq : q ≠ 0 := fun h0 => by
    have h := hl.pow_eq_one
    rw [h0, zero_pow two_ne_zero, zero_pow (by omega)] at h
    exact zero_ne_one h
  have hη : ∀ P : Param ℂ, (P.q : ℂ) = q → P.eta ≠ 0 := fun P hP =>
    Param.eta_ne_zero (by omega) (hP.symm ▸ hl)
  have hz : q - q⁻¹ ≠ 0 := fun e => hl.ne_one hl1 (by
    rw [sq, ← mul_inv_cancel₀ hq]
    linear_combination q * e)
  cases o
  · have h : 1 - qInt (Units.mk0 q hq) (2 * N + 1) ≠ 0 := by
      intro e
      have he := qInt_mul_sub (q := Units.mk0 q hq) (2 * N + 1)
      rw [Units.val_mk0, inv_pow] at he
      refine hd ?_
      simp only [familyValue]
      rw [show -q ^ (2 * N + 1) - (-q ^ (2 * N + 1))⁻¹ =
          -qInt (Units.mk0 q hq) (2 * N + 1) * (q - q⁻¹) by rw [neg_mul, he, inv_neg]; ring,
        mul_div_cancel_right₀ _ hz, ← sub_eq_add_neg, e]
    exact ⟨Param.symp N _ h, rfl, by simp [Param.symp, familyValue], hη _ rfl,
      (BraidDatum.symp N _ h).exists_model⟩
  · have h : 1 + qInt (Units.mk0 q hq) (N - 1) ≠ 0 := by
      intro e
      have he := qInt_mul_sub (q := Units.mk0 q hq) (N - 1)
      rw [Units.val_mk0, inv_pow] at he
      refine hd ?_
      simp only [familyValue]
      rw [← he, mul_div_cancel_right₀ _ hz, e]
    exact ⟨Param.orth N _ h, rfl, by simp [Param.orth, familyValue], hη _ rfl,
      (BraidDatum.orth hN _ h).exists_model⟩

section Labels

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [IsSemisimple D]
  {V : D} {q r : ℂ} {o o' : Bool} {l N M : ℕ}

/-- A marked walk rule at every parameter of the family with the two bounds labels a quotient
with these bounds. -/
theorem IsKauffmanQuotient.exists_labelling_of_bounds
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hb : Bound o l N q r) (hb' : Bound o' l M q (-r⁻¹)) (hN : 1 ≤ N) {S : Set YoungDiagram}
    (hrule : ∀ P : Param ℂ, IsPrimitiveRoot ((P.q : ℂ) ^ 2) l → Bound o l N P.q P.r →
      Bound o' l M P.q (-(P.r : ℂ)⁻¹) → (P.r : ℂ) = familyValue o N P.q →
      ((P.r : ℂ) - (P.r : ℂ)⁻¹) / ((P.q : ℂ) - (P.q : ℂ)⁻¹) + 1 ≠ 0 →
      ∃ (Γ : WalkRule P) (f : Γ.V → YoungDiagram), Γ.IsMarkedBoxRule S f) :
    ∃ Y : YoungDiagram → D, IsBoxRuleLabelling S Y := by
  have hl1 : 1 < l := lt_of_le_of_lt hb.eq_pow.1 hb.eq_pow.2.1
  obtain ⟨s, hs, hr⟩ := hb.exists_familyValue
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have e : 1 + (s * r - (s * r)⁻¹) / (s * q - (s * q)⁻¹) = 1 + (r - r⁻¹) / (q - q⁻¹) := by
    rcases hs with rfl | rfl
    · simp
    · rw [show (-1) * r - ((-1) * r)⁻¹ = -(r - r⁻¹) by rw [neg_one_mul, inv_neg]; ring,
        show (-1) * q - ((-1) * q)⁻¹ = -(q - q⁻¹) by rw [neg_one_mul, inv_neg]; ring,
        neg_div_neg_eq]
  have hl' : IsPrimitiveRoot ((s * q) ^ 2) l := by rwa [mul_pow, hs2, one_mul]
  obtain ⟨P, hPq, hPr, hη, hP⟩ := exists_familyParam.{0, 0} (o := o) hl' hl1 hN
    (by rwa [hr, e])
  rw [hr] at hPr
  have hbs : Bound o l N (s * q) (s * r) ∧ Bound o' l M (s * q) (-(s * r)⁻¹) := by
    rcases hs with rfl | rfl
    · simpa using ⟨hb, hb'⟩
    · exact ⟨by simpa using hb.neg, by simpa using hb'.neg⟩
  obtain ⟨Γ, f, hΓ⟩ := hrule P (by rwa [hPq]) (by rw [hPq, hPr]; exact hbs.1)
    (by rw [hPq, hPr]; exact hbs.2) (by rw [hPq, hPr, hr])
    (by rw [hPq, hPr, add_comm, e]; exact hd)
  exact hK.exists_labelling hd hs2 hPq hPr hη hP hΓ

/-- **The labels of a quotient** with a symplectic bound on the rows, both of rank at least two. -/
theorem IsKauffmanQuotient.exists_labelling_labelSet
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hb : Bound o l N q r) (hb' : Bound false l M q (-r⁻¹)) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ Y : YoungDiagram → D, IsBoxRuleLabelling (labelSet o false N M) Y := by
  refine hK.exists_labelling_of_bounds hd hl hb hb' (by omega) fun P hl hb hb' hr _ => ?_
  have h2 : twoRow ∈ labelSet o false N M ∧ twoCol ∈ labelSet o false N M := by
    obtain ⟨a, b, c, d⟩ := lengths_rowDiagram 2
    obtain ⟨a', b', c', d'⟩ := lengths_colDiagram 2
    rw [show twoRow = rowDiagram 2 from rfl, show twoCol = colDiagram 2 from rfl]
    cases o <;> simp [labelSet, a, c, a', b', c'] <;> omega
  have hr' : (P.r : ℂ)⁻¹ = (P.q : ℂ) ^ (2 * M + 1) := neg_inj.1 hb'.2
  suffices h : P.IsRegular (labelSet o false N M) from
    ⟨_, _, h.isMarkedBoxRule h2.1 h2.2⟩
  have hl' := order_eq_exponent_add hl hb hb'
  cases o
  · simp only [exponent] at hl'
    rw [labelSet_false_false]
    refine isRegular_symplecticLabels P ?_ ?_ hr
    · rwa [show 2 * (N + M + 1) = l by omega]
    · rw [show 2 * (N + M + 1) = 2 * N + 1 + (2 * M + 1) by omega, pow_add, ← hr',
        show (P.q : ℂ) ^ (2 * N + 1) = -(P.r : ℂ) by rw [hr]; simp [familyValue], neg_mul,
        mul_inv_cancel₀ P.r.ne_zero]
  · simp only [exponent] at hl'
    rw [labelSet_true_false]
    have hodd := hb.odd_of_symplectic hl hb'
    refine isRegular_orthoSymplecticLabels P hodd (by omega) ⟨?_, fun j hj => ?_⟩ hr
    · rw [show N + 2 * M = N - 1 + (2 * M + 1) by omega, pow_add, ← hr',
        show (P.q : ℂ) ^ (N - 1) = (P.r : ℂ) from hr.symm, mul_inv_cancel₀ P.r.ne_zero]
    · rw [show N + 2 * M = l by omega]
      exact hl.dvd_of_pow_eq_one j (by rw [← pow_mul, mul_comm, pow_mul, hj, one_pow])

/-- **The labels of a quotient** with two orthogonal bounds of rank at least three. -/
theorem IsKauffmanQuotient.exists_labelling_completedLabels
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) (hl : IsPrimitiveRoot (q ^ 2) l)
    (hb : Bound true l N q r) (hb' : Bound true l M q (-r⁻¹)) (hN : 3 ≤ N) (hM : 3 ≤ M) :
    ∃ Y : YoungDiagram → D, IsBoxRuleLabelling (completedLabels N M) Y :=
  hK.exists_labelling_of_bounds hd hl hb hb' (by omega) fun P hl hb hb' hr hd =>
    hasCompletedRules (forall_card_three_mem_labelSet hN hM) P
      (isFusionParameter_iff.2 ⟨l, N, M, true, true, hl, hd, rfl, hb, hb'⟩) hr

end Labels

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsSemisimple C]
  [IsTensor ℂ C] {o : Bool} {N M : ℕ} {X : YoungDiagram → C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The model** of a category labelled by a fusion label set with a symplectic bound on the rows,
both of rank at least three. -/
theorem hasBoundModel_fusion (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hX : IsBoxRuleLabelling (labelSet o false N M) X) : HasBoundModel C o false N M := by
  have h3 := forall_card_three_mem_labelSet (o := o) (o' := false) hN hM
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  obtain ⟨q, r, γ, hok, he⟩ :=
    exists_isFusionTriple_of_labelling h3 (BraidedCategorification.self ℂ C) X hX
  obtain ⟨q', γ', -, -, hγ', hp, ea, eb, ec⟩ := exists_family_triple hN hM hok
  obtain ⟨P, hq, hr, href⟩ := exists_reference_fusion.{0, v, u} h3 q' hp
  rw [← ea, ← eb, ← ec, ← hr, ← hq] at he
  rw [← hr, ← hq] at hp
  obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM hp
  have hl2 : 2 < l := by
    rw [order_eq_exponent_add hl hb hb']
    cases o <;> simp only [exponent] <;> omega
  exact hasBoundModel_of_reference (.of_le mem_labelSet_of_le) h₂ h₁₁ hl hl2 hb hb' href
    (exists_loop_of_labelling h₂ h₁₁ h3) (BraidedCategorification.self ℂ C) hX hγ' he

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The model** of a category labelled by a completed orthogonal label set. -/
theorem hasBoundModel_completed (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hX : IsBoxRuleLabelling (completedLabels N M) X) : HasBoundModel C true true N M := by
  have h3 := forall_card_three_mem_labelSet (o := true) (o' := true) hN hM
  have h3' : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ completedLabels N M := fun μ hμ =>
    orthogonalLabels_subset_completedLabels N M (h3 μ hμ)
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  have h₂' := orthogonalLabels_subset_completedLabels N M h₂
  have h₁₁' := orthogonalLabels_subset_completedLabels N M h₁₁
  obtain ⟨q, r, γ, hok, he⟩ :=
    exists_isFusionTriple_of_completedLabels h3 (BraidedCategorification.self ℂ C) X hX
  obtain ⟨q', γ', -, -, hγ', hp, ea, eb, ec⟩ := exists_family_triple hN hM hok
  obtain ⟨P, hq, hr, href⟩ :=
    exists_reference_completed.{0, v, u} (hasCompletedRules h3) h3 q' hp
  rw [← ea, ← eb, ← ec, ← hr, ← hq] at he
  rw [← hr, ← hq] at hp
  obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM hp
  have hl2 : 2 < l := by
    rw [order_eq_exponent_add hl hb hb']
    simp only [exponent]
    omega
  exact hasBoundModel_of_reference (isConnectedBelow_completedLabels hN hM) h₂' h₁₁' hl hl2 hb hb'
    href (exists_loop_of_labelling h₂' h₁₁' h3') (BraidedCategorification.self ℂ C) hX hγ' he

/-- **The model** of a category labelled by a label set with two columns. -/
theorem hasBoundModel_twoColumns (hN : 2 ≤ N) (ho : o = true → 3 ≤ N)
    (hX : IsBoxRuleLabelling (labelSet o false N 2) X) : HasBoundModel C o false N 2 := by
  obtain ⟨h₂, h₁₁, -⟩ := mem_twoColumns hN ho
  let 𝒞 : BraidedCategorification.{0, u, v, u} ℂ (GrothendieckRing.simpleClasses C) :=
    BraidedCategorification.self ℂ C
  have hloop : ∀ (𝒟 : BraidedCategorification.{0, u, v, u} ℂ (GrothendieckRing.simpleClasses C))
      (Z : YoungDiagram → 𝒟.C), IsBoxRuleLabelling (labelSet o false N 2) Z →
      ∃ (P : Param ℂ) (γ : ℂ), γ ^ 4 = 1 ∧
        HasEigenvalues (Z oneBox) (Z twoRow) (Z twoCol) (γ * P.q) (-γ * (P.q : ℂ)⁻¹)
          (γ * (P.r : ℂ)⁻¹) ∧
        IsSelfDualityScalar ℂ (Z oneBox) (γ ^ 2 * P.d) := fun 𝒟 Z hZ => by
    have := 𝒟.isTensor.toIsMultitensor
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := 𝒟.C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := 𝒟.C)
    obtain ⟨a, b, c, he⟩ :=
      (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hZ h₂ h₁₁).exists_hasEigenvalues ℂ
    obtain ⟨P, γ, -, -, h4, -, -, -, -, heP, hdP⟩ := exists_parameters_of_ne (k := ℂ) hZ h₂ h₁₁
      he (eigenvalue_ne_twoColumns hN ho hZ he)
    exact ⟨P, γ, h4, heP, hdP⟩
  obtain ⟨a, b, c, he⟩ :=
    (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hX h₂ h₁₁).exists_hasEigenvalues ℂ
  obtain ⟨P, γ, p, T, hγ, hq, hT, -, -, heP, hd⟩ := exists_parameters_of_ne (k := ℂ) hX h₂ h₁₁ he
    (eigenvalue_ne_twoColumns hN ho hX he)
  have hlab : T.IsLabelled p γ (labelSet o false N 2) :=
    ⟨hX, .of_le mem_labelSet_of_le, hT, fun h => by simp [h] at hγ, hq, heP⟩
  obtain ⟨K, R, h1, h1', hRo, hR, hKo, hKs⟩ := hlab.exists_columns_twoColumns hN ho hγ hd
  obtain ⟨P₀, s, hs, hq₀, hr₀, -, ⟨l, hl, hl2, hb, hb'⟩, href⟩ :=
    Param.exists_reference_twoColumns.{0, v, u} hN ho
      (P.qz_two_ne_zero_of_sq_ne hq) K R h1 h1' hRo hR hKo hKs
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs2
  refine hasBoundModel_of_reference (.of_le mem_labelSet_of_le) h₂ h₁₁ hl hl2 hb hb' href hloop 𝒞
    hX (γ := s * γ) ?_ ?_
  · rw [mul_pow, hγ, mul_one]
    rcases hs with rfl | rfl <;> norm_num
  · have ea : s * γ * P₀.q = γ * P.q := by rw [hq₀]; linear_combination γ * (P.q : ℂ) * hs2
    have eb : -(s * γ) * (P₀.q : ℂ)⁻¹ = -γ * (P.q : ℂ)⁻¹ := by
      rw [hq₀, mul_inv, hsi]; linear_combination -γ * (P.q : ℂ)⁻¹ * hs2
    have ec : s * γ * (P₀.r : ℂ)⁻¹ = γ * (P.r : ℂ)⁻¹ := by
      rw [hr₀, mul_inv, hsi]; linear_combination γ * (P.r : ℂ)⁻¹ * hs2
    rw [ea, eb, ec]
    exact heP

end TubaWenzl
