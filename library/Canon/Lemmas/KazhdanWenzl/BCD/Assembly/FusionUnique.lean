/-
Uniqueness of the categories of a fusion label set, from reference towers.
-/
import Canon.KazhdanWenzl.SelfDualityScalar
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Fusion
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Uniqueness
import Canon.Lemmas.KazhdanWenzl.BCD.Parameters

/-!
# Uniqueness for the fusion label sets

Away from `q = ±1` the eigenvalues of the braiding fix the loop value. So two categories labelled
by one set of diagrams, with the same eigenvalues, have power towers for the same parameters, and
a reference category with a generated nondegenerate tower for these parameters makes them
equivalent. The fusion triples are the two families `r = q ^ (N - 1)`, `r = -q ^ (2 N + 1)` up to
a common sign, so reference categories are needed for these only.

* `TubaWenzl.Param.loop_eq_of_eigenvalues`: the eigenvalues fix `γ ^ 2 d`.
* `TubaWenzl.exists_family_triple`: a fusion triple as a member of the family up to a sign.
* `TubaWenzl.exists_loop_of_labelling`: a labelled category has parameters, the loop value included.
* `TubaWenzl.fusion_equivalence`: uniqueness for the fusion triples of a label set.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe w w' v u

/-- The eigenvalues fix `γ ^ 2 d` when `q` is not `±1`. -/
theorem Param.loop_eq_of_eigenvalues {k : Type*} [Field k] {P P' : Param k} {γ γ' : k}
    (hγ : γ ≠ 0) (hP : P.eta ≠ 0) (ha : γ * P.q = γ' * P'.q)
    (hb : -γ * (P.q : k)⁻¹ = -γ' * (P'.q : k)⁻¹) (hc : γ * (P.r : k)⁻¹ = γ' * (P'.r : k)⁻¹) :
    γ' ^ 2 * P'.d = γ ^ 2 * P.d := by
  have hq := P.q.ne_zero
  have hq' := P'.q.ne_zero
  have hr := P.r.ne_zero
  have hr' := P'.r.ne_zero
  have h2 : γ ^ 2 = γ' ^ 2 :=
    calc γ ^ 2 = (γ * P.q) * -(-γ * (P.q : k)⁻¹) := by field_simp
      _ = γ' ^ 2 := by rw [ha, hb]; field_simp
  have hr2 : γ * P.r = γ' * P'.r :=
    calc γ * P.r = γ ^ 2 / (γ * (P.r : k)⁻¹) := by field_simp
      _ = γ' ^ 2 / (γ' * (P'.r : k)⁻¹) := by rw [h2, hc]
      _ = γ' * P'.r := by field_simp
  have hd : γ * P.eta * (P.d - 1) = γ * P.eta * (P'.d - 1) :=
    calc γ * P.eta * (P.d - 1) = γ * P.r - γ * (P.r : k)⁻¹ := by
          rw [← mul_sub, P.skein, Param.eta]; ring
      _ = γ' * ((P'.r : k) - (P'.r : k)⁻¹) := by rw [hr2, hc]; ring
      _ = (γ' * P'.q + -γ' * (P'.q : k)⁻¹) * (P'.d - 1) := by rw [P'.skein]; ring
      _ = γ * P.eta * (P'.d - 1) := by rw [← ha, ← hb, Param.eta]; ring
  rw [← h2, sub_left_inj.1 (mul_left_cancel₀ (_root_.mul_ne_zero hγ hP) hd)]

/-- Some category labelled by `S` has a nondegenerate tower with the parameters `P` that is
reached by its generators. -/
def HasReference (S : Set YoungDiagram) (P : Param ℂ) : Prop :=
  ∃ (A : Type w') (_ : Ring A) (B : Set A) (𝒵 : BraidedCategorification.{0, w', v, u} ℂ B)
    (Z : YoungDiagram → 𝒵.C) (T : Tower P fun n => End (lpow (Z oneBox) n)),
    IsBoxRuleLabelling S Z ∧ T.IsNondegenerate ∧ ∀ n, Function.Surjective (T.genHom n)

/-- The value of `r` in the family of a bound. -/
def familyValue : Bool → ℕ → ℂ → ℂ
  | true => fun N q => q ^ (N - 1)
  | false => fun N q => -q ^ (2 * N + 1)

/-- A relation of a bound is, up to a common sign, that of its family. -/
theorem Bound.exists_familyValue {o : Bool} {l N : ℕ} {q r : ℂ} (h : Bound o l N q r) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ familyValue o N (s * q) = s * r := by
  cases o
  · exact ⟨1, Or.inl rfl, by rw [one_mul, one_mul]; exact h.2.symm⟩
  · rcases h.2.2 with h | ⟨hodd, h⟩
    · exact ⟨1, Or.inl rfl, by rw [one_mul, one_mul]; exact h.symm⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [h]
      simp [familyValue, (Nat.Odd.sub_odd hodd odd_one).neg_pow]

/-- A fusion triple as a member of the family of the column bound, up to a common sign. -/
theorem exists_family_triple {o o' : Bool} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) {q r γ : ℂ}
    (h : IsFusionTriple (labelSet o o' N M) q r γ) :
    ∃ q' γ' : ℂ, q' ≠ 0 ∧ q' - q'⁻¹ ≠ 0 ∧ γ' ^ 4 = 1 ∧
      IsFusionParameter (labelSet o o' N M) q' (familyValue o N q') ∧
      γ' * q' = γ * q ∧ -γ' * q'⁻¹ = -γ * q⁻¹ ∧ γ' * (familyValue o N q')⁻¹ = γ * r⁻¹ := by
  obtain ⟨hγ, hfin, hq1, hq1', -, hp⟩ := h
  have hq0 : q ≠ 0 := fun h0 => by
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    rw [h0, zero_pow hn.ne'] at hn1
    exact zero_ne_one hn1
  have heta : q - q⁻¹ ≠ 0 := fun e => by
    have e2 : q ^ 2 = 1 := by
      rw [sub_eq_zero] at e
      rw [sq]
      nth_rw 2 [e]
      exact mul_inv_cancel₀ hq0
    rcases sq_eq_one_iff.1 e2 with h | h
    exacts [hq1 h, hq1' h]
  have hγ4 : γ ^ 4 = 1 := by rcases hγ with rfl | rfl <;> simp
  have hp' : IsFusionParameter (labelSet o o' N M) q r :=
    hp.elim id fun h => by simpa only [neg_neg] using isFusionParameter_neg_neg h
  obtain ⟨l, -, hb, -⟩ := exists_bounds_of_isFusionParameter hN hM hp'
  obtain ⟨s, hs, hr⟩ := hb.exists_familyValue
  refine ⟨s * q, s * γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> simpa using hq0
  · rcases hs with rfl | rfl
    · simpa using heta
    · rw [mul_inv, inv_neg, inv_one, ← mul_sub]
      exact mul_ne_zero (by norm_num) heta
  · rw [mul_pow, hγ4, mul_one]
    rcases hs with rfl | rfl <;> norm_num
  · rw [hr]
    rcases hs with rfl | rfl
    · rwa [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul]
      exact isFusionParameter_neg_neg hp'
  · rcases hs with rfl | rfl <;> simp
  · rcases hs with rfl | rfl <;> simp
  · rw [hr]
    rcases hs with rfl | rfl <;> simp

variable {A : Type w} [Ring A] {B : Set A} {S : Set YoungDiagram}

/-- Two labelled categorifications with the eigenvalues of the parameters `P`, `q ≠ ±1`, are
equivalent if a reference category for `P` exists. -/
theorem exists_equivalence_of_eigenvalues (hS : IsConnectedBelow S) {P : Param ℂ}
    (hP : P.eta ≠ 0) {γ : ℂ} (hγ : γ ^ 4 = 1) (href : HasReference.{w', v, u} S P)
    (hloop : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling S X → ∃ (P' : Param ℂ) (γ' : ℂ), γ' ^ 4 = 1 ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ' * P'.q) (-γ' * (P'.q : ℂ)⁻¹)
          (γ' * (P'.r : ℂ)⁻¹) ∧
        IsSelfDualityScalar ℂ (X oneBox) (γ' ^ 2 * P'.d))
    (htower : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling S X →
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * P.q) (-γ * (P.q : ℂ)⁻¹)
        (γ * (P.r : ℂ)⁻¹) →
      IsSelfDualityScalar ℂ (X oneBox) (γ ^ 2 * P.d) →
      ∃ (p : ExactPairing (X oneBox) (X oneBox))
        (T : Tower P fun n => End (lpow (X oneBox) n)), T.IsPowerTower p γ ∧
          Function.Bijective (algebraMap ℂ (End (lpow (X oneBox) 0))) ∧
          ∀ n (x : End (lpow (X oneBox) n)), (∀ y, T.trace n (x * y) = 0) → x = 0)
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    {X' : YoungDiagram → 𝒞'.C} (hX : IsBoxRuleLabelling S X) (hX' : IsBoxRuleLabelling S X')
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * P.q) (-γ * (P.q : ℂ)⁻¹)
      (γ * (P.r : ℂ)⁻¹))
    (he' : HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) (γ * P.q) (-γ * (P.q : ℂ)⁻¹)
      (γ * (P.r : ℂ)⁻¹)) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
      IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ X' oneBox) := by
  have hγ0 : γ ≠ 0 := fun h => by simp [h] at hγ
  have loop : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling S X →
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * P.q) (-γ * (P.q : ℂ)⁻¹)
        (γ * (P.r : ℂ)⁻¹) →
      IsSelfDualityScalar ℂ (X oneBox) (γ ^ 2 * P.d) := fun 𝒞 X hX he => by
    obtain ⟨P', γ', -, he₁, hd⟩ := hloop 𝒞 X hX
    obtain ⟨ea, eb, ec⟩ := he.unique he₁
    rwa [Param.loop_eq_of_eigenvalues hγ0 hP ea eb ec] at hd
  obtain ⟨p, T, hT, hbot, hright⟩ := htower 𝒞 X hX he (loop 𝒞 X hX he)
  obtain ⟨p', T', hT', hbot', hright'⟩ := htower 𝒞' X' hX' he' (loop 𝒞' X' hX' he')
  obtain ⟨A₀, _, B₀, 𝒵, Z, T₀, hZ, h₀, hgen⟩ := href
  have : ∀ Y W : 𝒵.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒵.isTensor.finite_hom
  have := 𝒞.isTensor.toIsMultitensor
  have := 𝒞'.isTensor.toIsMultitensor
  exact Tower.exists_equivalence_of_reference hS hX hX' hZ hγ0 hT hT' hbot hright hbot' hright'
    T₀ h₀ hgen

/-- A category labelled by a set with all diagrams of two and of three boxes has parameters: the
eigenvalues and the self-duality scalar of its one-box object. -/
theorem exists_loop_of_labelling (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ S)
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C)
    (hX : IsBoxRuleLabelling S X) : ∃ (P' : Param ℂ) (γ' : ℂ), γ' ^ 4 = 1 ∧
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ' * P'.q) (-γ' * (P'.q : ℂ)⁻¹)
        (γ' * (P'.r : ℂ)⁻¹) ∧
      IsSelfDualityScalar ℂ (X oneBox) (γ' ^ 2 * P'.d) := by
  have := 𝒞.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒞.C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ 𝒞.C := IsMultitensor.monoidalLinear
  obtain ⟨P', γ', p, T, h4, -, -, -, -, he, hd⟩ := exists_parameters (k := ℂ) hX h₂ h₁₁
    (Or.inr (Or.inr ⟨h3 _ (by decide), h3 _ (by decide), h3 _ (by decide)⟩))
  exact ⟨P', γ', h4, he, hd⟩

/-- **Uniqueness for the fusion triples of a label set**, from reference categories for the
family of its column bound. -/
theorem fusion_equivalence {o o' : Bool} {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) (hS : IsConnectedBelow S)
    (hsub : labelSet o o' N M ⊆ S)
    (href : ∀ q : ℂ, IsFusionParameter (labelSet o o' N M) q (familyValue o N q) →
      ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue o N q ∧
        HasReference.{w', v, u} S P)
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    {X' : YoungDiagram → 𝒞'.C} (hX : IsBoxRuleLabelling S X) (hX' : IsBoxRuleLabelling S X')
    {q r γ : ℂ} (h : IsFusionTriple (labelSet o o' N M) q r γ)
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (he' : HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
      IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ X' oneBox) := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  replace h₂ := hsub h₂
  replace h₁₁ := hsub h₁₁
  replace h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ S := fun μ hμ => hsub (h3 μ hμ)
  obtain ⟨q', γ', -, heta, hγ', hp, ea, eb, ec⟩ := exists_family_triple hN hM h
  obtain ⟨P, rfl, hr, hR⟩ := href q' hp
  rw [← ea, ← eb, ← ec, ← hr] at he he'
  refine exists_equivalence_of_eigenvalues hS heta hγ' hR (exists_loop_of_labelling h₂ h₁₁ h3)
    (fun 𝒟 Y hY he hd => ?_) 𝒞 𝒞' hX hX' he he'
  have := 𝒟.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒟.C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ 𝒟.C := IsMultitensor.monoidalLinear
  refine exists_powerTower_of_eigenvalues (hY.hasThreeSummandSquare ℂ h₂ h₁₁) P hγ' (fun e => ?_)
    he hd
  refine hY.eigenvalue_ne ℂ h₂ h₁₁
    (.inr (.inr ⟨h3 _ (by decide), h3 _ (by decide), h3 _ (by decide)⟩)) he ?_
  have := P.q.ne_zero
  field_simp
  linear_combination e * γ'

end TubaWenzl
