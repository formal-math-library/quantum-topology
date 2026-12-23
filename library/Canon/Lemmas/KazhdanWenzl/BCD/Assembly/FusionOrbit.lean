/-
Tensor equivalences between the categories of a fusion label set with related eigenvalues.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionClassified
import Canon.Lemmas.KazhdanWenzl.BCD.RootOfUnityBounds
import Canon.Lemmas.StatementNotions.TubaWenzl.MonoidalGeneric

/-!
# Tensor equivalence for fusion parameters

Two categories with one fusion label set are tensor equivalent when the eigenvalues of their
braidings agree up to a common sign, a common inversion and an exchange of the first two.

* `TubaWenzl.isFusionParameter_inv`: parameter pairs are kept when `q` and `r` are inverted.
* `TubaWenzl.eq_of_isFusionParameter_neg_inv`: if `(q, r)` and `(q, -r⁻¹)` are parameter pairs of
  one label set, its two bounds are equal.
* `TubaWenzl.isTensorEquivalent_of_sameOrbit`: the tensor equivalence.
-/

open CategoryTheory MonoidalCategory TensorCat StatementNotions

namespace TubaWenzl

universe w' w v u

section Parameters

variable {S : Set YoungDiagram} {o o' : Bool} {N M : ℕ} {q r q' r' γ γ' : ℂ}

/-- A relation of either kind is kept when `q` and `r` are inverted. -/
theorem Bound.inv {l : ℕ} (h : Bound o l N q r) : Bound o l N q⁻¹ r⁻¹ := by
  cases o
  · exact ⟨h.1, by rw [h.2, inv_neg, inv_pow]⟩
  · exact ⟨h.1, h.2.1, h.2.2.imp (fun e => by rw [e, inv_pow])
      (.imp_right fun e => by rw [e, inv_neg, inv_pow])⟩

/-- Parameter pairs are kept when `q` and `r` are inverted. -/
theorem isFusionParameter_inv (h : IsFusionParameter S q r) : IsFusionParameter S q⁻¹ r⁻¹ := by
  obtain ⟨l, N, M, o, o', hl, hd, hS, h₁, h₂⟩ := isFusionParameter_iff.1 h
  refine isFusionParameter_iff.2 ⟨l, N, M, o, o', by rw [inv_pow]; exact hl.inv, ?_, hS, h₁.inv, ?_⟩
  · rwa [inv_inv, inv_inv, ← neg_sub r, ← neg_sub q, neg_div_neg_eq]
  · simpa only [inv_neg] using h₂.inv

/-- If `(q, r)` and `(q, -r⁻¹)` are parameter pairs of one label set with bounds at least `3`, its
two bounds are equal and of the same kind. -/
theorem eq_of_isFusionParameter_neg_inv (hN : 3 ≤ N) (hM : 3 ≤ M)
    (h : IsFusionParameter (labelSet o o' N M) q r)
    (h' : IsFusionParameter (labelSet o o' N M) q (-r⁻¹)) : o = o' ∧ N = M := by
  obtain ⟨l, hl, -, hb⟩ := exists_bounds_of_isFusionParameter hN hM h
  obtain ⟨l', hl', hc, -⟩ := exists_bounds_of_isFusionParameter hN hM h'
  obtain rfl := hl'.unique hl
  exact bound_unique hl hc hb

/-- If the eigenvalues of two triples agree up to sign after an exchange of the first two, the
parameters are `q' = -q⁻¹` and `r' = r` up to a common sign. -/
theorem eq_of_eigenvalues_swap {ε : ℂ} (hγ' : γ' ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h₁ : γ' * q' = ε * (-γ * q⁻¹)) (h₂ : -γ' * q'⁻¹ = ε * (γ * q))
    (h₃ : γ' * r'⁻¹ = ε * (γ * r⁻¹)) :
    q' = -q⁻¹ ∧ r' = r ∨ q' = q⁻¹ ∧ r' = -r := by
  have hsq : (ε * γ / γ') ^ 2 = 1 := by
    have h : γ' * q' * (-γ' * q'⁻¹) = ε * (-γ * q⁻¹) * (ε * (γ * q)) := by rw [h₁, h₂]
    field_simp at h ⊢
    linear_combination h
  have e₁ : q' = -(ε * γ / γ') * q⁻¹ := by
    field_simp at h₁ ⊢
    linear_combination h₁
  have e₃ : r'⁻¹ = ε * γ / γ' * r⁻¹ := by
    rw [div_mul_eq_mul_div, eq_div_iff hγ']
    linear_combination h₃
  rcases sq_eq_one_iff.1 hsq with h | h <;> rw [h] at e₁ e₃
  · exact Or.inl ⟨by rw [e₁, neg_one_mul], inv_injective (by rw [e₃, one_mul])⟩
  · exact Or.inr ⟨by rw [e₁, neg_neg, one_mul], inv_injective (by rw [e₃, neg_one_mul, inv_neg])⟩

/-- If the eigenvalues of two fusion triples of one label set agree up to a common sign and a common
inversion after an exchange of the first two, then `(q, -r⁻¹)` is a parameter pair as well. -/
theorem isFusionParameter_neg_inv_of_sameOrbit (h : IsFusionTriple S q r γ)
    (h' : IsFusionTriple S q' r' γ')
    (horb : SameOrbit (-γ * q⁻¹) (γ * q) (γ * r⁻¹) (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹)) :
    IsFusionParameter S q (-r⁻¹) := by
  have hγ' : γ' ≠ 0 := by
    rcases h'.1 with rfl | rfl
    exacts [one_ne_zero, Complex.I_ne_zero]
  have hq : q ≠ 0 := h.2.1.isUnit.ne_zero
  have hq' : q' ≠ 0 := h'.2.1.isUnit.ne_zero
  have hp : IsFusionParameter S q' r' := h'.2.2.2.2.2.elim id fun h => by
    simpa only [neg_neg] using isFusionParameter_neg_neg h
  have hs : ∀ {ε : ℂ}, γ' * q' = ε * (-γ * q⁻¹) → -γ' * q'⁻¹ = ε * (γ * q) →
      γ' * r'⁻¹ = ε * (γ * r⁻¹) → IsFusionParameter S q (-r⁻¹) := fun h₁ h₂ h₃ => by
    rcases eq_of_eigenvalues_swap hγ' hq hq' h₁ h₂ h₃ with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at hp
    · simpa using isFusionParameter_neg_neg (isFusionParameter_inv hp)
    · simpa using isFusionParameter_inv hp
  have hi : ∀ {ε : ℂ}, γ' * q' = ε * (-γ * q⁻¹)⁻¹ → -γ' * q'⁻¹ = ε * (γ * q)⁻¹ →
      γ' * r'⁻¹ = ε * (γ * r⁻¹)⁻¹ → IsFusionParameter S q (-r⁻¹) := fun h₁ h₂ h₃ => by
    rw [mul_inv, inv_neg] at h₁
    rw [mul_inv] at h₂ h₃
    rcases eq_of_eigenvalues_swap hγ' (inv_ne_zero hq) hq' h₁ h₂ h₃ with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rw [e, e', inv_inv] at hp
    · simpa using isFusionParameter_neg_neg hp
    · exact hp
  rcases horb with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact hs (ε := 1) (by rw [ha, one_mul]) (by rw [hb, one_mul]) (by rw [hc, one_mul])
  · exact hi (ε := 1) (by rw [ha, one_mul]) (by rw [hb, one_mul]) (by rw [hc, one_mul])
  · exact hs (ε := -1) (by rw [ha, neg_one_mul]) (by rw [hb, neg_one_mul])
      (by rw [hc, neg_one_mul])
  · exact hi (ε := -1) (by rw [ha, neg_one_mul]) (by rw [hb, neg_one_mul])
      (by rw [hc, neg_one_mul])

end Parameters

variable {A : Type w} [Ring A] {B : Set A} {L : Set YoungDiagram} {o o' : Bool} {N M : ℕ}

/-- Two categories labelled by `L`, with the eigenvalues of fusion triples that agree up to a common
sign, a common inversion and an exchange of the first two, are tensor equivalent. -/
theorem isTensorEquivalent_of_sameOrbit
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) (hL : IsConnectedBelow L)
    (hsub : labelSet o o' N M ⊆ L) (hT : o = o' → N = M → YoungDiagram.transpose ⁻¹' L = L)
    (href : ∀ q : ℂ, IsFusionParameter (labelSet o o' N M) q (familyValue o N q) →
      ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue o N q ∧
        HasReference.{w', v, u} L P)
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    {X' : YoungDiagram → 𝒞'.C} (hX : IsBoxRuleLabelling L X) (hX' : IsBoxRuleLabelling L X')
    {q r γ q' r' γ' : ℂ} (h : IsFusionTriple (labelSet o o' N M) q r γ)
    (h' : IsFusionTriple (labelSet o o' N M) q' r' γ')
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (he' : HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹))
    (horb : SameOrbit (γ * q) (-γ * q⁻¹) (γ * r⁻¹) (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹) ∨
      SameOrbit (-γ * q⁻¹) (γ * q) (γ * r⁻¹) (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹)) :
    IsTensorEquivalent ℂ 𝒞.C 𝒞'.C := by
  -- with equal eigenvalues
  have heq : ∀ (𝒟 : BraidedCategorification.{0, w, v, u} ℂ B) {Y : YoungDiagram → 𝒟.C} {a b c : ℂ},
      IsBoxRuleLabelling L Y → HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) a b c →
      γ' * q' = a → -γ' * q'⁻¹ = b → γ' * r'⁻¹ = c → IsTensorEquivalent ℂ 𝒟.C 𝒞'.C := by
    rintro 𝒟 Y _ _ _ hY he rfl rfl rfl
    obtain ⟨F, _, hF, -⟩ := fusion_equivalence h3 hL hsub href 𝒟 𝒞' hY hX' h' he he'
    exact isTensorEquivalent_of_isBraidedEquivalence F hF
  -- without the exchange
  have key : ∀ {X : YoungDiagram → 𝒞.C} {a b c : ℂ}, IsBoxRuleLabelling L X →
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c →
      SameOrbit a b c (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹) → IsTensorEquivalent ℂ 𝒞.C 𝒞'.C := by
    intro X a b c hX he horb
    rcases horb with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact heq 𝒞 hX he ha hb hc
    · exact 𝒞.isTensorEquivalent_reverse.trans
        (heq 𝒞.reverse hX (𝒞.hasEigenvalues_reverse he) ha hb hc)
    · obtain ⟨δ, hδ⟩ := 𝒞.exists_grading hX hL
      exact (𝒞.isTensorEquivalent_negate δ).trans
        (heq (𝒞.negate δ) hX (𝒞.hasEigenvalues_negate δ hδ he) ha hb hc)
    · obtain ⟨δ, hδ⟩ := 𝒞.reverse.exists_grading (X := X) hX hL
      exact (𝒞.isTensorEquivalent_reverse.trans (𝒞.reverse.isTensorEquivalent_negate δ)).trans
        (heq (𝒞.reverse.negate δ) hX
          (𝒞.reverse.hasEigenvalues_negate δ hδ (𝒞.hasEigenvalues_reverse he)) ha hb hc)
  rcases horb with horb | horb
  · exact key hX he horb
  -- with the exchange the bounds are equal, and the labelling can be transposed
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨ho, hNM⟩ := eq_of_isFusionParameter_neg_inv hN hM
    (h.2.2.2.2.2.elim id fun h => by simpa only [neg_neg] using isFusionParameter_neg_neg h)
    (isFusionParameter_neg_inv_of_sameOrbit h h' horb)
  have hX₂ := hX.transpose
  rw [hT ho hNM] at hX₂
  refine key hX₂ ?_ horb
  rw [oneBox_transpose, twoRow_transpose, twoCol_transpose]
  exact hasEigenvalues_swap he

/-- The fusion label sets with equal bounds are closed under transposition. -/
theorem transpose_preimage_labelSet (h : o = o') (h' : N = M) :
    YoungDiagram.transpose ⁻¹' labelSet o o' N M = labelSet o o' N M := by
  subst h h'
  exact Set.ext (transpose_mem_labelSet_iff o o N N)

end TubaWenzl
