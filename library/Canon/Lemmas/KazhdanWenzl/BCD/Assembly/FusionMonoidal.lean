/-
Tensor equivalence of the categories of a fusion label set.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionOrbit
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.RegularTriple
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.TwoLabellings

/-!
# Tensor equivalence and the eigenvalues for fusion parameters

Two braided categories with one fusion label set are tensor equivalent exactly when the eigenvalues
of their braidings agree up to a common sign, a common inversion and an exchange of the first two.

* `TubaWenzl.IsRegularTriple.isUnexceptional`: the parameters of a regular triple are
  unexceptional.
* `TubaWenzl.sameOrbit_of_isTensorEquivalent`: tensor equivalent categories have the same
  eigenvalues up to a common sign, a common inversion and an exchange of the first two.
* `TubaWenzl.fusion_monoidal`: tensor equivalence and the eigenvalues.
-/

open CategoryTheory MonoidalCategory TensorCat StatementNotions

namespace TubaWenzl

universe w' w v u

/-- The parameters of a regular triple are unexceptional. -/
theorem IsRegularTriple.isUnexceptional {l n : ℕ} {q r γ : ℂ} (h : IsRegularTriple l n q r γ) :
    IsUnexceptional q r := by
  have h1 := h.two_le
  have h2 := h.add_two_le
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, h.ne_neg_pow_three, h.mul_pow_three_ne⟩
  · exact h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt (by omega) (by omega) (h.sq_eq.symm.trans e)
  · have := h.isPrimitiveRoot.pow_inj (i := n) (j := 1) (by omega) (by omega)
      (by rw [← h.sq_eq, e, pow_one])
    omega
  · exact h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt n.succ_ne_zero (by omega)
      (by rw [pow_succ, ← h.sq_eq, e])

/-- The first two eigenvalues of a regular triple are different. -/
theorem IsRegularTriple.eigenvalue_ne {l n : ℕ} {q r γ : ℂ} (h : IsRegularTriple l n q r γ) :
    γ * q ≠ -γ * q⁻¹ := fun e => by
  have h1 := h.two_le
  have h2 := h.add_two_le
  obtain ⟨hq, -, hγ⟩ := h.ne_zero
  refine h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt two_ne_zero (by omega) ?_
  field_simp at e
  rw [e, neg_one_sq]

variable {A : Type w} [Ring A] {B : Set A} {L : Set YoungDiagram} {o o' : Bool} {N M : ℕ}

/-- The eigenvalues of tensor equivalent categories labelled by `L` agree up to a common sign, a
common inversion and an exchange of the first two. -/
theorem sameOrbit_of_isTensorEquivalent
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) (hL : IsConnectedBelow L)
    (hsub : labelSet o o' N M ⊆ L)
    (hparam : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling L X →
      ∃ q r γ : ℂ, IsFusionTriple (labelSet o o' N M) q r γ ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    {X' : YoungDiagram → 𝒞'.C} (hX : IsBoxRuleLabelling L X) (hX' : IsBoxRuleLabelling L X')
    {q r γ q' r' γ' : ℂ} (h : IsFusionTriple (labelSet o o' N M) q r γ)
    (h' : IsFusionTriple (labelSet o o' N M) q' r' γ')
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (he' : HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹))
    (hE : IsTensorEquivalent ℂ 𝒞.C 𝒞'.C) :
    SameOrbit (γ * q) (-γ * q⁻¹) (γ * r⁻¹) (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹) ∨
      SameOrbit (-γ * q⁻¹) (γ * q) (γ * r⁻¹) (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹) := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  replace h₂ := hsub h₂
  replace h₁₁ := hsub h₁₁
  obtain ⟨F, _, hF, _⟩ := hE
  have := hF.1
  have := hF.2.1
  have := hF.2.2.1
  obtain ⟨Y, hY, hFY⟩ := exists_labelling_map 𝒞 𝒞' F hX
  obtain ⟨e₁⟩ := hFY _ hX.2.1
  obtain ⟨e₂⟩ := hFY _ h₂
  obtain ⟨e₁₁⟩ := hFY _ h₁₁
  obtain ⟨q₁, r₁, γ₁, h₁, he₁⟩ := hparam 𝒞' Y hY
  have ht := h.isRegularTriple hN hM
  have ht₁ := h₁.isRegularTriple hN hM
  have := 𝒞.isTensor.toIsMultitensor
  have := 𝒞'.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒞.C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalPreadditive 𝒞'.C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ 𝒞.C := IsMultitensor.monoidalLinear
  have : MonoidalLinear ℂ 𝒞'.C := IsMultitensor.monoidalLinear
  obtain ⟨d, G, H, hI, hI'⟩ := exists_shared_invariants F (hX.hasThreeSummandSquare ℂ h₂ h₁₁)
    ht.gamma_pow ht₁.gamma_pow ht.eigenvalue_ne ht₁.eigenvalue_ne he
    (he₁.of_iso e₁.symm e₂.symm e₁₁.symm)
  have key := sameOrbit_of_invariantEquations hI hI' ht.isUnexceptional
  obtain ⟨s, hs, hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ :=
    exists_sign_of_labellings h3 hL hsub 𝒞' Y X' hY hX' q₁ r₁ γ₁ q' r' γ' h₁ h' he₁ he'
  · exact .inl (ha ▸ hb ▸ hc ▸ key.sign_mul hs)
  · exact .inr (ha ▸ hb ▸ hc ▸ key.swap.sign_mul hs)

/-- **Tensor equivalence and the eigenvalues.** -/
theorem fusion_monoidal
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) (hL : IsConnectedBelow L)
    (hsub : labelSet o o' N M ⊆ L) (hT : o = o' → N = M → YoungDiagram.transpose ⁻¹' L = L)
    (hparam : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling L X →
      ∃ q r γ : ℂ, IsFusionTriple (labelSet o o' N M) q r γ ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (href : ∀ q : ℂ, IsFusionParameter (labelSet o o' N M) q (familyValue o N q) →
      ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue o N q ∧
        HasReference.{w', v, u} L P)
    (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B) {X₀ : YoungDiagram → 𝒞₀.C} {x : A × A × A}
    (hX₀ : IsBoxRuleLabelling L X₀)
    (hx₀ : 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol))
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X X₂ X₁₁ : 𝒞.C} {X' X₂' X₁₁' : 𝒞'.C}
    {a b c a' b' c' : ℂ}
    (hm : 𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
      𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁)
    (hm' : 𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
      𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁')
    (he : HasEigenvalues X X₂ X₁₁ a b c) (he' : HasEigenvalues X' X₂' X₁₁' a' b' c') :
    IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔ SameOrbit a b c a' b' c' ∨ SameOrbit b a c a' b' c' := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  obtain ⟨Y, hY, ⟨e⟩, ⟨e₂⟩, ⟨e₁₁⟩⟩ :=
    𝒞₀.exists_labelling_marks 𝒞 hX₀ (hsub h₂) (hsub h₁₁) hx₀ hm
  obtain ⟨Y', hY', ⟨e'⟩, ⟨e₂'⟩, ⟨e₁₁'⟩⟩ :=
    𝒞₀.exists_labelling_marks 𝒞' hX₀ (hsub h₂) (hsub h₁₁) hx₀ hm'
  obtain ⟨q, r, γ, h, heig⟩ := hparam 𝒞 Y hY
  obtain ⟨q', r', γ', h', heig'⟩ := hparam 𝒞' Y' hY'
  obtain ⟨rfl, rfl, rfl⟩ := (heig.of_iso e e₂ e₁₁).unique he
  obtain ⟨rfl, rfl, rfl⟩ := (heig'.of_iso e' e₂' e₁₁').unique he'
  exact ⟨sameOrbit_of_isTensorEquivalent h3 hL hsub hparam 𝒞 𝒞' hY hY' h h' heig heig',
    isTensorEquivalent_of_sameOrbit h3 hL hsub hT href 𝒞 𝒞' hY hY' h h' heig heig'⟩

end TubaWenzl
