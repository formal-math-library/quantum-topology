/-
The classification for the representation ring of an orthogonal or a symplectic group, from the
parameters, the models and the uniqueness of labelled categories.
-/
import Canon.KazhdanWenzl.SelfDualityScalar
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.AllowedTriples
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.BoxParity
import Canon.TensorCat.BraidedEquivalence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The classification of the categories of a classical group, assembled

Let `S` be a down-closed set of Young diagrams and `ε`, `n` a sign and an exponent, so that the
family is `r = ε q ^ n`, `d = 1 + ε [n]`. Suppose that every category labelled by `S` has the
eigenvalues of the family, that labelled categories with one triple of the family are equivalent,
and that every good parameter has a labelled categorification with the marks.

* `TubaWenzl.classical_classification`: then the three clauses of the classification hold.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl

universe w v u

variable {A : Type w} [Ring A] {B : Set A}

/-- `q` is `1`, `-1` or not a root of unity. -/
abbrev IsClassicalValue (q : ℂ) : Prop :=
  q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder q

/-- The eigenvalues and the loop value of a member of the family `r = ε q ^ n`. -/
def HasFamilyData {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] (ε : ℂ) (n : ℕ) (X : YoungDiagram → C) (q : ℂˣ) (γ : ℂ) : Prop :=
  HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * (q : ℂ)⁻¹)
      (γ * (ε * (q : ℂ) ^ n)⁻¹) ∧
    IsSelfDualityScalar ℂ (X oneBox) (γ ^ 2 * (1 + ε * qInt q n))

variable {S : Set YoungDiagram} {x : A × A × A} {ε : ℂ} {n : ℕ}

/-- **The three clauses of the classification for one classical ring.** The side condition on
coincident eigenvalues is not needed: the eigenvalues fix the loop value. -/
theorem classical_classification (hε : ε ≠ 0) (hS : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S)
    (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (hexist : ∀ q : ℂˣ, IsClassicalValue (q : ℂ) →
      ∃ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
        IsBoxRuleLabelling S X ∧
        (𝒞.iso.1 x.1 = GrothendieckRing.mk (X oneBox) ∧
          𝒞.iso.1 x.2.1 = GrothendieckRing.mk (X twoRow) ∧
          𝒞.iso.1 x.2.2 = GrothendieckRing.mk (X twoCol)) ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (q : ℂ) (-(q : ℂ)⁻¹)
          (ε * (q : ℂ) ^ n)⁻¹)
    (hparam : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling S X →
      ∃ (q : ℂˣ) (γ : ℂ), IsClassicalValue (q : ℂ) ∧ γ ^ 4 = 1 ∧ HasFamilyData ε n X q γ)
    (hequiv : ∀ (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C)
      (X' : YoungDiagram → 𝒞'.C), IsBoxRuleLabelling S X → IsBoxRuleLabelling S X' →
      ∀ (q : ℂˣ) (γ : ℂ), IsClassicalValue (q : ℂ) → γ ^ 4 = 1 →
      HasFamilyData ε n X q γ → HasFamilyData ε n X' q γ →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
        IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ X' oneBox)) :
    (∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      ∃ q r γ : ℂ, (q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ IsClassicalValue q ∧
          (r = ε * q ^ n ∨ Even n ∧ r = -(ε * q ^ n))) ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
    (∀ q r γ : ℂ, (q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ IsClassicalValue q ∧
          (r = ε * q ^ n ∨ Even n ∧ r = -(ε * q ^ n))) →
      ∃ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
        (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
          𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
    ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
      (𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁') →
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  obtain ⟨𝒞₀, X₀, h₀, hx₀, -⟩ := hexist 1 (Or.inl Units.val_one)
  have lab := fun (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {Y Y₂ Y₁₁ : 𝒞.C}
      (hY : 𝒞.iso.1 x.1 = GrothendieckRing.mk Y ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk Y₁₁) =>
    𝒞₀.exists_labelling_marks 𝒞 h₀ h₂ h₁₁ hx₀ hY
  refine ⟨fun 𝒞 X X₂ X₁₁ hm => ?_, fun q r γ ⟨hq0, _, hγ, hq, hr⟩ => ?_,
    fun 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c hm hm' he he' => ?_⟩
  · obtain ⟨Y, hY, ⟨e⟩, ⟨e₂⟩, ⟨e₁₁⟩⟩ := lab 𝒞 hm
    obtain ⟨q, γ, hq, hγ, heig, -⟩ := hparam 𝒞 Y hY
    obtain ⟨q', r', γ', hok, h1, h2, h3⟩ := exists_allowed_triple n hε hq hγ
    exact ⟨q', r', γ', hok, by rw [h1, h2, h3]; exact heig.of_iso e e₂ e₁₁⟩
  · have hγ0 : γ ≠ 0 := by rcases hγ with rfl | rfl <;> simp
    have hγ4 : γ ^ 4 = 1 := by rcases hγ with rfl | rfl <;> simp
    obtain ⟨s, hs, hval, hrs⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ IsClassicalValue (s * q) ∧
        r = s * (ε * (s * q) ^ n) := by
      rcases hr with h | ⟨hev, h⟩
      · exact ⟨1, Or.inl rfl, by rwa [one_mul], by rw [one_mul, one_mul]; exact h⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact neg_one_or_not_isOfFinOrder hq,
          by rw [neg_one_mul, neg_one_mul, hev.neg_pow]; exact h⟩
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨𝒞, X, hX, hmk, heig⟩ := hexist (Units.mk0 (s * q) (mul_ne_zero hs0 hq0)) hval
    rw [Units.val_mk0] at heig
    have hξ : Units.mk0 (s * γ) (mul_ne_zero hs0 hγ0) ^ 4 = (1 : ℂˣ) := Units.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, mul_pow, hγ4, mul_one, Units.val_one]
      rcases hs with rfl | rfl <;> norm_num
    obtain ⟨𝒟, Φ, h1, -, hmarks, hmove⟩ := 𝒞.exists_moved hX (.of_le hS) (RingEquiv.refl ℂ) hξ
    refine ⟨𝒟, Φ (X oneBox), Φ (X twoRow), Φ (X twoCol),
      ⟨hmarks _ _ hmk.1, hmarks _ _ hmk.2.1, hmarks _ _ hmk.2.2⟩, ?_, ?_, ?_⟩
    · obtain ⟨hn, ha⟩ := hmove _ _ heig.1
      refine ⟨hn, ?_⟩
      rw [ha, Units.val_mk0, RingEquiv.symm_refl, RingEquiv.refl_apply]
      congr 1
      linear_combination (γ * q) * hs2
    · obtain ⟨hn, ha⟩ := hmove _ _ heig.2.1
      refine ⟨hn, ?_⟩
      rw [ha, Units.val_mk0, RingEquiv.symm_refl, RingEquiv.refl_apply]
      congr 1
      rw [mul_inv]
      linear_combination (-γ * q⁻¹) * mul_inv_cancel₀ hs0
    · have h3 : ∀ Z, Φ (𝟙_ 𝒞.C) = Z → Nontrivial (Z ⟶ Φ (X oneBox) ⊗ Φ (X oneBox)) ∧
          rSymbol ℂ (Φ (X oneBox)) (Φ (X oneBox)) Z =
            (s * γ * (ε * (s * q) ^ n)⁻¹) • LinearMap.id := by
        rintro Z rfl
        obtain ⟨hn, ha⟩ := hmove _ _ heig.2.2
        exact ⟨hn, by rw [ha, Units.val_mk0, RingEquiv.symm_refl, RingEquiv.refl_apply]⟩
      obtain ⟨hn, ha⟩ := h3 _ h1
      refine ⟨hn, ?_⟩
      rw [ha, hrs]
      congr 1
      rcases hs with rfl | rfl <;> simp
  · obtain ⟨Y, hY, ⟨e⟩, ⟨e₂⟩, ⟨e₁₁⟩⟩ := lab 𝒞 hm
    obtain ⟨Y', hY', ⟨e'⟩, ⟨e₂'⟩, ⟨e₁₁'⟩⟩ := lab 𝒞' hm'
    obtain ⟨q, γ, hq, hγ, heig, hd⟩ := hparam 𝒞 Y hY
    obtain ⟨q', γ', -, hγ', heig', hd'⟩ := hparam 𝒞' Y' hY'
    obtain ⟨ea, eb, ec⟩ := (heig.of_iso e e₂ e₁₁).unique he
    obtain ⟨ea', eb', ec'⟩ := (heig'.of_iso e' e₂' e₁₁').unique he'
    have hγ0 : γ ≠ 0 := fun h => by simp [h] at hγ
    rw [loop_eq_of_eigenvalues_eq n hε hγ0 (ea.trans ea'.symm) (eb.trans eb'.symm)
      (ec.trans ec'.symm)] at hd'
    obtain ⟨F, hF, hE, ⟨i⟩⟩ := hequiv 𝒞 𝒞' Y Y' hY hY' q γ hq hγ ⟨heig, hd⟩
      ⟨by rw [ea, eb, ec]; exact he'.of_iso e'.symm e₂'.symm e₁₁'.symm, hd'⟩
    exact ⟨F, hF, hE, ⟨F.mapIso e.symm ≪≫ i ≪≫ e'⟩⟩

end TubaWenzl
