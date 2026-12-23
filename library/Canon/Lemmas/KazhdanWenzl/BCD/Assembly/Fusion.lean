/-
The classification for a fusion label set, from the parameters and the uniqueness of labelled
categories.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledMarks
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Transport
import Canon.TensorCat.BraidedEquivalence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The classification of the fusion categories, assembled

Let `P` be a fusion label set with all diagrams of three boxes and `L` a set of diagrams that is
connected below and contains `P`. Suppose that every category labelled by `L` has the eigenvalues
of a fusion triple of `P`, and that labelled categories with
one such triple are equivalent.

* `TubaWenzl.fusion_classification`: then the ring of every labelled category, marked at the
  diagrams of one and two boxes, is classified by the fusion triples.
* `TubaWenzl.fusion_realised`: one labelled category realises every fusion triple.
* `TubaWenzl.finite_isFusionTriple`: the fusion triples are finite in number.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl

universe w v u

/-- The fusion triples of the set `S` of diagrams: `γ` is `1` or `i`, `q` is a root of unity
other than `1` and `-1`, `r` is a power of `q` up to sign, and `(q, r)` or `(-q, -r)` is a
parameter pair of `S`. -/
def IsFusionTriple (S : Set YoungDiagram) (q r γ : ℂ) : Prop :=
  (γ = 1 ∨ γ = Complex.I) ∧ IsOfFinOrder q ∧ q ≠ 1 ∧ q ≠ -1 ∧
    (∃ n : ℤ, r = q ^ n ∨ r = -q ^ n) ∧
      (IsFusionParameter S q r ∨ IsFusionParameter S (-q) (-r))

variable {o o' : Bool} {N M : ℕ}

/-- A label set with all diagrams of three boxes contains the two diagrams of two boxes. -/
theorem two_mem_labelSet
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) :
    twoRow ∈ labelSet o o' N M ∧ twoCol ∈ labelSet o o' N M :=
  ⟨mem_labelSet_of_le (YoungDiagram.ofRowLens [3] (by decide)) (h3 _ (by decide)) _
      (YoungDiagram.cells_subset_iff.1 (by decide)),
    mem_labelSet_of_le (YoungDiagram.ofRowLens [1, 1, 1] (by decide)) (h3 _ (by decide)) _
      (YoungDiagram.cells_subset_iff.1 (by decide))⟩

/-- The fusion triples of a label set with all diagrams of three boxes are finite in number. -/
theorem finite_isFusionTriple
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) :
    {t : ℂ × ℂ × ℂ | IsFusionTriple (labelSet o o' N M) t.1 t.2.1 t.2.2}.Finite := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  set l := exponent o N + exponent o' M with hldef
  set e := exponent o N with hedef
  let R : Set ℂ := {q | q ^ (2 * l) = 1}
  have hpos : ∀ {b : Bool} {K : ℕ}, 3 ≤ K → 0 < exponent b K := fun {b K} hK => by
    cases b <;> simp only [exponent] <;> omega
  have hl0 : 0 < 2 * l := by have := hpos (b := o) hN; omega
  have hR : R.Finite :=
    (Polynomial.nthRootsFinset (2 * l) (1 : ℂ)).finite_toSet.subset fun q hq =>
      (Polynomial.mem_nthRootsFinset hl0 (1 : ℂ)).2 hq
  refine (hR.prod (((hR.image (· ^ e)).union (hR.image fun q => -q ^ e)).prod
    ((Set.finite_singleton Complex.I).insert 1))).subset ?_
  rintro ⟨q, r, γ⟩ ⟨hγ, -, -, -, -, hp⟩
  have hp' : IsFusionParameter (labelSet o o' N M) q r :=
    hp.elim id fun h => by simpa only [neg_neg] using isFusionParameter_neg_neg h
  obtain ⟨m, hm, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM hp'
  have hlm : m = l := order_eq_exponent_add hm hb hb'
  have hq : q ∈ R := by
    show q ^ (2 * l) = 1
    rw [pow_mul, ← hlm, hm.pow_eq_one]
  refine ⟨hq, ?_, hγ⟩
  rcases hb.eq_pow.2.2.1 with h | h
  · exact Or.inl ⟨q, hq, h.symm⟩
  · exact Or.inr ⟨q, hq, h.symm⟩

variable {A : Type w} [Ring A] {B : Set A} {L : Set YoungDiagram}

/-- **The three clauses of the classification for the ring of a labelled category.** -/
theorem fusion_classification
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M)
    (hL : IsConnectedBelow L) (hsub : labelSet o o' N M ⊆ L)
    (hparam : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling L X →
      ∃ q r γ : ℂ, IsFusionTriple (labelSet o o' N M) q r γ ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (hequiv : ∀ (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C)
      (X' : YoungDiagram → 𝒞'.C), IsBoxRuleLabelling L X →
      IsBoxRuleLabelling L X' →
      ∀ q r γ : ℂ, IsFusionTriple (labelSet o o' N M) q r γ → γ * q ≠ -γ * q⁻¹ →
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) →
      HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
        IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ X' oneBox))
    (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B) {X₀ : YoungDiagram → 𝒞₀.C}
    (h₀ : IsBoxRuleLabelling L X₀) {x : A × A × A}
    (hx₀ : 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol)) :
    (∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      ∃ q r γ : ℂ, IsFusionTriple (labelSet o o' N M) q r γ ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
    (∀ q r γ : ℂ, IsFusionTriple (labelSet o o' N M) q r γ →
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
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a b c → a ≠ b →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  replace h₂ := hsub h₂
  replace h₁₁ := hsub h₁₁
  have lab := fun (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {Y Y₂ Y₁₁ : 𝒞.C}
      (hY : 𝒞.iso.1 x.1 = GrothendieckRing.mk Y ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk Y₁₁) =>
    𝒞₀.exists_labelling_marks 𝒞 h₀ h₂ h₁₁ hx₀ hY
  refine ⟨fun 𝒞 X X₂ X₁₁ hm => ?_, fun q r γ hok => ?_,
    fun 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c hm hm' he he' hab => ?_⟩
  · obtain ⟨Y, hY, ⟨e⟩, ⟨e₂⟩, ⟨e₁₁⟩⟩ := lab 𝒞 hm
    obtain ⟨q, r, γ, hok, heig⟩ := hparam 𝒞 Y hY
    exact ⟨q, r, γ, hok, heig.of_iso e e₂ e₁₁⟩
  · obtain ⟨q₀, r₀, γ₀, hok₀, heig₀⟩ := hparam 𝒞₀ X₀ h₀
    obtain ⟨𝒟, Y, -, hmarks, heig⟩ := exists_fusion_moved h3 hL 𝒞₀ h₀ twoRow twoCol hok₀.1 hok.1
      hok₀.2.2.2.2.2 hok.2.2.2.2.2 heig₀
    exact ⟨𝒟, Y oneBox, Y twoRow, Y twoCol,
      ⟨hmarks _ _ hx₀.1, hmarks _ _ hx₀.2.1, hmarks _ _ hx₀.2.2⟩, heig⟩
  · obtain ⟨Y, hY, ⟨e⟩, ⟨e₂⟩, ⟨e₁₁⟩⟩ := lab 𝒞 hm
    obtain ⟨Y', hY', ⟨e'⟩, ⟨e₂'⟩, ⟨e₁₁'⟩⟩ := lab 𝒞' hm'
    obtain ⟨q, r, γ, hok, heig⟩ := hparam 𝒞 Y hY
    obtain ⟨ea, eb, ec⟩ := (heig.of_iso e e₂ e₁₁).unique he
    obtain ⟨F, hF, hE, ⟨i⟩⟩ := hequiv 𝒞 𝒞' Y Y' hY hY' q r γ hok (by rw [ea, eb]; exact hab) heig
      (by rw [ea, eb, ec]; exact he'.of_iso e'.symm e₂'.symm e₁₁'.symm)
    exact ⟨F, hF, hE, ⟨F.mapIso e.symm ≪≫ i ≪≫ e'⟩⟩

/-- **Realisation.** One labelled category with the eigenvalues of a fusion triple gives one for
every fusion triple of the label set. -/
theorem fusion_realised
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M)
    (hL : IsConnectedBelow L)
    (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B) {X₀ : YoungDiagram → 𝒞₀.C}
    (h₀ : IsBoxRuleLabelling L X₀) {q₀ r₀ γ₀ : ℂ}
    (hok₀ : IsFusionTriple (labelSet o o' N M) q₀ r₀ γ₀)
    (heig₀ : HasEigenvalues (X₀ oneBox) (X₀ twoRow) (X₀ twoCol) (γ₀ * q₀) (-γ₀ * q₀⁻¹)
      (γ₀ * r₀⁻¹))
    {q r γ : ℂ} (hok : IsFusionTriple (labelSet o o' N M) q r γ) :
    ∃ (A' : Type w) (_ : Ring A') (B' : Set A')
      (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B') (X : YoungDiagram → 𝒞.C),
        IsBoxRuleLabelling L X ∧
          HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) := by
  obtain ⟨𝒟, Y, hY, -, heig⟩ := exists_fusion_moved h3 hL 𝒞₀ h₀ twoRow twoCol hok₀.1 hok.1
    hok₀.2.2.2.2.2 hok.2.2.2.2.2 heig₀
  exact ⟨A, _, B, 𝒟, Y, hY, heig⟩

end TubaWenzl
