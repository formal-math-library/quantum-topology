/-
The double braidings on the objects of the diagrams of three boxes.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.SquareComponents
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.StepValues

/-!
# The double braidings on the diagrams of three boxes

Let the simple objects of a semisimple braided tensor category be labelled under the one-box rule,
and let the braiding of the object of one box have the eigenvalues `a`, `b` and `c` on the unit
object.

* `TubaWenzl.comp_monodromy_eq_of_not_adjacent`: on `[3]` the double braiding of `[2]` and one box
  is `a ^ 4`, and similarly for columns.
* `TubaWenzl.comp_monodromy_hookThree`: on `[2, 1]` it is `-(a * b ^ 3)`.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory TensorCat KazhdanWenzl KazhdanWenzl.SelfDual

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsTensor k C] [IsSemisimple C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {S : Set YoungDiagram} {X : YoungDiagram → C}
  {a b c : k}

/-- The double braiding of the object of a diagram `α` of two boxes with that of one box on the
object of a diagram that is not one box away from the other diagram of two boxes. -/
theorem comp_monodromy_eq_of_not_adjacent (h : IsBoxRuleLabelling S X) {α β ν : YoungDiagram}
    (hα : α ∈ S) (hβ : β ∈ S) (hν : ν ∈ S)
    (hs : HasThreeSummandSquare (X oneBox) (X α) (X β))
    (he : HasEigenvalues (X oneBox) (X α) (X β) a b c) (hνβ : ¬Adjacent β ν) (hν1 : ν ≠ oneBox)
    (f : X ν ⟶ X α ⊗ X oneBox) : f ≫ monodromy (X α) (X oneBox) = a ^ 4 • f := by
  obtain ⟨n, hn⟩ := exists_forall_comp_monodromy_eq (k := k) h hα (Iso.refl _) hν
  obtain ⟨p, -, -, -, hp, -⟩ := hs.exists_eigenRetracts he
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hne : f ≫ p.i ▷ X oneBox ≠ 0 := fun h0 => hf (by
    rw [← Category.comp_id f, ← id_whiskerRight, ← p.retract, comp_whiskerRight, reassoc_of% h0,
      Limits.zero_comp])
  obtain ⟨s, g, hs', e⟩ := hs.exists_eq_comp he (V := X oneBox) (fun g => by
    rw [← cancel_mono (β_ _ _).hom, (IsBoxRuleLabelling.hom_box_eq_zero k h hβ hν hνβ).1 (g ≫ _),
      Limits.zero_comp]) (IsBoxRuleLabelling.hom_eq_zero k h hν h.2.1 hν1) (f ≫ p.i ▷ X oneBox)
  have hn' := monodromy_eq_of_comp_braiding (m := a ^ 2) (z := a) (by
    rw [monodromy, ← Category.assoc, hp, Linear.smul_comp, hp, smul_smul, sq]) (hn f) hne (by
    rw [e]
    simp only [lastTwo, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, hs']
    simp)
  rw [hn f, hn']
  congr 1
  ring

/-- The double braiding of the object of `[2]` with that of one box on the object of `[2, 1]`. -/
theorem comp_monodromy_hookThree (h : IsBoxRuleLabelling S X) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (h₂₁ : hookThree ∈ S) [ExactPairing (X oneBox) (X oneBox)] {δ : k}
    (hX : CrossingData (X oneBox) a b c δ)
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c) (hac : a ^ 2 ≠ c ^ 2)
    (hbc : b ^ 2 ≠ c ^ 2) (hc : c ^ 2 ≠ -(a * b)) (f : X hookThree ⟶ X twoRow ⊗ X oneBox) :
    f ≫ monodromy (X twoRow) (X oneBox) = (-(a * b ^ 3)) • f := by
  obtain ⟨p, q, -, -, -, hp, -, -⟩ :=
    (IsBoxRuleLabelling.hasThreeSummandSquare k h h₂ h₁₁).exists_eigenRetracts he
  have hq : q.i ≫ (β_ _ _).hom = b • q.i := LinearMap.congr_fun he.2.1.2 q.i
  obtain ⟨s, w, hs, hsi, hsr⟩ := exists_stepValues (k := k) h h₂ (Iso.refl (X twoRow))
  have hrow := YoungDiagram.oneBox_row_two_iff
  let ν₁ : BoxNbr S twoRow := ⟨oneBox, h.2.1, (hrow _).2 (Or.inr (Or.inr rfl))⟩
  let ν₂ : BoxNbr S twoRow := ⟨hookThree, h₂₁, (hrow _).2 (Or.inr (Or.inl rfl))⟩
  have hne : ∀ {μ : YoungDiagram} {Z : C} (_ : μ ∈ S) (t : Retract (X μ) Z), t.i ≠ 0 ∧ t.r ≠ 0 :=
    fun {μ Z} hμ t => by
      have := h.2.2.2.1 μ hμ
      exact ⟨fun h0 => id_nonzero (X μ) (by rw [← t.retract, h0, Limits.zero_comp]),
        fun h0 => id_nonzero (X μ) (by rw [← t.retract, h0, Limits.comp_zero])⟩
  -- the value on the object of one box
  have hval : ∀ (ν : BoxNbr S twoRow) (g : X ν.1 ⟶ X twoRow ⊗ X oneBox),
      g ≫ monodromy (X twoRow) (X oneBox) = w ν • g := fun ν g => by
    obtain ⟨n, hn⟩ := exists_forall_comp_monodromy_eq (k := k) h h₂ (Iso.refl _) ν.2.1
    rw [hn g, smul_left_injective k (hne ν.2.1 (s ν)).1 ((hn _).symm.trans (hsi ν))]
  have hw₁ : a ^ 2 * w ν₁ = c ^ 2 := by
    have e := monodromy_back hX (V := X oneBox) (p := p.r) (m := a ^ 2) (by
      rw [monodromy, Category.assoc, hp, Linear.comp_smul, hp, smul_smul, sq])
    rw [hval ν₁, smul_smul] at e
    exact smul_left_injective k (mt eq_zero_of_coevRight_comp (hne h₂ p).2) e
  -- the value on the object of `[2, 1]`
  have hw₂ : -(a * b * b ^ 2) = w ν₂ := by
    have hj : q.i ≫ (s ν₁).i ▷ X oneBox ≠ 0 := fun h0 => (hne h₁₁ q).1 (by
      rw [← Category.comp_id q.i, ← id_whiskerRight, ← (s ν₁).retract, comp_whiskerRight,
        reassoc_of% h0, Limits.zero_comp])
    rcases monodromy_step hX (hsi ν₁) (n := b ^ 2) (by
      rw [monodromy, ← Category.assoc, hq, Linear.smul_comp, hq, smul_smul, sq]) hj
      (IsBoxRuleLabelling.hom_eq_zero k h h₁₁ h₂ (YoungDiagram.ne_of_cells_ne (by decide)))
      with e1 | e1 | ⟨f', hf0, hf1⟩
    · exact absurd (e1.trans hw₁) hbc
    · have hb : b ^ 2 ≠ 0 := pow_ne_zero 2 (right_ne_zero_of_mul hX.mul_ne_zero)
      have hw : w ν₁ = 1 := mul_left_cancel₀ hb (by rw [← e1, mul_one])
      exact absurd (by rw [← hw₁, hw, mul_one]) hac
    · have hs' : ∑ ν, (s ν).r ▷ X oneBox ≫ (s ν).i ▷ X oneBox =
          𝟙 ((X twoRow ⊗ X oneBox) ⊗ X oneBox) := by
        simp only [← comp_whiskerRight]
        rw [← sum_whiskerRight, hs, id_whiskerRight]
      obtain ⟨ν, hν, e1⟩ := exists_comp_ne_zero_and_eq hs' (m := w) (fun ν => by
        rw [← comp_whiskerRight, hsr, MonoidalLinear.smul_whiskerRight]) hf0 hf1
      have hadj : Adjacent ν.1 twoCol := by
        by_contra h0
        exact hν ((IsBoxRuleLabelling.hom_box_eq_zero k h ν.2.1 h₁₁ h0).1 _)
      obtain ⟨ν, hνS, hν2⟩ := ν
      rcases (hrow ν).1 hν2 with rfl | rfl | rfl
      · have h0 : Adjacent twoCol threeRow := hadj.symm
        rcases (adjacent_twoCol_iff _).1 h0 with e | e | e <;>
          exact absurd e (YoungDiagram.ne_of_cells_ne (by decide))
      · exact e1
      · refine absurd ?_ hc
        rw [← hw₁, ← e1]
        linear_combination -(a * b) * hX.mul_sq_eq_one
  rw [hval ν₂, ← hw₂]
  congr 1
  ring

end TubaWenzl
