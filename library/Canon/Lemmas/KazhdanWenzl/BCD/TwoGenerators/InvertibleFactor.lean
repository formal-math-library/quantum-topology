/-
Two one-box labellings of one braided category whose generators differ by an invertible object.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Monoidal
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.Parity

/-!
# Generators that differ by a factor

Let the simple objects of a semisimple braided tensor category be labelled under the one-box rule in
two ways, with the same objects of two boxes, and let the object of one box of the second labelling
be the product of that of the first with another simple object.

* `TubaWenzl.nonempty_iso_unit_of_tensor_iso`: only the unit object fixes the object of one box.
* `TubaWenzl.exists_sign_of_tensor_iso`: the factor has order two, so the eigenvalues of the two
  braidings agree up to a common sign.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat Module

universe w v u

section

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C] {S : Set YoungDiagram}
  {X : YoungDiagram → C}

variable (k) in
include k in
/-- An object whose product with the object of one box is the object of one box is the unit
object. -/
theorem nonempty_iso_unit_of_tensor_iso (h : IsBoxRuleLabelling S X) (hS : IsConnectedBelow S)
    (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) (h₂₁ : hookThree ∈ S) {T : C}
    (e : T ⊗ X oneBox ≅ X oneBox) : Nonempty (𝟙_ C ≅ T) := by
  have hsq := IsBoxRuleLabelling.hasThreeSummandSquare k h h₂ h₁₁
  obtain ⟨_⟩ := hsq.nonempty_exactPairing k
  have := hsq.simple
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have hmove : ∀ Z : C, finrank k (Z ⊗ X oneBox ⟶ T) = finrank k (Z ⟶ X oneBox) := fun Z => by
    rw [finrank_hom_tensor_right k Z (X oneBox) (X oneBox),
      (Linear.homCongr k (Iso.refl Z) e).finrank_eq]
  have hzero : ∀ ν ∈ S, ν ≠ ⊥ → finrank k (X ν ⟶ T) = 0 := fun ν hν h0 => by
    classical
    obtain ⟨ρ, hρ, hadj, hne⟩ : ∃ ρ ∈ S, Adjacent ρ ν ∧ ρ ≠ oneBox := by
      obtain ⟨ρ, hρ, hle, hc⟩ := hS ν hν fun hc => h0 (YoungDiagram.eq_bot_of_card_eq_zero hc)
      by_cases hρ1 : ρ = oneBox
      · refine ⟨hookThree, h₂₁, Or.symm ?_, YoungDiagram.ne_of_cells_ne (by decide)⟩
        rcases eq_twoRow_or_twoCol (μ := ν) (by rw [hc, hρ1]; rfl) with rfl | rfl
        · exact (YoungDiagram.oneBox_row_two_iff _).2 (Or.inr (Or.inl rfl))
        · exact (adjacent_twoCol_iff _).2 (Or.inr (Or.inl rfl))
      · exact ⟨ρ, hρ, Or.inl ⟨hle, hc⟩, hρ1⟩
    have := h.2.2.2.1 ν hν
    have h1 := sum_mul_le_finrank_hom k (S := fun _ : Unit => X ν) (fun _ _ _ => rfl)
      (X ρ ⊗ X oneBox) T
    rw [hmove, IsBoxRuleLabelling.finrank_hom_label k h hρ h.2.1, if_neg hne,
      Finset.univ_unique, Finset.sum_singleton, IsBoxRuleLabelling.finrank_hom_box k h hρ hν,
      if_pos hadj, one_mul] at h1
    exact Nat.le_zero.1 h1
  have hT : ∀ Z : C, finrank k (Z ⟶ T) = finrank k (𝟙_ C ⟶ Z) * finrank k (𝟙_ C ⟶ T) := fun Z => by
    rw [finrank_hom_eq_sum_mul k (S := fun _ : Unit => 𝟙_ C) (fun _ _ _ => rfl)
      fun U _ hU => Or.inr ?_, Finset.univ_unique, Finset.sum_singleton]
    obtain ⟨ν, ⟨hν, ⟨f⟩⟩, -⟩ := h.2.2.2.2.1 U inferInstance
    rw [(Linear.homCongr k f (Iso.refl T)).finrank_eq]
    refine hzero ν hν fun h0 => ?_
    subst h0
    exact (hU ()).false (f ≪≫ h.2.2.1.some.symm)
  have h1 : finrank k (𝟙_ C ⟶ T) = 1 := by
    have h2 := hT (X oneBox ⊗ X oneBox)
    rw [hmove, finrank_end_simple] at h2
    exact Nat.eq_one_of_mul_eq_one_left h2.symm
  have := simple_of_finrank_end_eq_one k T (by rw [hT, h1])
  have : Nontrivial (𝟙_ C ⟶ T) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨f, hf⟩ := exists_ne (0 : 𝟙_ C ⟶ T)
  have := IsLocallyFinite.hasKernels k C
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

end

variable {A : Type w} [Ring A] {B : Set A} {S S' : Set YoungDiagram}

/-- If two labellings have the same objects of two boxes and the object of one box of the second is
the product of that of the first with a labelled object, the eigenvalues agree up to a common
sign. -/
theorem exists_sign_of_tensor_iso (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    {X Y : YoungDiagram → 𝒞.C} (hX : IsBoxRuleLabelling S X) (hS : IsConnectedBelow S)
    (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) (h₂₁ : hookThree ∈ S) (hY : IsBoxRuleLabelling S' Y)
    (hS' : IsConnectedBelow S') (h₂' : twoRow ∈ S') (h₁₁' : twoCol ∈ S')
    (i : X twoRow ≅ Y twoRow) (j : X twoCol ≅ Y twoCol) {μ : YoungDiagram} (hμ : μ ∈ S)
    (e : X μ ⊗ X oneBox ≅ Y oneBox) {a b c a' b' c' : ℂ}
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c)
    (he' : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) a' b' c') :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ a' = s * a ∧ b' = s * b ∧ c' = s * c := by
  have hx := IsBoxRuleLabelling.hasThreeSummandSquare ℂ hX h₂ h₁₁
  have hy := IsBoxRuleLabelling.hasThreeSummandSquare ℂ hY h₂' h₁₁'
  obtain ⟨_⟩ := hx.nonempty_exactPairing ℂ
  obtain ⟨_⟩ := hy.nonempty_exactPairing ℂ
  have := hx.simple
  have := hy.simple
  have := hX.2.2.2.1 μ hμ
  have := IsLocallyFinite.hasKernels ℂ 𝒞.C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := 𝒞.C)
  have hfin : ∀ V W : 𝒞.C, FiniteDimensional ℂ (V ⟶ W) := IsLocallyFinite.finite_hom
  -- the product of the factor with the second object is the first
  have hsq : (GrothendieckRing.mk (Y oneBox) * GrothendieckRing.mk (Y oneBox) :
      GrothendieckRing 𝒞.C) = GrothendieckRing.mk (X oneBox) * GrothendieckRing.mk (X oneBox) := by
    rw [← GrothendieckRing.mk_tensor, ← GrothendieckRing.mk_tensor, hx.mk_sq, hy.mk_sq,
      GrothendieckRing.mk_eq_of_iso i, GrothendieckRing.mk_eq_of_iso j]
  have h0 : ∀ V : 𝒞.C, finrank ℂ (V ⟶ X μ ⊗ X oneBox) = finrank ℂ (V ⟶ Y oneBox) := fun V =>
    (Linear.homCongr ℂ (Iso.refl V) e).finrank_eq
  have h1 : finrank ℂ (X μ ⊗ Y oneBox ⟶ X μ ⊗ Y oneBox) = 1 := by
    rw [finrank_hom_tensor_right ℂ _ (Y oneBox) (Y oneBox), finrank_hom_eq_of_mk_eq ℂ _
      (Z' := (X μ ⊗ X oneBox) ⊗ X oneBox) (by
        rw [GrothendieckRing.mk_tensor, GrothendieckRing.mk_tensor, GrothendieckRing.mk_tensor,
          GrothendieckRing.mk_tensor, mul_assoc, mul_assoc, hsq]),
      ← finrank_hom_tensor_right ℂ _ (X oneBox) (X oneBox), h0, finrank_hom_symm, h0,
      finrank_end_simple]
  have h2 : finrank ℂ (X oneBox ⟶ X μ ⊗ Y oneBox) = 1 := by
    rw [← finrank_hom_tensor_right ℂ _ (Y oneBox) (Y oneBox),
      (Linear.homCongr ℂ (β_ (X oneBox) (Y oneBox)) (Iso.refl (X μ))).finrank_eq,
      finrank_hom_tensor_right ℂ _ (X oneBox) (X oneBox), h0, finrank_end_simple]
  have := simple_of_finrank_end_eq_one ℂ _ h1
  have : Nontrivial (X oneBox ⟶ X μ ⊗ Y oneBox) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨f, hf⟩ := exists_ne (0 : X oneBox ⟶ X μ ⊗ Y oneBox)
  have := isIso_of_hom_simple hf
  obtain ⟨u⟩ := nonempty_iso_unit_of_tensor_iso ℂ hX hS h₂ h₁₁ h₂₁ (T := X μ ⊗ X μ)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ (asIso f).symm)
  -- the factor occurs in an even power
  have hev : Even μ.card := by
    classical
    obtain ⟨lam, ⟨hl, ⟨f⟩⟩, -⟩ := hX.2.2.2.2.1 (Y oneBox) inferInstance
    have h3 := IsBoxRuleLabelling.finrank_hom_box ℂ hX hμ hl
    rw [h0, (Linear.homCongr ℂ f.symm (Iso.refl (Y oneBox))).finrank_eq, finrank_end_simple] at h3
    have h4 := odd_card_of_iso ℂ hX hS hY hS' hl f
    split_ifs at h3 with hadj
    rcases hadj with ⟨-, hc⟩ | ⟨-, hc⟩
    · exact Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 (hc ▸ h4))
    · exact hc ▸ h4.add_one
  obtain ⟨p⟩ := nonempty_boxPath hS μ.card ⟨μ, hμ, le_rfl, rfl⟩ rfl
  have r : Retract (X μ) _ := (boxPieri ℂ hX).retract p
  have : Simple (X oneBox ⊗ X μ) := Simple.of_iso (β_ _ _ ≪≫ e)
  obtain ⟨l, hl, hel⟩ := exists_sign_of_tensor 𝒞 u.symm hev (s := r.i)
    (fun h3 => id_nonzero (X μ) (by rw [← r.retract, h3, Limits.zero_comp])) he
  obtain ⟨e1, e2, e3⟩ := (hel.of_iso (β_ _ _ ≪≫ e) i j).unique he'
  exact ⟨l, hl, e1.symm, e2.symm, e3.symm⟩

end TubaWenzl
