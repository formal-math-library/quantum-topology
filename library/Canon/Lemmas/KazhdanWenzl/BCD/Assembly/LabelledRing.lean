/-
The labels and the one-box rule determine the Grothendieck ring of a braided category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalExist
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalUnique
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedModel
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedRules
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelFamilies
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Monoidal
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ParameterUnique
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.PermissibleEven
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericClassified
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.PowerCategory
import Canon.Lemmas.StatementNotions.TubaWenzl.Relabelling
import Canon.Lemmas.TensorCat.LowRank.Grothendieck
import Canon.TensorCat.GrothendieckEquivalence

/-!
# The Grothendieck ring of a labelled category

The one-box rule gives only the products with the object of one box.  With a braiding the labels and
this rule determine all products (Tuba and Wenzl, Proposition 8.6).

* `TubaWenzl.isGrothendieckEquivalent_orthogonal_iff`,
  `TubaWenzl.isGrothendieckEquivalent_symplectic_iff`: a category has the Grothendieck ring of the
  group exactly when it is labelled by the permissible diagrams of the group.
* `TubaWenzl.isGrothendieckEquivalent_of_isBoxRuleLabelling`: two categories labelled by one set of
  diagrams of a group, of an associated fusion category or of the formal group `O(∞)` have the same
  Grothendieck ring.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl StatementNotions

namespace TubaWenzl

universe w v' u' w₂ v u

variable {A : Type w₂} [Ring A] {B : Set A} {D : Type u} [Category.{v} D] [Abelian D]
  [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] [IsSemisimple D] [IsTensor ℂ D]

/-- A category with the labels and the parameters of a labelled categorification of a ring
categorifies this ring. -/
theorem exists_ringEquiv_of_hasParameters {S : Set YoungDiagram} (hS : IsConnectedBelow S)
    (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) {P : Param ℂ} (hP : (P.q : ℂ) ^ 2 ≠ -1)
    (href : HasReference.{w, v', u'} S P) {𝒞 : BraidedCategorification.{0, w₂, v, u} ℂ B}
    {X : YoungDiagram → 𝒞.C} {Y : YoungDiagram → D} (hX : IsBoxRuleLabelling S X)
    (hY : IsBoxRuleLabelling S Y) {γ : ℂ} (hγ : γ ^ 4 = 1) (h : HasParameters X P γ)
    (h' : HasParameters Y P γ) :
    ∃ i : A ≃+* GrothendieckRing D, i '' B = GrothendieckRing.simpleClasses D := by
  have := 𝒞.isSemisimple
  have := 𝒞.isTensor
  obtain ⟨F, _, ⟨hF, _⟩, -⟩ :=
    exists_equivalence_of_hasParameters hS h₂ h₁₁ hP href hX hY hγ h h'
  have := hF.1
  obtain ⟨φ, hφ, -⟩ := exists_ringEquiv_map F
  exact ⟨𝒞.iso.1.trans φ, (Set.image_comp φ 𝒞.iso.1 B).trans ((congrArg _ 𝒞.iso.2).trans hφ)⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsSemisimple C] [IsTensor ℂ C] {X : YoungDiagram → C} {Y : YoungDiagram → D}

/-- **The ring of the formal group `O(∞)`.** Two semisimple braided tensor categories labelled by
all Young diagrams, with the one-box rule, have the same Grothendieck ring. -/
theorem isGrothendieckEquivalent_of_univ (hX : IsBoxRuleLabelling Set.univ X)
    (hY : IsBoxRuleLabelling Set.univ Y) : IsGrothendieckEquivalent C D := by
  have hC := fun (P : Param ℂ) (hP : IsGeneric P) => hP.hasPowerCategory
  obtain ⟨P, γ, hP, hγ, h'⟩ := exists_isGeneric (BraidedCategorification.self ℂ D) hY
  have hγ4 : γ ^ 4 = 1 := by rcases hγ with rfl | rfl <;> simp
  obtain ⟨𝒞, X', hX', -, h⟩ :=
    exists_marked_generic hC (BraidedCategorification.self ℂ C) hX hP hγ4
  exact exists_ringEquiv_of_hasParameters (D := D) (.of_le fun _ _ _ _ => Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _) hP.sq_ne_neg_one (hasReference_univ hC P hP) hX' hY hγ4 h h'

/-- Away from `q = ±1` a category with the eigenvalues of parameters has their loop value. -/
theorem hasParameters_of_hasEigenvalues {S : Set YoungDiagram} (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ S) (hY : IsBoxRuleLabelling S Y) {P : Param ℂ}
    (hP : P.eta ≠ 0) {γ : ℂ} (hγ : γ ≠ 0)
    (he : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (γ * P.q) (-γ * (P.q : ℂ)⁻¹)
      (γ * (P.r : ℂ)⁻¹)) : HasParameters Y P γ := by
  obtain ⟨P', γ', -, he', hd⟩ :=
    exists_loop_of_labelling h₂ h₁₁ h3 (BraidedCategorification.self ℂ D) Y hY
  obtain ⟨ea, eb, ec⟩ := he.unique he'
  rw [Param.loop_eq_of_eigenvalues hγ hP ea eb ec] at hd
  exact ⟨he, hd⟩

/-- Two categories labelled by one set of diagrams have the same Grothendieck ring if they have the
eigenvalues of fusion triples and some categories so labelled have generated towers. -/
theorem isGrothendieckEquivalent_of_isFusionTriple {o o' : Bool} {N M : ℕ} {L : Set YoungDiagram}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) (hL : IsConnectedBelow L)
    (hsub : labelSet o o' N M ⊆ L)
    (href : ∀ q : ℂ, IsFusionParameter (labelSet o o' N M) q (familyValue o N q) →
      ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue o N q ∧
        HasReference.{w, v', u'} L P)
    (hX : IsBoxRuleLabelling L X) (hY : IsBoxRuleLabelling L Y) {q₀ r₀ γ₀ q r γ : ℂ}
    (h₀ : IsFusionTriple (labelSet o o' N M) q₀ r₀ γ₀)
    (he₀ : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ₀ * q₀) (-γ₀ * q₀⁻¹) (γ₀ * r₀⁻¹))
    (h : IsFusionTriple (labelSet o o' N M) q r γ)
    (he : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) :
    IsGrothendieckEquivalent C D := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  replace h₂ := hsub h₂
  replace h₁₁ := hsub h₁₁
  obtain ⟨𝒟, Z, hZ, -, hZe⟩ := exists_fusion_moved h3 hL (BraidedCategorification.self ℂ C) hX
    twoRow twoCol h₀.1 h.1 h₀.2.2.2.2.2 h.2.2.2.2.2 he₀
  obtain ⟨q', γ', -, heta, hγ', hp, ea, eb, ec⟩ := exists_family_triple hN hM h
  obtain ⟨P, rfl, hr, hR⟩ := href q' hp
  rw [← ea, ← eb, ← ec, ← hr] at he hZe
  have hγ0 : γ' ≠ 0 := fun h => by simp [h] at hγ'
  replace h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ L := fun μ hμ => hsub (h3 μ hμ)
  refine exists_ringEquiv_of_hasParameters (D := D) hL h₂ h₁₁ (fun e => ?_) hR hZ hY hγ'
    (hasParameters_of_hasEigenvalues h₂ h₁₁ h3 hZ heta hγ0 hZe)
    (hasParameters_of_hasEigenvalues h₂ h₁₁ h3 hY heta hγ0 he)
  refine hY.eigenvalue_ne ℂ h₂ h₁₁
    (.inr (.inr ⟨h3 _ (by decide), h3 _ (by decide), h3 _ (by decide)⟩)) he ?_
  have := P.q.ne_zero
  field_simp
  linear_combination e

/-- **The rings of the symplectic and ortho-symplectic fusion categories.** -/
theorem isGrothendieckEquivalent_of_labelSet {o : Bool} {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o false N M)
    (hX : IsBoxRuleLabelling (labelSet o false N M) X)
    (hY : IsBoxRuleLabelling (labelSet o false N M) Y) : IsGrothendieckEquivalent C D := by
  obtain ⟨q₀, r₀, γ₀, h₀, he₀⟩ :=
    exists_isFusionTriple_of_labelling h3 (BraidedCategorification.self ℂ C) X hX
  obtain ⟨q, r, γ, h, he⟩ :=
    exists_isFusionTriple_of_labelling h3 (BraidedCategorification.self ℂ D) Y hY
  exact isGrothendieckEquivalent_of_isFusionTriple (C := C) (D := D) h3 (.of_le mem_labelSet_of_le)
    subset_rfl (exists_reference_fusion.{0, v, u} h3) hX hY h₀ he₀ h he

/-- **The rings of the orthogonal fusion categories.** -/
theorem isGrothendieckEquivalent_of_completedLabels {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet true true N M)
    (hX : IsBoxRuleLabelling (completedLabels N M) X)
    (hY : IsBoxRuleLabelling (completedLabels N M) Y) : IsGrothendieckEquivalent C D := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨q₀, r₀, γ₀, h₀, he₀⟩ :=
    exists_isFusionTriple_of_completedLabels h3 (BraidedCategorification.self ℂ C) X hX
  obtain ⟨q, r, γ, h, he⟩ :=
    exists_isFusionTriple_of_completedLabels h3 (BraidedCategorification.self ℂ D) Y hY
  exact isGrothendieckEquivalent_of_isFusionTriple (C := C) (D := D) h3
    (isConnectedBelow_completedLabels hN hM)
    (labelSet_true_true N M ▸ orthogonalLabels_subset_completedLabels N M)
    (exists_reference_completed.{0, v, u} (hasCompletedRules h3) h3) hX hY h₀ he₀ h he

/-- A category labelled by the diagrams of a classical group, with the data of its family at `q`,
has the ring of the group if this ring has a labelled categorification with the eigenvalues at
`q`. -/
theorem exists_ringEquiv_of_hasFamilyData {S : Set YoungDiagram} {ε : ℂ} {n : ℕ} (hε : ε ≠ 0)
    (hS : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (href : ∀ q : ℂˣ, IsClassicalValue (q : ℂ) → ∃ P : Param ℂ, P.q = q ∧
      (P.r : ℂ) = ε * (q : ℂ) ^ n ∧ P.d = 1 + ε * qInt q n ∧ HasReference.{w, v', u'} S P)
    (hparam : ∀ (𝒞 : BraidedCategorification.{0, w₂, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling S X →
      ∃ (q : ℂˣ) (γ : ℂ), IsClassicalValue (q : ℂ) ∧ γ ^ 4 = 1 ∧ HasFamilyData ε n X q γ)
    {𝒞 : BraidedCategorification.{0, w₂, v, u} ℂ B} {X : YoungDiagram → 𝒞.C}
    (hX : IsBoxRuleLabelling S X) (hY : IsBoxRuleLabelling S Y) {q : ℂˣ}
    (hq : IsClassicalValue (q : ℂ)) {γ : ℂ} (hγ : γ ^ 4 = 1)
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (q : ℂ) (-(q : ℂ)⁻¹) (ε * (q : ℂ) ^ n)⁻¹)
    (h : HasFamilyData ε n Y q γ) :
    ∃ i : A ≃+* GrothendieckRing D, i '' B = GrothendieckRing.simpleClasses D := by
  have hγ0 : γ ≠ 0 := fun h => by simp [h] at hγ
  obtain ⟨𝒟, Φ, h1, hlab, -, hmove⟩ := 𝒞.exists_moved hX (.of_le hS) (RingEquiv.refl ℂ)
    (ξ := Units.mk0 γ hγ0) (Units.ext (by simpa using hγ))
  simp only [Units.val_mk0, RingEquiv.symm_refl, RingEquiv.refl_apply] at hmove
  have h3 : ∀ Z, Φ (𝟙_ 𝒞.C) = Z → Nontrivial (Z ⟶ Φ (X oneBox) ⊗ Φ (X oneBox)) ∧
      rSymbol ℂ (Φ (X oneBox)) (Φ (X oneBox)) Z = (γ * (ε * (q : ℂ) ^ n)⁻¹) • LinearMap.id := by
    rintro Z rfl
    exact hmove _ _ he.2.2
  have he' : HasEigenvalues (Φ (X oneBox)) (Φ (X twoRow)) (Φ (X twoCol)) (γ * q) (-γ * (q : ℂ)⁻¹)
      (γ * (ε * (q : ℂ) ^ n)⁻¹) :=
    ⟨hmove _ _ he.1, neg_mul_comm γ (q : ℂ)⁻¹ ▸ hmove _ _ he.2.1, h3 _ h1⟩
  obtain ⟨q', γ', -, -, heig, hd⟩ := hparam 𝒟 _ hlab
  obtain ⟨ea, eb, ec⟩ := he'.unique heig
  rw [loop_eq_of_eigenvalues_eq n hε hγ0 ea eb ec] at hd
  obtain ⟨P, hPq, hPr, hPd, hR⟩ := href q hq
  exact exists_ringEquiv_of_hasParameters (D := D) (.of_le hS) h₂ h₁₁
    (hPq ▸ sq_ne_neg_one_of_classicalValue hq) hR hlab hY hγ
    (HasFamilyData.hasParameters ⟨he', hd⟩ hPq hPr hPd) (h.hasParameters hPq hPr hPd)

/-- **The ring of an orthogonal group.** For `3 ≤ N` a semisimple braided tensor category has the
Grothendieck ring of the group of orthogonal `N × N` matrices exactly when its simple objects are
labelled by the permissible diagrams of this group, with the one-box rule. -/
theorem isGrothendieckEquivalent_orthogonal_iff {N : ℕ} (hN : 3 ≤ N) :
    IsGrothendieckEquivalent
        (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory D ↔
      ∃ Y : YoungDiagram → D, IsBoxRuleLabelling (permissibleOrthogonal N) Y := by
  have hmk := exists_marked_orthogonal.{v, u} hN fun t =>
    isRegular_permissibleOrthogonal (by omega) _ (ParamFamily.goodParameter_cases t)
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨𝒞, X, hX, -⟩ := hmk 1 (Or.inl Units.val_one)
    obtain ⟨Y, hY, -⟩ := 𝒞.exists_labelling { C := D, iso := ⟨i, hi⟩ } hX
    exact ⟨Y, hY⟩
  · rintro ⟨Y, hY⟩
    obtain ⟨h₂, h₁₁⟩ := two_mem_permissibleOrthogonal (N := N) (by omega)
    obtain ⟨q, γ, hq, hγ, h⟩ :=
      exists_hasFamilyData_permissibleOrthogonal hN (BraidedCategorification.self ℂ D) Y hY
    obtain ⟨𝒞, X, hX, -, he⟩ := hmk q hq
    exact exists_ringEquiv_of_hasFamilyData (D := D) one_ne_zero mem_permissibleOrthogonal_of_le h₂
      h₁₁ (exists_reference_orthogonal.{0, v, u} hN)
      (exists_hasFamilyData_permissibleOrthogonal hN) hX hY hq hγ he h

/-- **The ring of a symplectic group.** For `2 ≤ N` a semisimple braided tensor category has the
Grothendieck ring of the group of symplectic `2N × 2N` matrices exactly when its simple objects are
labelled by the permissible diagrams of this group, with the one-box rule. -/
theorem isGrothendieckEquivalent_symplectic_iff {N : ℕ} (hN : 2 ≤ N) :
    IsGrothendieckEquivalent
        (FDRep.IsPolynomial (Matrix.symplecticGroup (Fin N) ℂ).subtype).FullSubcategory D ↔
      ∃ Y : YoungDiagram → D, IsBoxRuleLabelling (permissibleSymplectic N) Y := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨𝒞, X, hX, -⟩ := exists_marked_symplectic.{v, u} hN 1 (Or.inl Units.val_one)
    obtain ⟨Y, hY, -⟩ := 𝒞.exists_labelling { C := D, iso := ⟨i, hi⟩ } hX
    exact ⟨Y, hY⟩
  · rintro ⟨Y, hY⟩
    obtain ⟨h₂, h₁₁⟩ := two_mem_permissibleSymplectic hN
    obtain ⟨q, γ, hq, hγ, h⟩ :=
      exists_hasFamilyData_permissibleSymplectic hN (BraidedCategorification.self ℂ D) Y hY
    obtain ⟨𝒞, X, hX, -, he⟩ := exists_marked_symplectic.{v, u} hN q hq
    exact exists_ringEquiv_of_hasFamilyData (D := D) (neg_ne_zero.2 one_ne_zero)
      mem_permissibleSymplectic_of_le h₂ h₁₁ (exists_reference_symplectic.{0, v, u} hN)
      (exists_hasFamilyData_permissibleSymplectic hN) hX hY hq hγ he h

/-- **The labels and the one-box rule determine the Grothendieck ring** (Tuba and Wenzl,
Proposition 8.6).  Two semisimple braided tensor categories whose simple objects are labelled by all
Young diagrams, by the permissible diagrams of a group or by those of an associated fusion category,
with the one-box rule, have the same Grothendieck ring. -/
theorem isGrothendieckEquivalent_of_isBoxRuleLabelling {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {S : Set YoungDiagram}
    (hS : S = Set.univ ∨ S = permissibleOrthogonal N ∨ S = permissibleSymplectic N ∨
      S = completedLabels N M ∨ S = orthoSymplecticLabels N M ∨ S = symplecticLabels N M)
    (hX : IsBoxRuleLabelling S X) (hY : IsBoxRuleLabelling S Y) : IsGrothendieckEquivalent C D := by
  have h3 : ∀ (o o' : Bool) (μ : YoungDiagram), μ.card = 3 → μ ∈ labelSet o o' N M :=
    fun o o' μ hμ => by
      obtain ⟨h, h'⟩ := mem_orthogonalLabels_of_card_le_three hN hM hμ.le
      exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isGrothendieckEquivalent_of_univ hX hY
  · exact ((isGrothendieckEquivalent_orthogonal_iff hN).2 ⟨X, hX⟩).symm.trans
      ((isGrothendieckEquivalent_orthogonal_iff hN).2 ⟨Y, hY⟩)
  · exact ((isGrothendieckEquivalent_symplectic_iff (by omega)).2 ⟨X, hX⟩).symm.trans
      ((isGrothendieckEquivalent_symplectic_iff (by omega)).2 ⟨Y, hY⟩)
  · exact isGrothendieckEquivalent_of_completedLabels (h3 true true) hX hY
  · rw [← labelSet_true_false] at hX hY
    exact isGrothendieckEquivalent_of_labelSet (h3 true false) hX hY
  · rw [← labelSet_false_false] at hX hY
    exact isGrothendieckEquivalent_of_labelSet (h3 false false) hX hY

end TubaWenzl
