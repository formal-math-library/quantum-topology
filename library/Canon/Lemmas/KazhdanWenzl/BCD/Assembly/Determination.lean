/-
From marked summands of a tensor square to the labels of the diagrams of two boxes.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedRules
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionClassified
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.TwoColumns
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.OrthogonalLabels

/-!
# Determination by the eigenvalues

* `TubaWenzl.HasThreeSummandSquare.exists_loop_of_zigzag`: the self-duality scalar, for every
  pair of morphisms satisfying one zigzag identity.
* `TubaWenzl.BraidedCategorification.IsDetermined`: categorifications with matching labels and
  the same eigenvalues on the diagrams of two boxes are equivalent.
* `TubaWenzl.BraidedCategorification.determines_of_labelling`: then so are those with marked
  simple summands of the tensor square.
* `TubaWenzl.BraidedCategorification.exists_labelling_of_classified`: for a classified ring,
  an object of the marked class is the label of one box in a labelling with this property.
* `TubaWenzl.isDetermined_fusion`: this holds for the fusion label sets.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module KazhdanWenzl
  YoungDiagram

namespace TubaWenzl

universe w v u

namespace HasThreeSummandSquare

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A decomposition as the unit and two other simple objects gives the three summands. -/
theorem of_decomposition [Abelian C] {X A B : C} [Simple X] (hA : Simple A) (hB : Simple B)
    (hAB : IsEmpty (A ≅ B)) (hA1 : IsEmpty (A ≅ 𝟙_ C)) (hB1 : IsEmpty (B ≅ 𝟙_ C))
    (e : X ⊗ X ≅ 𝟙_ C ⊞ (A ⊞ B)) : HasThreeSummandSquare X A B := by
  have hsum : ∀ S T : C, (GrothendieckRing.mk (S ⊞ T) : GrothendieckRing C) =
      GrothendieckRing.mk S + GrothendieckRing.mk T := fun S T =>
    AdditiveOnShortExact.map_biprod _ (fun _ hS => GrothendieckRing.mk_shortExact hS) S T
  refine ⟨inferInstance, hA, hB, ⟨fun e' => hA1.false e'.symm⟩, ⟨fun e' => hB1.false e'.symm⟩,
    hAB, ?_⟩
  rw [GrothendieckRing.mk_eq_of_iso e, hsum, hsum, GrothendieckRing.mk_unit, add_assoc]

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsTensor k C]
  [IsSemisimple C] [BraidedCategory C] {X A B : C}

/-- Scalars by which the braiding acts on the three summands are its eigenvalues there. -/
theorem hasEigenvalues (h : HasThreeSummandSquare X A B) {a b l : k}
    (hl : rSymbol k X X (𝟙_ C) = l • LinearMap.id) (ha : rSymbol k X X A = a • LinearMap.id)
    (hb : rSymbol k X X B = b • LinearMap.id) : HasEigenvalues X A B a b l := by
  obtain ⟨n0, n1, n2⟩ := h.finrank_hom_summands k
  exact ⟨⟨Module.nontrivial_of_finrank_eq_succ n1, ha⟩,
    ⟨Module.nontrivial_of_finrank_eq_succ n2, hb⟩, Module.nontrivial_of_finrank_eq_succ n0, hl⟩

/-- The self-duality scalar is the composite of any two morphisms with one zigzag identity. -/
theorem exists_loop_of_zigzag (h : HasThreeSummandSquare X A B) {a b l : k}
    (he : HasEigenvalues X A B a b l) :
    ∃ d : k, IsSelfDualityScalar k X d ∧ ∀ (ι : 𝟙_ C ⟶ X ⊗ X) (π : X ⊗ X ⟶ 𝟙_ C),
      (λ_ X).inv ≫ ι ▷ X ≫ (α_ X X X).hom ≫ X ◁ π ≫ (ρ_ X).hom = 𝟙 X →
        ι ≫ π = d • 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨p⟩ := h.nonempty_exactPairing k
  let := p
  obtain ⟨d, P, Q, hD, hd, -⟩ := h.exists_eigenDecomposition k he.1.2 he.2.1.2 he.2.2.2
  refine ⟨d, hd, fun ι π hz => ?_⟩
  have := h.simple
  have hU := (h.finrank_hom_summands k).1
  have hη : η_ X X ≠ 0 := fun h0 => hD.cupcap_ne (by
    rw [cupcap, h0, comp_zero])
  have hε : ε_ X X ≠ 0 := fun h0 => hD.cupcap_ne (by
    rw [cupcap, h0, zero_comp])
  obtain ⟨u, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hη).1 hU ι
  have hU' : finrank k (X ⊗ X ⟶ 𝟙_ C) = 1 := (finrank_hom_symm k _ _).trans hU
  obtain ⟨w, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hε).1 hU' π
  have huw : u * w = 1 := smul_left_injective k (id_nonzero X) (by
    simp only [one_smul]
    conv_rhs => rw [← hz]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm w u,
      ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id])
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, huw, one_smul]
  exact hd.2 p

omit [BraidedCategory C] in
include k in
/-- The summands of the square of a labelled object are the labels of two boxes. -/
theorem summands_eq_labels {S : Set YoungDiagram} {L : YoungDiagram → C}
    (hL : IsBoxRuleLabelling S L) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) (e : L oneBox ≅ X)
    (h : HasThreeSummandSquare X A B) :
    (Nonempty (A ≅ L twoRow) ∧ Nonempty (B ≅ L twoCol)) ∨
      (Nonempty (A ≅ L twoCol) ∧ Nonempty (B ≅ L twoRow)) := by
  have h' := IsBoxRuleLabelling.hasThreeSummandSquare k hL h₂ h₁₁
  obtain ⟨-, hfA, hfB⟩ := h.finrank_hom_summands k
  have := h'.simple_left
  have := h'.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have key : ∀ {T : C}, Simple T → IsEmpty (T ≅ 𝟙_ C) → finrank k (T ⟶ X ⊗ X) = 1 →
      Nonempty (T ≅ L twoRow) ∨ Nonempty (T ≅ L twoCol) := fun {T} _ hT1 hT => by
    rw [(Linear.homCongr k (Iso.refl T) (tensorIso e.symm e.symm)).finrank_eq, h'.finrank_hom k,
      finrank_hom_simple_eq_zero k hT1] at hT
    by_contra hne
    simp only [not_or, not_nonempty_iff] at hne
    rw [finrank_hom_simple_eq_zero k hne.1, finrank_hom_simple_eq_zero k hne.2] at hT
    exact zero_ne_one hT
  rcases key h.simple_left ⟨fun e' => h.unit_left.false e'.symm⟩ hfA with hA | hA <;>
    rcases key h.simple_right ⟨fun e' => h.unit_right.false e'.symm⟩ hfB with hB | hB
  · exact (h.left_right.false (hA.some ≪≫ hB.some.symm)).elim
  · exact Or.inl ⟨hA, hB⟩
  · exact Or.inr ⟨hA, hB⟩
  · exact (h.left_right.false (hA.some ≪≫ hB.some.symm)).elim

end HasThreeSummandSquare

namespace BraidedCategorification

variable {A : Type w} [Ring A] {B : Set A}

/-- Categorifications of `(A, B)` with matching labels by `S` and with the same eigenvalues on
the diagrams of two boxes are braided equivalent. -/
def IsDetermined (B : Set A) (S : Set YoungDiagram) : Prop :=
  ∀ (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C)
    (X' : YoungDiagram → 𝒞'.C), IsBoxRuleLabelling S X → IsBoxRuleLabelling S X' →
    (∀ μ ∈ S, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (X μ))) =
      GrothendieckRing.mk (X' μ)) →
    ∀ a b c : ℂ, HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c →
      HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
        IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ X' oneBox)

/-- Determination passes to the transposed labels. -/
theorem IsDetermined.transpose {S : Set YoungDiagram}
    (h : IsDetermined.{w, v, u} B (YoungDiagram.transpose ⁻¹' S)) :
    IsDetermined.{w, v, u} B S := by
  intro 𝒞 𝒞' X X' hX hX' hval a b c he he'
  have h1 := congrArg X oneBox_transpose
  have h1' := congrArg X' oneBox_transpose
  obtain ⟨F, hF, hE, ⟨i⟩⟩ := h 𝒞 𝒞' _ _ hX.transpose hX'.transpose
    (fun μ hμ => hval _ hμ) b a c
    (by simp only [oneBox_transpose, twoRow_transpose, twoCol_transpose]
        exact ⟨he.2.1, he.1, he.2.2⟩)
    (by simp only [oneBox_transpose, twoRow_transpose, twoCol_transpose]
        exact ⟨he'.2.1, he'.1, he'.2.2⟩)
  exact ⟨F, hF, hE, ⟨F.mapIso (eqToIso h1.symm) ≪≫ i ≪≫ eqToIso h1'⟩⟩

/-- **Marked summands.** If the labelled categorification `L` is determined by the eigenvalues
on the diagrams of two boxes among those with matching labels, then so is it by the eigenvalues
on the three summands of `X ⊗ X`, and `X` has its self-duality scalar. -/
theorem determines_of_labelling {S : Set YoungDiagram} (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {L : YoungDiagram → 𝒞.C}
    (hL : IsBoxRuleLabelling S L)
    (hS : ∀ L' : YoungDiagram → 𝒞'.C, IsBoxRuleLabelling S L' →
      (∀ μ ∈ S, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L μ))) =
        GrothendieckRing.mk (L' μ)) →
      ∀ a b c : ℂ, HasEigenvalues (L oneBox) (L twoRow) (L twoCol) a b c →
        HasEigenvalues (L' oneBox) (L' twoRow) (L' twoCol) a b c →
        ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
          IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (L oneBox) ≅ L' oneBox))
    {X : 𝒞.C} {X' : 𝒞'.C} [Simple X']
    (e : L oneBox ≅ X)
    (hXX' : 𝒞.iso.1.symm (GrothendieckRing.mk X) = 𝒞'.iso.1.symm (GrothendieckRing.mk X'))
    (Y Z : 𝒞.C) (Y' Z' : 𝒞'.C) (a b c : ℂ)
    (hs : Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧ IsEmpty (Y ≅ 𝟙_ 𝒞.C) ∧
      IsEmpty (Z ≅ 𝟙_ 𝒞.C) ∧ Nonempty (X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z)))
    (hs' : Simple Y' ∧ Simple Z' ∧ IsEmpty (Y' ≅ Z') ∧ IsEmpty (Y' ≅ 𝟙_ 𝒞'.C) ∧
      IsEmpty (Z' ≅ 𝟙_ 𝒞'.C) ∧ Nonempty (X' ⊗ X' ≅ 𝟙_ 𝒞'.C ⊞ (Y' ⊞ Z')))
    (hY : 𝒞.iso.1.symm (GrothendieckRing.mk Y) = 𝒞'.iso.1.symm (GrothendieckRing.mk Y'))
    (hZ : 𝒞.iso.1.symm (GrothendieckRing.mk Z) = 𝒞'.iso.1.symm (GrothendieckRing.mk Z'))
    (ha : rSymbol ℂ X X (𝟙_ 𝒞.C) = a • LinearMap.id) (hb : rSymbol ℂ X X Y = b • LinearMap.id)
    (hc : rSymbol ℂ X X Z = c • LinearMap.id)
    (ha' : rSymbol ℂ X' X' (𝟙_ 𝒞'.C) = a • LinearMap.id)
    (hb' : rSymbol ℂ X' X' Y' = b • LinearMap.id)
    (hc' : rSymbol ℂ X' X' Z' = c • LinearMap.id) :
    (∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ ∀ (ι : 𝟙_ 𝒞.C ⟶ X ⊗ X) (π : X ⊗ X ⟶ 𝟙_ 𝒞.C),
      (λ_ X).inv ≫ ι ▷ X ≫ (α_ X X X).hom ≫ X ◁ π ≫ (ρ_ X).hom = 𝟙 X →
        ι ≫ π = d • 𝟙 (𝟙_ 𝒞.C)) ∧
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
      IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  have := 𝒞.isTensor.toIsMultitensor
  have := 𝒞'.isTensor.toIsMultitensor
  have := hL.2.2.2.1 oneBox hL.2.1
  have : Simple X := Simple.of_iso e.symm
  obtain ⟨sY, sZ, dYZ, dY, dZ, ⟨d⟩⟩ := hs
  obtain ⟨sY', sZ', dYZ', dY', dZ', ⟨d'⟩⟩ := hs'
  have h := HasThreeSummandSquare.of_decomposition sY sZ dYZ dY dZ d
  have h' := HasThreeSummandSquare.of_decomposition sY' sZ' dYZ' dY' dZ' d'
  have he := h.hasEigenvalues ℂ ha hb hc
  have he' := h'.hasEigenvalues ℂ ha' hb' hc'
  refine ⟨h.exists_loop_of_zigzag ℂ he, ?_⟩
  obtain ⟨L', hL', hval⟩ := 𝒞.exists_labelling 𝒞' hL
  have key : ∀ {μ : YoungDiagram} {U : 𝒞.C} {U' : 𝒞'.C}, μ ∈ S → Nonempty (U ≅ L μ) →
      𝒞.iso.1.symm (GrothendieckRing.mk U) = 𝒞'.iso.1.symm (GrothendieckRing.mk U') →
      Nonempty (U' ≅ L' μ) := fun {μ U U'} hμ ⟨i⟩ hU => by
    refine GrothendieckRing.nonempty_iso_of_mk_eq ℂ ?_
    rw [← hval μ hμ, ← GrothendieckRing.mk_eq_of_iso i, hU, RingEquiv.apply_symm_apply]
  obtain ⟨e'⟩ := key hL.2.1 ⟨e.symm⟩ hXX'
  suffices hF : ∃ x y z : ℂ, HasEigenvalues (L oneBox) (L twoRow) (L twoCol) x y z ∧
      HasEigenvalues (L' oneBox) (L' twoRow) (L' twoCol) x y z by
    obtain ⟨x, y, z, hx, hx'⟩ := hF
    obtain ⟨F, hF, hE, ⟨i⟩⟩ := hS L' hL' hval x y z hx hx'
    exact ⟨F, hF, hE, ⟨F.mapIso e.symm ≪≫ i ≪≫ e'.symm⟩⟩
  rcases h.summands_eq_labels ℂ hL h₂ h₁₁ e with ⟨⟨i⟩, ⟨j⟩⟩ | ⟨⟨i⟩, ⟨j⟩⟩
  · obtain ⟨i'⟩ := key h₂ ⟨i⟩ hY
    obtain ⟨j'⟩ := key h₁₁ ⟨j⟩ hZ
    exact ⟨b, c, a, he.of_iso e.symm i j, he'.of_iso e' i' j'⟩
  · obtain ⟨i'⟩ := key h₁₁ ⟨i⟩ hY
    obtain ⟨j'⟩ := key h₂ ⟨j⟩ hZ
    exact ⟨c, b, a, HasEigenvalues.of_iso ⟨he.2.1, he.1, he.2.2⟩ e.symm j i,
      HasEigenvalues.of_iso ⟨he'.2.1, he'.1, he'.2.2⟩ e' j' i'⟩

/-- **A classified ring.** Where marked triples with the same eigenvalues give equivalent
categorifications, every categorification of the ring has a labelling with the given object at
one box that is determined by the eigenvalues. -/
theorem exists_labelling_of_classified {S : Set YoungDiagram} (h₂ : twoRow ∈ S)
    (h₁₁ : twoCol ∈ S) {x : A × A × A} (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B)
    {X₀ : YoungDiagram → 𝒞₀.C} (h₀ : IsBoxRuleLabelling S X₀)
    (hx₀ : 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol))
    (c3 : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
      (𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁') →
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X'))
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X : 𝒞.C}
    (hX : 𝒞.iso.1 x.1 = GrothendieckRing.mk X) :
    ∃ L : YoungDiagram → 𝒞.C, IsBoxRuleLabelling S L ∧ Nonempty (L oneBox ≅ X) ∧
      ∀ L' : YoungDiagram → 𝒞'.C, IsBoxRuleLabelling S L' →
        (∀ μ ∈ S, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L μ))) =
          GrothendieckRing.mk (L' μ)) →
        ∀ a b c : ℂ, HasEigenvalues (L oneBox) (L twoRow) (L twoCol) a b c →
          HasEigenvalues (L' oneBox) (L' twoRow) (L' twoCol) a b c →
          ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
            IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (L oneBox) ≅ L' oneBox) := by
  obtain ⟨L, hL, hval⟩ := 𝒞₀.exists_labelling 𝒞 h₀
  have mark : ∀ {μ}, μ ∈ S → ∀ {y}, 𝒞₀.iso.1 y = GrothendieckRing.mk (X₀ μ) →
      𝒞.iso.1 y = GrothendieckRing.mk (L μ) := fun hμ y hy => by
    rw [← hval _ hμ, ← hy, RingEquiv.symm_apply_apply]
  refine ⟨L, hL, 𝒞.nonempty_iso_of_iso_eq_mk (mark hL.2.1 hx₀.1) hX,
    fun L' _ hval' a b c he he' => c3 𝒞 _ _ _ 𝒞' _ _ _ a b c
      ⟨mark hL.2.1 hx₀.1, mark h₂ hx₀.2.1, mark h₁₁ hx₀.2.2⟩ ?_ he he'⟩
  have move : ∀ {μ}, μ ∈ S → ∀ {y}, 𝒞₀.iso.1 y = GrothendieckRing.mk (X₀ μ) →
      𝒞'.iso.1 y = GrothendieckRing.mk (L' μ) := fun hμ y hy => by
    rw [← hval' _ hμ, ← mark hμ hy, RingEquiv.symm_apply_apply]
  exact ⟨move hL.2.1 hx₀.1, move h₂ hx₀.2.1, move h₁₁ hx₀.2.2⟩

end BraidedCategorification

open BraidedCategorification

variable {A : Type w} [Ring A] {B : Set A}

/-- With both bounds at least three a label set contains every diagram of three boxes. -/
theorem forall_card_three_mem_labelSet {o o' : Bool} {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (μ : YoungDiagram) (hμ : μ.card = 3) : μ ∈ labelSet o o' N M := by
  have hsum : ∀ lam : YoungDiagram, lam.colLen 0 + lam.colLen 1 ≤ lam.card := fun lam => by
    rw [colLen_eq_card, colLen_eq_card, YoungDiagram.card, ← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · simp only [YoungDiagram.col, Finset.disjoint_filter]
      exact fun c _ h h' => by omega
  have h1 := hsum μ
  have h2 := hsum μ.transpose
  rw [colLen_transpose, colLen_transpose, card_transpose] at h2
  show _ ∧ _
  constructor <;> split_ifs <;> omega

/-- A label set without bound on two rows that contains `[2, 1]` has its parameters in range. -/
theorem bounds_of_hookThree_mem {o : Bool} {N M : ℕ} (h : hookThree ∈ labelSet o false N M) :
    2 ≤ M ∧ 2 ≤ N ∧ (o = true → 3 ≤ N) := by
  obtain ⟨hc, hr⟩ := h
  rw [colLen_eq_card, colLen_eq_card] at hc
  rw [rowLen_eq_card] at hr
  simp only [Bool.false_eq_true, if_false, add_zero] at hr
  refine ⟨le_trans (by decide) hr, le_trans ?_ hc, fun ho => ?_⟩
  · cases o <;> decide
  · subst ho
    exact le_trans (by decide) hc

/-- The eigenvalues determine the categories with the label set `labelSet o false N M`, apart
from the symplectic ones with two rows. -/
theorem isDetermined_labelSet {o : Bool} {N M : ℕ} (h : hookThree ∈ labelSet o false N M)
    (hN : M = 2 ∨ 3 ≤ N) : IsDetermined.{w, v, u} B (labelSet o false N M) := by
  obtain ⟨hM, hN2, ho⟩ := bounds_of_hookThree_mem h
  intro 𝒞 𝒞' X X' hX hX' hval a b c he he'
  rcases eq_or_lt_of_le hM with rfl | hM3
  · exact exists_equivalence_twoColumns hN2 ho 𝒞 𝒞' hX hX' he he'
  replace hN : 3 ≤ N := hN.resolve_left (by omega)
  have h3 := forall_card_three_mem_labelSet (o := o) (o' := false) hN (show 3 ≤ M by omega)
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  have := 𝒞.isTensor.toIsMultitensor
  obtain ⟨-, -, c3⟩ := fusion_classified.{0} h3 (.of_le mem_labelSet_of_le) subset_rfl
    (exists_isFusionTriple_of_labelling h3) (exists_reference_fusion.{0} h3) 𝒞
    (x := (𝒞.iso.1.symm (GrothendieckRing.mk (X oneBox)),
      𝒞.iso.1.symm (GrothendieckRing.mk (X twoRow)),
      𝒞.iso.1.symm (GrothendieckRing.mk (X twoCol)))) hX
    ⟨RingEquiv.apply_symm_apply _ _, RingEquiv.apply_symm_apply _ _,
      RingEquiv.apply_symm_apply _ _⟩
  exact c3 𝒞 _ _ _ 𝒞' _ _ _ a b c ⟨RingEquiv.apply_symm_apply _ _, RingEquiv.apply_symm_apply _ _,
    RingEquiv.apply_symm_apply _ _⟩ ⟨hval _ hX.2.1, hval _ h₂, hval _ h₁₁⟩ he he'
    (IsBoxRuleLabelling.eigenvalue_ne ℂ hX h₂ h₁₁
      (Or.inr (Or.inr ⟨h3 _ (by decide), h3 _ (by decide), h3 _ (by decide)⟩)) he)

/-- The eigenvalues determine the categories with the completed orthogonal label set. -/
theorem isDetermined_completedLabels {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    IsDetermined.{w, v, u} B (completedLabels N M) := by
  intro 𝒞 𝒞' X X' hX hX' hval a b c he he'
  have h3 := forall_card_three_mem_labelSet (o := true) (o' := true) hN hM
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  have hsub : ∀ {μ}, μ ∈ labelSet true true N M → μ ∈ completedLabels N M := fun h =>
    orthogonalLabels_subset_completedLabels N M h
  have := 𝒞.isTensor.toIsMultitensor
  obtain ⟨-, -, c3⟩ := completed_classified h3 (exists_isFusionTriple_of_completedLabels h3)
    (hasCompletedRules h3) 𝒞
    (x := (𝒞.iso.1.symm (GrothendieckRing.mk (X oneBox)),
      𝒞.iso.1.symm (GrothendieckRing.mk (X twoRow)),
      𝒞.iso.1.symm (GrothendieckRing.mk (X twoCol)))) hX
    ⟨RingEquiv.apply_symm_apply _ _, RingEquiv.apply_symm_apply _ _,
      RingEquiv.apply_symm_apply _ _⟩
  exact c3 𝒞 _ _ _ 𝒞' _ _ _ a b c ⟨RingEquiv.apply_symm_apply _ _, RingEquiv.apply_symm_apply _ _,
    RingEquiv.apply_symm_apply _ _⟩ ⟨hval _ hX.2.1, hval _ (hsub h₂), hval _ (hsub h₁₁)⟩ he he'
    (IsBoxRuleLabelling.eigenvalue_ne ℂ hX (hsub h₂) (hsub h₁₁)
      (Or.inr (Or.inr ⟨hsub (h3 _ (by decide)), hsub (h3 _ (by decide)), hsub (h3 _ (by decide))⟩))
      he)

/-- A fusion label set with `[2, 1]` contains the two diagrams of two boxes. -/
theorem two_mem_of_hookThree_mem {N M : ℕ} {S : Set YoungDiagram}
    (hS : S = orthogonalLabels N M ∨
      S = orthogonalLabels N M ∪ {μ | μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 2 ∧
        μ.colLen 0 = N - 1 ∧ μ.colLen 1 = 2} ∨
      S = orthoSymplecticLabels N M ∨
      S = YoungDiagram.transpose '' orthoSymplecticLabels M N ∨
      S = symplecticLabels N M)
    (h : hookThree ∈ S) : twoRow ∈ S ∧ twoCol ∈ S := by
  have key : ∀ o o', hookThree ∈ labelSet o o' N M →
      twoRow ∈ labelSet o o' N M ∧ twoCol ∈ labelSet o o' N M := fun o o' h =>
    ⟨mem_labelSet_of_le hookThree h _ (cells_subset_iff.1 (by decide)),
      mem_labelSet_of_le hookThree h _ (cells_subset_iff.1 (by decide))⟩
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · exact key true true h
  · refine (key true true (h.resolve_right fun h' => ?_)).imp Or.inl Or.inl
    have := h'.2.1
    rw [rowLen_eq_card] at this
    exact absurd this (by decide)
  · rw [← labelSet_true_false] at h ⊢
    exact key true false h
  · rw [← labelSet_false_true] at h ⊢
    exact key false true h
  · rw [← labelSet_false_false] at h ⊢
    exact key false false h

/-- **The eigenvalues determine the categories of the five kinds of fusion label sets.** -/
theorem isDetermined_fusion {N M : ℕ} {S : Set YoungDiagram}
    (hS : S = orthogonalLabels N M ∨
      S = orthogonalLabels N M ∪ {μ | μ.rowLen 0 = M - 1 ∧ μ.rowLen 1 = 2 ∧
        μ.colLen 0 = N - 1 ∧ μ.colLen 1 = 2} ∨
      S = orthoSymplecticLabels N M ∨
      S = YoungDiagram.transpose '' orthoSymplecticLabels M N ∨
      S = symplecticLabels N M)
    (h : hookThree ∈ S) : IsDetermined.{w, v, u} B S := by
  have orth : ∀ {N M : ℕ}, hookThree ∈ orthogonalLabels N M → 3 ≤ N ∧ 3 ≤ M := fun h => by
    obtain ⟨hc, hr⟩ := h
    rw [colLen_eq_card, colLen_eq_card] at hc
    rw [rowLen_eq_card, rowLen_eq_card] at hr
    exact ⟨le_trans (by decide) hc, le_trans (by decide) hr⟩
  have e21 : hookThree.transpose = hookThree := YoungDiagram.ext (by decide)
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hN, hM⟩ := orth h
    intro 𝒞 𝒞' X X' hX
    have := 𝒞.isTensor.toIsMultitensor
    rw [← labelSet_true_true] at hX
    exact absurd hX (not_isBoxRuleLabelling_orthogonalLabels_of_threeBoxes (k := ℂ)
      (labelSet_true_true N M ▸ forall_card_three_mem_labelSet hN hM) X)
  · obtain ⟨hN, hM⟩ := orth (h.resolve_right fun h' => by
      have := h'.2.1
      rw [rowLen_eq_card] at this
      exact absurd this (by decide))
    rw [← completedLabels_eq_union]
    exact isDetermined_completedLabels hN hM
  · rw [← labelSet_true_false] at h ⊢
    exact isDetermined_labelSet h (Or.inr ((bounds_of_hookThree_mem h).2.2 rfl))
  · have hpre : YoungDiagram.transpose ⁻¹' (YoungDiagram.transpose '' orthoSymplecticLabels M N) =
        labelSet true false M N := by
      rw [labelSet_true_false, Set.preimage_image_eq _ fun μ ν e => by
        rw [← μ.transpose_transpose, e, ν.transpose_transpose]]
    refine IsDetermined.transpose (hpre ▸ isDetermined_labelSet ?_ ?_)
    · rw [← hpre, Set.mem_preimage, e21]
      exact h
    · refine Or.inr ((bounds_of_hookThree_mem (o := true) (M := N) ?_).2.2 rfl)
      rw [← hpre, Set.mem_preimage, e21]
      exact h
  · rw [← labelSet_false_false] at h ⊢
    obtain ⟨hM, hN, -⟩ := bounds_of_hookThree_mem h
    rcases eq_or_lt_of_le hN with rfl | hN
    · refine IsDetermined.transpose ?_
      have hpre : YoungDiagram.transpose ⁻¹' labelSet false false 2 M =
          labelSet false false M 2 := Set.ext fun μ => transpose_mem_labelSet_iff _ _ _ _ μ
      rw [hpre]
      refine isDetermined_labelSet ?_ (Or.inl rfl)
      rw [← hpre, Set.mem_preimage, e21]
      exact h
    · exact isDetermined_labelSet h (Or.inr (by omega))

end TubaWenzl
