/-
The eigenvalues determine the categories with the fusion ring of a quantum group.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusion.Labels
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Model
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determination
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Orthogonal
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic
import Canon.Lemmas.KazhdanWenzl.VectorFusion.TypeB
import Canon.Lemmas.KazhdanWenzl.VectorFusion.TypeD.Equivalence

/-!
# Determination by the eigenvalues of the braiding

* `TubaWenzl.IsEigenvalueDetermined B x`: the braided categorifications of a ring with basis `B` are
  determined by the eigenvalues of the braiding on the square of the object of `x`.
* `TubaWenzl.IsEigenvalueDetermined.of_boxRule`, `TubaWenzl.IsEigenvalueDetermined.of_vector`: the
  rings of categories labelled by diagrams and by weights.
* `TubaWenzl.isEigenvalueDetermined_of_fusion`: the fusion rings of the orthogonal and symplectic
  groups.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat QuantumGroup

universe w v u v₂ u₂

namespace TubaWenzl

/-- The braided categorifications of a ring with basis `B` are determined by the eigenvalues of the
braiding on the three summands of the square of the simple object of `x`. -/
def IsEigenvalueDetermined {A : Type w} [Ring A] (B : Set A) (x : A) : Prop :=
  ∀ (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X : 𝒞.C) (X' : 𝒞'.C),
    𝒞.iso.1 x = GrothendieckRing.mk X → 𝒞'.iso.1 x = GrothendieckRing.mk X' →
    Simple X → Simple X' → ∀ (Y Z : 𝒞.C) (Y' Z' : 𝒞'.C) (a b c : ℂ),
    (Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧ IsEmpty (Y ≅ 𝟙_ 𝒞.C) ∧
      IsEmpty (Z ≅ 𝟙_ 𝒞.C) ∧ Nonempty (X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z))) →
    (Simple Y' ∧ Simple Z' ∧ IsEmpty (Y' ≅ Z') ∧ IsEmpty (Y' ≅ 𝟙_ 𝒞'.C) ∧
      IsEmpty (Z' ≅ 𝟙_ 𝒞'.C) ∧ Nonempty (X' ⊗ X' ≅ 𝟙_ 𝒞'.C ⊞ (Y' ⊞ Z'))) →
    𝒞.iso.1.symm (GrothendieckRing.mk Y) = 𝒞'.iso.1.symm (GrothendieckRing.mk Y') →
    𝒞.iso.1.symm (GrothendieckRing.mk Z) = 𝒞'.iso.1.symm (GrothendieckRing.mk Z') →
    rSymbol ℂ X X (𝟙_ 𝒞.C) = a • LinearMap.id → rSymbol ℂ X X Y = b • LinearMap.id →
    rSymbol ℂ X X Z = c • LinearMap.id → rSymbol ℂ X' X' (𝟙_ 𝒞'.C) = a • LinearMap.id →
    rSymbol ℂ X' X' Y' = b • LinearMap.id → rSymbol ℂ X' X' Z' = c • LinearMap.id →
    (∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ ∀ (ι : 𝟙_ 𝒞.C ⟶ X ⊗ X) (π : X ⊗ X ⟶ 𝟙_ 𝒞.C),
      (λ_ X).inv ≫ ι ▷ X ≫ (α_ X X X).hom ≫ X ◁ π ≫ (ρ_ X).hom = 𝟙 X →
        ι ≫ π = d • 𝟙 (𝟙_ 𝒞.C)) ∧
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X')

section Ring

variable {A : Type w} [Ring A] {B : Set A} {x : A}
  {D : BraidedCategorification.{0, w, v₂, u₂} ℂ B} {V : D.C}

/-- A ring with a categorification that is labelled by diagrams under the one-box rule. -/
theorem IsEigenvalueDetermined.of_boxRule (hV : D.iso.1 x = GrothendieckRing.mk V)
    {S : Set YoungDiagram} {L : YoungDiagram → D.C} (hL : IsBoxRuleLabelling S L)
    (e : L oneBox ≅ V) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (hS : BraidedCategorification.IsDetermined.{w, v, u} B S) :
    IsEigenvalueDetermined.{w, v, u} B x := by
  intro 𝒞 𝒞' X X' hX hX' sX sX' Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc'
  obtain ⟨M, hM, hval⟩ := D.exists_labelling 𝒞 hL
  have e' : Nonempty (M oneBox ≅ X) := by
    refine GrothendieckRing.nonempty_iso_of_mk_eq ℂ ?_
    rw [← hval oneBox hL.2.1, GrothendieckRing.mk_eq_of_iso e, ← hV, RingEquiv.symm_apply_apply, hX]
  exact BraidedCategorification.determines_of_labelling h₂ h₁₁ 𝒞 𝒞' hM
    (fun M' hM' hval' => hS 𝒞 𝒞' M M' hM hM' hval') e'.some
    (((𝒞.iso.1.symm_apply_eq).2 hX.symm).trans ((𝒞'.iso.1.symm_apply_eq).2 hX'.symm).symm)
    Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc'

/-- A ring with a categorification that is labelled by weights. -/
theorem IsEigenvalueDetermined.of_vector (hV : D.iso.1 x = GrothendieckRing.mk V) {n : ℕ}
    {S loop : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → D.C} (hL : IsVectorLabelling S loop L V)
    {y₀ z₀ : Fin n → ℤ}
    (hsq : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (L : (Fin n → ℤ) → 𝒞.C) (X : 𝒞.C),
      Simple X → IsVectorLabelling S loop L X → ∀ x ∈ S, Nontrivial (L x ⟶ X ⊗ X) →
        x = 0 ∨ x = y₀ ∨ x = z₀)
    (hF : ∀ (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (L : (Fin n → ℤ) → 𝒞.C) (X : 𝒞.C)
      (L' : (Fin n → ℤ) → 𝒞'.C) (X' : 𝒞'.C), Simple X → Simple X' → IsVectorLabelling S loop L X →
      IsVectorLabelling S loop L' X' →
      (∀ x ∈ S, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L x))) = GrothendieckRing.mk (L' x)) →
      ∀ (Y Z : 𝒞.C) (Y' Z' : 𝒞'.C), Nonempty (Y ≅ L y₀) → Nonempty (Z ≅ L z₀) →
      Nonempty (Y' ≅ L' y₀) → Nonempty (Z' ≅ L' z₀) → ∀ a b c : ℂ, HasEigenvalues X Y Z a b c →
      HasEigenvalues X' Y' Z' a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X')) :
    IsEigenvalueDetermined.{w, v, u} B x := by
  intro 𝒞 𝒞' X X' hX hX' sX sX' Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc'
  obtain ⟨M, hM, -⟩ := D.exists_vectorLabelling 𝒞 hL (X' := X) (by
    rw [← hV, RingEquiv.symm_apply_apply, hX])
  obtain ⟨M', hM', hval⟩ := 𝒞.exists_vectorLabelling 𝒞' hM (X' := X') (by
    rw [← hX, RingEquiv.symm_apply_apply, hX'])
  exact 𝒞.determines_of_vectorLabelling 𝒞' hM hval (hsq 𝒞 M X sX hM)
    (hF 𝒞 𝒞' M X M' X' sX sX' hM hM' hval) Y Z Y' Z' a b c hs hs' hY hZ ha hb hc ha' hb' hc'

end Ring

variable {D : Type w} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [IsSemisimple D] [IsTensor ℂ D] {V : D} {n : ℕ} {q : ℂ}

omit [BraidedCategory D] in
/-- If some categorification has a simple object of the class of `V`, then `V` is simple. -/
theorem simple_of_categorification
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ (GrothendieckRing.simpleClasses D)) {X : 𝒞.C}
    (hX : 𝒞.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk X) (sX : Simple X) : Simple V := by
  obtain ⟨_, ⟨T, sT, rfl⟩, hT⟩ := 𝒞.iso.2.ge ⟨X, sX, rfl⟩
  obtain ⟨e⟩ := GrothendieckRing.nonempty_iso_of_mk_eq ℂ (𝒞.iso.1.injective (hT.trans hX.symm))
  exact Simple.of_iso e.symm

/-- **The fusion rings of the orthogonal and symplectic groups.** -/
theorem isEigenvalueDetermined_of_fusion [MonoidalPreadditive D] [MonoidalLinear ℂ D]
    (h : IsAssociatedFusionCategory false n q V ∨ ∃ S, IsVectorFusionCategory S n q V)
    (hV : ∃ Y Z W : D, Nonempty (V ⊗ V ≅ 𝟙_ D ⊞ (Y ⊞ Z)) ∧ Simple W ∧ IsEmpty (W ≅ V) ∧
      Nontrivial (W ⟶ Y ⊗ V) ∧ Nontrivial (W ⟶ Z ⊗ V)) :
    IsEigenvalueDetermined.{w, v, u} (GrothendieckRing.simpleClasses D)
      (GrothendieckRing.mk V) := by
  suffices hS : Simple V → IsEigenvalueDetermined.{w, v, u} (GrothendieckRing.simpleClasses D)
      (GrothendieckRing.mk V) from
    fun 𝒞 𝒞' X X' hX hX' sX => hS (simple_of_categorification 𝒞 hX sX) 𝒞 𝒞' X X' hX hX' sX
  intro sV
  have hself : (BraidedCategorification.self ℂ D).iso.1 (GrothendieckRing.mk V) =
    GrothendieckRing.mk V := rfl
  rcases h with h | ⟨S, h⟩
  · obtain ⟨M, S, ⟨-, hS⟩ | ⟨h, -⟩, -, L, hL, ⟨e⟩⟩ := h.exists_labelling
    · have h21 := hL.hookThree_mem e hV
      have hS' : S = orthogonalLabels n M ∨ S = orthogonalLabels n M ∪ {μ | μ.rowLen 0 = M - 1 ∧
          μ.rowLen 1 = 2 ∧ μ.colLen 0 = n - 1 ∧ μ.colLen 1 = 2} ∨ S = orthoSymplecticLabels n M ∨
          S = YoungDiagram.transpose '' orthoSymplecticLabels M n ∨ S = symplecticLabels n M := by
        rw [← completedLabels_eq_union]
        tauto
      obtain ⟨h₂, h₁₁⟩ := two_mem_of_hookThree_mem hS' h21
      exact .of_boxRule (D := BraidedCategorification.self ℂ D) hself hL e h₂ h₁₁
        (isDetermined_fusion hS' h21)
    · cases h
  · match S, h with
    | .A, h => exact absurd rfl h.ne_A
    | .B, h =>
      rcases eq_or_lt_of_le (show 1 ≤ n from h.minParam_le) with rfl | hn
      · obtain ⟨M, last, L, hM, hL⟩ := h.exists_labelling_typeB_one hV
        refine .of_vector (D := BraidedCategorification.self ℂ D) hself hL (fun 𝒞 L X _ hL x hx h =>
          hL.square_one (by simp) (fun x hx => hx.1) hx h) ?_
        intro 𝒞 𝒞' L X L' X' _ _ hL hL' hval Y Z Y' Z' hY hZ hY' hZ' a b c he he'
        exact exists_equivalence_weightsB_one hM hL hL' hval hY hZ hY' hZ' he he'
      · obtain ⟨two, M, L, hM, hL⟩ := h.exists_labelling_typeB hn hV
        have hlast : (⟨n - 1, Nat.sub_lt hn.le one_pos⟩ : Fin n) ≠ ⟨0, hn.le⟩ := fun h => by
          have := Fin.mk.inj h
          omega
        refine .of_vector (D := BraidedCategorification.self ℂ D) hself hL (fun 𝒞 L X _ hL x hx h =>
          hL.square (i₀ := ⟨0, hn.le⟩) (i₁ := ⟨1, hn⟩) (by simp) (weightsB_dominant hn) (by simp)
            (by simp [hlast]) hx h) ?_
        intro 𝒞 𝒞' L X L' X' _ _ hL hL' hval Y Z Y' Z' hY hZ hY' hZ' a b c he he'
        exact exists_equivalence_weightsB hn hM hL hL' hval hY hZ hY' hZ' he he'
    | .C, h =>
      obtain ⟨M, S, L, hS, h21, hL, ⟨e⟩⟩ := h.exists_labelling_typeC hV
      have hS' : S = orthogonalLabels n M ∨ S = orthogonalLabels n M ∪ {μ | μ.rowLen 0 = M - 1 ∧
          μ.rowLen 1 = 2 ∧ μ.colLen 0 = n - 1 ∧ μ.colLen 1 = 2} ∨ S = orthoSymplecticLabels n M ∨
          S = YoungDiagram.transpose '' orthoSymplecticLabels M n ∨ S = symplecticLabels n M := by
        tauto
      obtain ⟨h₂, h₁₁⟩ := two_mem_of_hookThree_mem hS' h21
      exact .of_boxRule (D := BraidedCategorification.self ℂ D) hself hL e h₂ h₁₁
        (isDetermined_fusion hS' h21)
    | .D, h =>
      obtain ⟨hn, M, L, hM, hL⟩ := h.exists_labelling_typeD hV
      refine .of_vector (D := BraidedCategorification.self ℂ D) hself hL (fun 𝒞 L X _ hL x hx h =>
        hL.square (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp) (weightsD_dominant hn)
          (by simp) (by simp) hx h) ?_
      intro 𝒞 𝒞' L X L' X' _ _ hL hL' hval Y Z Y' Z' hY hZ hY' hZ' a b c he he'
      exact exists_equivalence_weightsD 𝒞 𝒞' hn hM hL hL' hY hZ hY' hZ' he he'

end TubaWenzl
