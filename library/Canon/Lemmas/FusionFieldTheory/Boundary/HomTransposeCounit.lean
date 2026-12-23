/-
Transposition along the counit of a reading of an adjunction as an equivalence of categories of
bimodule functors.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.HomTranspose
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading
import Canon.Lemmas.FusionFieldTheory.Separable.Composite
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Transposition to functors into the regular bimodule category

If a reading of the 3-category makes `e` left adjoint to `c`, the bimodule functors from `N` to `c`
are carried linearly, along the counit, to those from a composite of `N` and `e` to the regular
bimodule category, and back along the unit; so the two categories are equivalent.

## Main results

* `FusionFieldTheory.Boundary.exists_counitTransposeEquivalence`: **transposition along the counit
  is an equivalence.**
-/

open CategoryTheory CategoryTheory.Limits TensorCat TensorCat.FinBimodCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe w w₁ v₁ u₁

variable {k : Type w} [Field k] {A E : FinTensorCat.{w, w, w + 1} k}
  {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)
  {c N : FinBimodCat k A E} {e : FinBimodCat k E A} {GF Q : FinBimodCat k A A}

/-- **Transposition along the counit is an equivalence.** If the reading of `e` is left adjoint to
that of `c`, the bimodule functors from a semisimple `N` to `c` are equivalent to those from a
composite of `N` and `e` to the identity, by an equivalence that reads as the transposition. -/
theorem exists_counitTransposeEquivalence (hA : IsSeparable k A.carrier)
    (hE : IsSeparable k E.carrier)
    [IsSemisimple c.carrier] [IsSemisimple N.carrier] [IsSemisimple e.carrier]
    (adj : R.one e ⊣ R.one c) (cG : Composite c e GF) (cQ : Composite N e Q) :
    ∃ T : (N ⟶ c) ≌ (Q ⟶ FinBimodCat.regular A), T.functor.Additive ∧ T.functor.Linear k ∧
      ∀ X, R.two X ▷ R.one e ≫ adj.counit =
        (R.comp cQ).hom ≫ R.two (T.functor.obj X) ≫ (R.unit A).hom := by
  have : IsSemisimple A.carrier := hA.2.1.toIsSemisimple
  have : IsSemisimple Q.carrier := Separable.isSemisimple_composite hE cQ
  have : IsSemisimple (FinBimodCat.regular A).carrier := ‹IsSemisimple A.carrier›
  have : PerfectField k := hA.1
  -- transposition
  obtain ⟨Φ, _, _, hΦ⟩ := exists_inducedHomFunctor cQ cG (𝟙 e)
  obtain ⟨η, hη⟩ := R.exists_two ((R.comp cG).inv ≫ adj.counit ≫ (R.unit A).inv)
  let F : (N ⟶ c) ⥤ (Q ⟶ FinBimodCat.regular A) := Φ ⋙ Bicategory.postcomp Q η
  -- and back
  obtain ⟨W, ⟨cW⟩⟩ := exists_composite Q c
  obtain ⟨Ψ, _, _, hΨ⟩ := exists_inducedHomFunctor cW (Composite.leftUnit c) (𝟙 c)
  obtain ⟨θ, hl⟩ := R.exists_two
    ((R.comp (Composite.leftUnit c)).inv ≫ (R.unit A).hom ▷ R.one c ≫ (λ_ (R.one c)).hom)
  obtain ⟨ε, hε⟩ := R.exists_two ((ρ_ _).inv ≫ R.one N ◁ adj.unit ≫ (α_ _ _ _).inv ≫
    (R.comp cQ).hom ▷ R.one c ≫ (R.comp cW).hom)
  let G : (Q ⟶ FinBimodCat.regular A) ⥤ (N ⟶ c) :=
    Ψ ⋙ Bicategory.precomp _ ε ⋙ Bicategory.postcomp N θ
  -- their readings
  let j : (R.one N ⟶ R.one c) ≃ (R.one N ≫ R.one e ⟶ 𝟙 (R.pt A)) :=
    ((Iso.refl _).homCongr (Bicategory.leftUnitor (R.one c)).symm).trans adj.homEquiv₂.symm
  have hj : ∀ β : R.one N ⟶ R.one c, j β = β ▷ R.one e ≫ adj.counit := fun β ↦ by
    simp [j, Bicategory.Adjunction.homEquiv₂_symm_apply]
  have hF : ∀ X, R.two (F.obj X) = (R.comp cQ).inv ≫ j (R.two X) ≫ (R.unit A).inv := by
    intro X
    have h := R.comp_natural (hΦ X)
    rw [R.two_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
    change R.two (Φ.obj X ≫ η) = _
    rw [R.two_comp, hη, hj, ← cancel_epi (R.comp cQ).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% h, Iso.hom_inv_id_assoc, Category.assoc]
  have hG : ∀ q, R.two (G.obj q) =
      j.symm ((R.comp cQ).hom ≫ R.two q ≫ (R.unit A).hom) := by
    intro q
    have h := R.comp_natural (hΨ q)
    rw [R.two_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
    change R.two ((ε ≫ Ψ.obj q) ≫ θ) = _
    rw [R.two_comp, R.two_comp, hl, hε]
    simp only [Category.assoc, ← reassoc_of% h, Iso.hom_inv_id_assoc]
    simp [j, Bicategory.Adjunction.homEquiv₂_apply]
  have hFG : ∀ X, Nonempty (G.obj (F.obj X) ≅ X) := fun X ↦ R.two_eq_iff.1 (by
    rw [hG, hF]
    simp)
  have hGF : ∀ q, Nonempty (F.obj (G.obj q) ≅ q) := fun q ↦ R.two_eq_iff.1 (by
    rw [hF, hG]
    simp)
  have : IsIdempotentComplete (N ⟶ c) := Dualizable.isIdempotentComplete_hom
  have : IsIdempotentComplete (Q ⟶ FinBimodCat.regular A) := Dualizable.isIdempotentComplete_hom
  have : F.Additive := inferInstanceAs (Φ ⋙ Bicategory.postcomp Q η).Additive
  have : G.Additive := inferInstanceAs
    (Ψ ⋙ Bicategory.precomp _ ε ⋙ Bicategory.postcomp N θ).Additive
  have : F.Linear k := inferInstanceAs (Functor.Linear k (Φ ⋙ Bicategory.postcomp Q η))
  have : G.Linear k := inferInstanceAs
    (Functor.Linear k (Ψ ⋙ Bicategory.precomp _ ε ⋙ Bicategory.postcomp N θ))
  have : F.IsEquivalence := isEquivalence_of_obj_iso (k := k)
    (fun f ↦ Dualizable.exists_bimodule_regular hA hE f)
    (fun f ↦ Dualizable.exists_bimodule_regular hA hA f) (fun X Y ↦ Dualizable.finite_hom X Y)
    (fun X Y ↦ Dualizable.finite_hom X Y) F G hFG hGF
  refine ⟨F.asEquivalence, ‹_›, ‹_›, fun X ↦ ?_⟩
  change _ = _ ≫ R.two (F.obj X) ≫ _
  rw [hF, hj]
  simp

end FusionFieldTheory.Boundary
