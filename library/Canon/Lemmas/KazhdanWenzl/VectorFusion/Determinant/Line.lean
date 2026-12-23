/-
The line of the determinant.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Bend
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Character

/-!
# The line of the determinant

* `TubaWenzl.Tower.IsPowerTower.exists_isTangleLine`: two simple objects with lines of the same
  character in `X ^ a` give a morphism `𝟙 ⟶ X ^ (2 a)` whose line is kept by the tangles and which
  no tangle closes.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl TensorCat Module

namespace TubaWenzl.Tower.IsPowerTower

universe w v u v' u'

variable {k : Type w} [Field k] {P : Param k} {γ : k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {X : C} {p : ExactPairing X X}
  {T : Tower P fun n => End (lpow X n)}
  {O : Type u'} [Category.{v'} O] [Preadditive O] [Linear k O] [MonoidalCategory O]
  [MonoidalPreadditive O] [MonoidalLinear k O] [BraidedCategory O] {V : O} {p' : ExactPairing V V}
  {T' : Tower P fun n => End (lpow V n)}
  [HasKernels C] [IsSemisimple C] [HasKernels O] [IsSemisimple O] [Simple (𝟙_ O)]

/-- **The line of the determinant.** Two simple objects with lines of the same character give a
morphism out of the unit object that no tangle closes. If there are at most as many morphisms as in
the reference category, and one more, tangles keep its line. -/
theorem exists_isTangleLine (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hgen : ∀ n, Function.Surjective (T'.genHom n)) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hk : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ s : k, t = s • 𝟙 _)
    [∀ m, Module.Finite k (𝟙_ C ⟶ lpow X m)] {a : ℕ} {c : k} {S₁ S₂ : C} [Simple S₁] [Simple S₂]
    (hS : IsEmpty (S₁ ≅ S₂)) {f₁ : S₁ ⟶ lpow X (a + 2)} {f₂ : S₂ ⟶ lpow X (a + 2)}
    (h₁ : T.IsTangleLine p f₁ c) (h₂ : T.IsTangleLine p f₂ c)
    (hdim : finrank k (𝟙_ C ⟶ lpow X (a + 2 + a + 2)) ≤
      finrank k (𝟙_ O ⟶ lpow V (a + 2 + a + 2)) + 1)
    (hdim' : finrank k (𝟙_ C ⟶ lpow X (a + 2 + a)) ≤ finrank k (𝟙_ O ⟶ lpow V (a + 2 + a))) :
    ∃ f : 𝟙_ C ⟶ lpow X (a + 2 + a + 2), T.IsTangleLine p f c ∧ f ∈ orth T p (a + 2 + a + 2) := by
  obtain ⟨r₁, hr₁⟩ := exists_retraction h₁.ne_zero
  obtain ⟨r₂, hr₂⟩ := exists_retraction h₂.ne_zero
  have h12 : f₁ ≫ r₂ = 0 := by
    by_contra h
    have := isIso_of_hom_simple h
    exact hS.false (asIso (f₁ ≫ r₂))
  have h21 : f₂ ≫ r₁ = 0 := by
    by_contra h
    have := isIso_of_hom_simple h
    exact hS.false (asIso (f₂ ≫ r₁)).symm
  obtain ⟨f, hf, hfo, hfg⟩ := hT.exists_mem_orth hγ hk (m := a + 2) (by omega) (c := c)
    (h₁ := r₁ ≫ f₁) (h₂ := r₂ ≫ f₂)
    (fun s t h => by
      have h3 := congrArg (fun g => f₁ ≫ g ≫ r₁) h
      have h4 := congrArg (fun g => f₂ ≫ g ≫ r₂) h
      simp only [Preadditive.add_comp, Linear.smul_comp, Linear.comp_smul, Category.assoc, hr₁, hr₂,
        h12, h21, comp_zero, smul_zero, add_zero, zero_add, zero_comp, Category.comp_id] at h3 h4
      exact ⟨(smul_eq_zero.1 h3).resolve_right (id_nonzero S₁),
        (smul_eq_zero.1 h4).resolve_right (id_nonzero S₂)⟩)
    (fun x => by
      obtain ⟨t, ht, ht'⟩ := h₁.exists_smul_smul hT h₂ hT x
      exact ⟨t, by rw [Category.assoc, ht, Linear.comp_smul],
        by rw [Category.assoc, ht', Linear.comp_smul]⟩)
    (by rw [Category.assoc, h₁.comp_gAt, Linear.comp_smul])
    (by rw [Category.assoc, h₂.comp_gAt, Linear.comp_smul])
  have h3 := hT.finrank_orth_add_le hT' hγ hgen h1 (m := a + 2 + a + 2)
    (Nat.even_iff.2 (by omega))
  have h4 := hT.finrank_orth_add_le hT' hγ hgen h1 (m := a + 2 + a) (Nat.even_iff.2 (by omega))
  have h5 : finrank k (orth T p (a + 2 + a + 2)) = 1 :=
    le_antisymm (by omega) (finrank_pos_iff_exists_ne_zero.2
      ⟨⟨f, hfo⟩, fun h => hf (congrArg Subtype.val h)⟩)
  refine ⟨f, ⟨hf, fun x => ?_, ?_, hfg⟩, hfo⟩
  · obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one h5 (x := ⟨f, hfo⟩)
      (fun h => hf (congrArg Subtype.val h))
      ⟨T.act f x, hT.comp_mem_orth hγ hfo (isPadded_of_mem_range ⟨x, rfl⟩)⟩
    exact ⟨t, (congrArg Subtype.val ht).symm⟩
  · have h6 := hT.comp_mem_orth hγ hfo (hT.isPadded_lastCap hγ (a + 2 + a))
    rwa [Submodule.finrank_eq_zero.1 (by omega : finrank k (orth T p (a + 2 + a)) = 0),
      Submodule.mem_bot] at h6

end TubaWenzl.Tower.IsPowerTower
