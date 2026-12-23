/-
A Drinfeld centre never has exactly two simple objects.
-/
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreNondegenerate
import Canon.Lemmas.FurtherNotions.TwoSimples.Indecomposable
import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.WittGroup.CenterLagrangian

/-!
# Drinfeld centres with two simple objects

Let the simple objects of a braided fusion category be the unit and one further object, of
Frobenius–Perron dimension `d`.  Were the category the Drinfeld centre of a fusion category, it
would contain a connected algebra `A` with `FPdim(A) ^ 2 = 1 + d ^ 2`.  But `FPdim(A) = 1 + m d` for
a natural number `m`, and these equations have no solution with `d` positive.

* `FurtherNotions.isEmpty_iso_unit_of_two_simples`: no equivalence of categories carries the Drinfeld
  centre of a multifusion category to a category with exactly two simple objects and its unit
  object to one of the two.
-/

universe w v u v₁ u₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

namespace FurtherNotions

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear k M] [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M]

/-- The Drinfeld centre of a fusion category is no braided fusion category whose simple objects are
the unit object and one further object. -/
theorem not_isBraidedEquivalent_of_two_simples {C : Type u₁} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] [IsFusion k M] {S : C}
    (hS : Simple S) (hS1 : IsEmpty (S ≅ 𝟙_ C))
    (hall : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ S)) :
    ¬ IsBraidedEquivalent k C (DrinfeldCenter M) := by
  intro h
  obtain ⟨A, _, hA, hdim⟩ := exists_condensable_FPdim_sq_eq_of_center k h
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  let L : Fin 2 → C := ![𝟙_ C, S]
  have hL : ∀ i, Simple (L i) := fun i => by fin_cases i <;> assumption
  have hsum : ∀ g : C → ℝ, (∀ X Y, Simple X → Simple Y → Nonempty (X ≅ Y) → g X = g Y) →
      ∑ᶠ a : TensorCat.SimpleClass C, g a.out = g (𝟙_ C) + g S := fun g hg => by
    have e := SimpleClass.finsum_out_eq_sum_of_complete L (fun i j => ?_) (fun Y hY => ?_) g hg
    · rw [e, Fin.sum_univ_two]
      rfl
    · rintro ⟨e⟩
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hS1.false e.symm).elim
      · exact (hS1.false e).elim
      · rfl
    · exact (hall Y hY).elim (fun e => ⟨0, e⟩) fun e => ⟨1, e⟩
  let _ : Fintype (TensorCat.SimpleClass C) :=
    @Fintype.ofFinite _ (SimpleClass.finite_of_isFiniteAbelian k C)
  have hC : FPdimCat k C = 1 + FPdim S ^ 2 := by
    rw [FPdimCat, hsum (fun X => FPdim X ^ 2) fun X Y _ _ ⟨e⟩ => by
      rw [FrobeniusPerron.FPdim_eq_of_iso e], FrobeniusPerron.FPdim_unit k, one_pow]
  have hA' : FPdim A = 1 + (Module.finrank k (S ⟶ A) : ℝ) * FPdim S := by
    rw [FPdim_eq_sum_finrank_mul k A, ← finsum_eq_sum_of_fintype,
      hsum (fun X => (Module.finrank k (X ⟶ A) : ℝ) * FPdim X) fun X Y _ _ ⟨e⟩ => by
        rw [FrobeniusPerron.FPdim_eq_of_iso e,
          (Linear.homCongr k e (Iso.refl A)).finrank_eq],
      FrobeniusPerron.FPdim_unit k, hA.2.2, Nat.cast_one, one_mul]
  have hd : 1 ≤ FPdim S := FrobeniusPerron.one_le_FPdim k S (Simple.not_isZero S)
  rw [hC, hA'] at hdim
  rcases Nat.eq_zero_or_pos (Module.finrank k (S ⟶ A)) with h0 | h0
  · rw [h0, Nat.cast_zero] at hdim
    nlinarith
  · have h0' : (1 : ℝ) ≤ Module.finrank k (S ⟶ A) := by exact_mod_cast h0
    nlinarith [mul_le_mul_of_nonneg_right h0' (zero_le_one.trans hd)]

variable (k) in
/-- **A Drinfeld centre never has exactly two simple objects.** No equivalence of categories carries
the Drinfeld centre of a multifusion category to a category with exactly two simple objects and its
unit object to the first of them. -/
theorem isEmpty_iso_unit_of_two_simples [IsMultifusion k M] {B : Type u₁} [Category.{v₁} B]
    [Preadditive B] (F : DrinfeldCenter M ⥤ B) [F.PreservesZeroMorphisms] [F.IsEquivalence]
    {L : Fin 2 → B} (hL : ∀ i, Simple (L i)) (hinj : ∀ i j, Nonempty (L i ≅ L j) → i = j)
    (hall : ∀ X : B, Simple X → ∃ i, Nonempty (X ≅ L i)) :
    IsEmpty (F.obj (𝟙_ (DrinfeldCenter M)) ≅ L 0) := by
  refine ⟨fun e => ?_⟩
  have hm := DrinfeldCenter.isMultifusion_of_isMultifusion k (C := M)
  have h1 : Simple (𝟙_ (DrinfeldCenter M)) :=
    (BraidRep.simple_map_iff F _).1 (@Simple.of_iso _ _ _ _ _ (hL 0) e)
  have := IsLocallyFinite.hasKernels k (DrinfeldCenter M)
  have : IsFusion k (DrinfeldCenter M) :=
    { hm with unit_end := IsLocallyFinite.bijective_algebraMap_end k _ }
  have hM := isIndecomposable_of_isFusion_drinfeldCenter k M
  obtain ⟨U, R, _⟩ := exists_simple_retract_unit k hM.1
  have := isFusion_component k R inferInstance
  let s := F.objObjPreimageIso (L 1)
  refine not_isBraidedEquivalent_of_two_simples (k := k) (S := F.objPreimage (L 1))
    ((BraidRep.simple_map_iff F _).1 (@Simple.of_iso _ _ _ _ _ (hL 1) s))
    ⟨fun i => one_ne_zero (hinj 1 0 ⟨s.symm ≪≫ F.mapIso i ≪≫ e⟩)⟩ (fun X hX => ?_)
    (Column.isBraidedEquivalent_center_diag k R (Column.exists_mem_of_isIndecomposable k R hM))
  obtain ⟨i, ⟨a⟩⟩ := hall _ ((BraidRep.simple_map_iff F X).2 hX)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact Or.inl ⟨F.preimageIso (a ≪≫ e.symm)⟩
  · exact Or.inr ⟨F.preimageIso (a ≪≫ s.symm)⟩

end FurtherNotions

end
