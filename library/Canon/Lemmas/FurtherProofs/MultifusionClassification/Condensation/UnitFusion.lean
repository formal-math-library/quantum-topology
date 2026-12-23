/-
The endomorphisms of the object of a connected split algebra form a fusion category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Dominance
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.WordValues
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MugerCentre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Forgetful

/-!
# The object of a connected split algebra

A split algebra is connected when the morphisms from the unit to its monad form a line.

## Main results

* `SplitAlgebra.exists_eq_smul_id`: the identity of the object of a connected split algebra has only
  the scalars as endomorphisms.
* `SplitAlgebra.isFusion_end`: the bilinear endomorphisms of this object form a fusion category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.SplitAlgebra

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- The free 1-morphism is left adjoint to the forgetful one. -/
def adjunction (S : SplitAlgebra D) : Bicategory.Adjunction S.free S.split.r :=
  S.split.adjunction (Cells.cell_injective (by
    simpa only [Cells.cell_comp, ← Cells.left_cell, Cells.cell_rightUnitor_hom] using
      S.cell_mul_one))

/-- The 2-endomorphisms of the identity are the scalars when the algebra is connected. -/
theorem exists_eq_smul_id (S : SplitAlgebra D)
    (h : Module.finrank k (𝟙 (D.unit 0) ⟶ S.mon) = 1) :
    𝟙 (𝟙 S.obj) ≠ 0 ∧ ∀ x : 𝟙 S.obj ⟶ 𝟙 S.obj, ∃ c : k, x = c • 𝟙 _ := by
  let E : (𝟙 _ ⟶ S.mon) ≃ₗ[k] (S.free ⟶ S.free) :=
    (Linear.homCongr k (Iso.refl _) S.split.ψ.symm).trans
      ({ S.adjunction.homEquiv₂.symm with
          map_add' := fun v w => by
            simp [Adjunction.homEquiv₂_symm_apply, LocallyLinear.add_whiskerRight (k := k)]
          map_smul' := fun c v => by
            simp [Adjunction.homEquiv₂_symm_apply, LocallyLinear.smul_whiskerRight] } ≪≫ₗ
        Linear.homCongr k (λ_ _) (Iso.refl _))
  have h₁ := E.finrank_eq.symm.trans h
  have h₂ : 𝟙 S.free ≠ 0 := fun h₂ => by
    have : Subsingleton (S.free ⟶ S.free) := subsingleton_of_forall_eq 0 fun t => by
      rw [← Category.id_comp t, h₂, Limits.zero_comp]
    exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h₁)
  refine ⟨fun h₃ => h₂ ?_, fun x => ?_⟩
  · have h₄ : S.free ◁ 𝟙 (𝟙 S.obj) = 0 := by
      rw [h₃, ← zero_smul k (0 : 𝟙 S.obj ⟶ 𝟙 S.obj), LocallyLinear.whiskerLeft_smul, zero_smul]
    rw [whiskerLeft_id] at h₄
    rw [← (ρ_ S.free).inv_hom_id, ← Category.id_comp (ρ_ S.free).hom, h₄, Limits.zero_comp,
      Limits.comp_zero]
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h₂).1 h₁
      ((ρ_ S.free).inv ≫ S.free ◁ x ≫ (ρ_ S.free).hom)
    refine ⟨c, S.split.whiskerLeft_injective ?_⟩
    rw [LocallyLinear.whiskerLeft_smul, whiskerLeft_id, ← cancel_mono (ρ_ S.free).hom,
      ← cancel_epi (ρ_ S.free).inv, ← hc]
    simp

/-- **The endomorphisms of the object of a connected split algebra**, in the linear Gray category of
words of free modules, **form a fusion category**. -/
theorem isFusion_end {ι : Type} {S : ι → SplitAlgebra D} (P : ∀ i, (S i).Product)
    (P' : ∀ i, (S i).reverse.Product) (hP : ∀ i, (P' i).prod = (P i).prod)
    (h₁ : ∀ x y : D.hom 0 0, Linear.IsFiniteSemisimple k (x ⟶ y))
    (h₂ : ∀ {x y : D.hom 0 0} (f : x ⟶ y), HasAdjoints f) {i : ι}
    (hi : Module.finrank k (𝟙 (D.unit 0) ⟶ (S i).mon) = 1) {j : ι} {U : (gray P).hom i j}
    (hU : wordValue P U = (S i).obj) : TensorCat.IsFusion k (U ⟶ U) := by
  have h₃ : TensorCat.IsMultifusion k (U ⟶ U) :=
    isMultifusion_endMonoidal (isFiniteSemisimple_gray hP h₁) (hasAdjoints_gray hP h₂)
  have key : ∀ {T : D.hom 0 0}, T = (S i).obj → ∀ {q : T ⟶ T}, q = 𝟙 T →
      𝟙 q ≠ 0 ∧ ∀ x : q ⟶ q, ∃ c : k, x = c • 𝟙 q := by
    rintro _ rfl _ rfl
    exact (S i).exists_eq_smul_id hi
  let K := (values P i j).map U U
  have : K.Full := values_full
  have : K.Faithful := values_faithful
  obtain ⟨_, _⟩ := (values P i j).linear U U
  obtain ⟨h₄, h₅⟩ := key hU ((values P i j).map_id U)
  have e (c : k) : K.map (c • 𝟙 (𝟙 U)) = c • 𝟙 _ := by rw [Functor.map_smul, K.map_id]
  refine { toIsMultifusion := h₃, unit_end := ⟨fun c d h => ?_, fun x => ?_⟩ }
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    exact smul_left_injective k h₄ ((e c).symm.trans ((congrArg K.map h).trans (e d)))
  · obtain ⟨c, hc⟩ := h₅ (K.map x)
    refine ⟨c, K.map_injective ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact (e c).trans hc.symm

end FurtherProofs.MultifusionClassification.SplitAlgebra
