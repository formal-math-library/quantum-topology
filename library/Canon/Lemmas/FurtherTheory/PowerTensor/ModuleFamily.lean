import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap
import Canon.Lemmas.InfinityCat.LinearTransform.Evaluation

/-!
# Families of monoidal functors and modules

A family of monoidal functors `B ⟶ B'`, with parameters in a simplicial set, that agree on `A` gives
a family of linear functors from `B` to `B'` as tensored over `A`.

## Main results

* `FurtherTheory.exists_moduleFamily`: the family of functors.
* `FurtherTheory.isLinearFunctor_moduleFamily`: its members are linear.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet InfinityCat

namespace FurtherTheory

variable {A B B' K : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {q' : B' ⟶ NDelta.{u} 1} {F : A ⟶ B}
  {F' : A ⟶ B'} {Φ : B ⊗ K ⟶ B'}

/-- **Families of monoidal functors that agree on `A`** give families of functors of the
infinity-categories tensored over `A`. -/
theorem exists_moduleFamily (hΦq : Φ ≫ q' = fst B K ≫ q)
    (hΦ : ∀ k, IsMonoidalFunctor q q' (lift (𝟙 B) (SSet.const k) ≫ Φ))
    (h : F ▷ K ≫ Φ = fst A K ≫ F') :
    ∃ S : leftModuleOfFunctor q F ⊗ K ⟶ leftModuleOfFunctor q' F',
      S ≫ leftModuleOfFunctor.toAlgebra q' F' = fst _ _ ≫ leftModuleOfFunctor.toAlgebra q F ∧
        S ≫ leftModuleOfFunctor.arrow q' F' =
          valueFamily Φ (leftModuleOfFunctor.arrow q F) := by
  let V := valueFamily Φ (leftModuleOfFunctor.arrow q F)
  have hend : V ≫ arrowEnd B' 1 = fst _ _ ≫ leftModuleOfFunctor.toAlgebra q F ≫ F' := by
    have e : leftModuleOfFunctor.arrow q F ≫ arrowEnd B 1 =
        leftModuleOfFunctor.toAlgebra q F ≫ F := by
      rw [leftModuleOfFunctor.arrow, Category.assoc, leftModuleOfFunctor.toAlgebra,
        pullback.condition]
      rfl
    rw [valueFamily.arrowEnd, e, comp_whiskerRight, Category.assoc, h, whiskerRight_fst_assoc]
  have hle : Subcomplex.range V ≤ selfTensored q' := by
    refine selfTensored.range_le V ?_ ?_
    · have e : fst _ K ≫ leftModuleOfFunctor.toAlgebra q F ≫ F' ≫ q' =
          fst _ K ≫ leftModuleOfFunctor.toAlgebra q F ≫ F ≫ q := by
        rw [← whiskerRight_fst_assoc, ← reassoc_of% h, hΦq, whiskerRight_fst_assoc,
          whiskerRight_fst_assoc]
      rw [valueFamily.map _ _ hΦq, reassoc_of% hend, e, leftModuleOfFunctor.arrow,
        Category.assoc, selfTensored.ι_map, leftModuleOfFunctor.toAlgebra, pullback.condition_assoc]
      simp only [Category.assoc, selfTensored.toBase]
    · rintro ⟨y, k⟩
      rw [valueFamily.ihomEdge_app]
      exact (hΦ k).2 _ (selfTensored.isCoCartesianEdge_vertex
        ((pullback.snd F (selfTensored.toOperad q)).app _ y))
  refine ⟨pullback.lift (fst _ _ ≫ leftModuleOfFunctor.toAlgebra q F) (Subcomplex.lift V hle) ?_,
    pullback.lift_fst _ _ _, ?_⟩
  · change _ = Subcomplex.lift V hle ≫ (selfTensored q').ι ≫ arrowEnd B' 1
    rw [Subcomplex.lift_ι_assoc, hend, Category.assoc]
  · rw [leftModuleOfFunctor.arrow, pullback.lift_snd_assoc, Subcomplex.lift_ι]

/-- A family of functors of modules applies the family of monoidal functors to marked sources. -/
theorem moduleFamily_source {S : leftModuleOfFunctor q F ⊗ K ⟶ leftModuleOfFunctor q' F'}
    (hS : S ≫ leftModuleOfFunctor.arrow q' F' = valueFamily Φ (leftModuleOfFunctor.arrow q F)) :
    S ≫ leftModuleOfFunctor.source q' F' = leftModuleOfFunctor.source q F ▷ K ≫ Φ := by
  have h := congrArg (· ≫ arrowEnd B' 0) hS
  rw [valueFamily.arrowEnd, Category.assoc] at h
  exact h

/-- **The members of a family of functors of modules are linear.** -/
theorem isLinearFunctor_moduleFamily {p : A ⟶ NDelta.{u} 1} (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration q')
    (hF : IsMonoidalFunctor p q F) (hF' : IsMonoidalFunctor p q' F')
    {S : leftModuleOfFunctor q F ⊗ K ⟶ leftModuleOfFunctor q' F'}
    (hS : S ≫ leftModuleOfFunctor.toAlgebra q' F' = fst _ _ ≫ leftModuleOfFunctor.toAlgebra q F)
    (hS' : S ≫ leftModuleOfFunctor.arrow q' F' = valueFamily Φ (leftModuleOfFunctor.arrow q F))
    {k : K _⦋0⦌} (hΦ : IsMonoidalFunctor q q' (lift (𝟙 B) (SSet.const k) ≫ Φ)) :
    IsLinearFunctor p (leftModuleOfFunctor.toAlgebra q F) (leftModuleOfFunctor.toAlgebra q' F')
      (lift (𝟙 _) (SSet.const k) ≫ S) := by
  refine isLinearFunctor_moduleMap hp hq hq' hF hF' hΦ ?_ ?_
  · rw [Category.assoc, hS, lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, moduleFamily_source hS', lift_whiskerRight_assoc, comp_lift_assoc,
      Category.id_comp, Category.comp_id, comp_const]

end FurtherTheory
