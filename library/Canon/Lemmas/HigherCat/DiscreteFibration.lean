import Canon.Lemmas.HigherCat.Discrete

/-!
# Maps of discrete simplicial sets

A function of sets is a Kan fibration of the discrete simplicial sets on them, since a horn in a
discrete simplicial set is constant.

## Main results

* `HigherCat.fibration_discrete_map`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

/-- A function of sets is a Kan fibration of discrete simplicial sets. -/
theorem fibration_discrete_map {S T : Type u} (f : S ⟶ T) : Fibration (discrete.map f) := by
  rw [fibration_iff]
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨c, rfl⟩ := discrete_horn_const n i a
  obtain ⟨k, hk⟩ := exists_ne i
  refine ⟨⟨⟨SSet.const (Y := discrete.obj S) c, rfl, ?_⟩⟩⟩
  refine SSet.yonedaEquiv.injective ?_
  exact (congrArg (fun g => g.app (op ⦋n⦌) (SSet.horn.face i k hk)) sq.w).trans
    (discrete_app_map b (SimplexCategory.δ k).op (SSet.stdSimplex.objEquiv.symm (𝟙 _)))

end HigherCat
