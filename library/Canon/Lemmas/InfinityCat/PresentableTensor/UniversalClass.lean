import Canon.Lemmas.InfinityCat.PresentableTensor.Universal

/-!
# Universal maps of a class from generating parts

Let a class of maps out of `X` be determined on `i : J ⟶ X`, for every cocomplete target.  If a map
`k : J ⟶ T` generates `T` and the maps out of `J` that extend along `k` are those that extend to the
class, some `b : X ⟶ T` in the class restricts to `k`, and all others factor uniquely through it.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17.

## Main results

* `InfinityCat.exists_universal_of_isGenerating`: the universal map.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- **The universal map of a class of maps.**  The classes `Q E` of maps `X ⟶ E` are determined on
`i : J ⟶ X`, are kept by colimit preserving maps and have the same extendable maps as
`k : J ⟶ T`. -/
theorem exists_universal_of_isGenerating {J T X : SSet.{u}} [Quasicategory T] {i : J ⟶ X}
    {k : J ⟶ T} (Q : ∀ E : SSet.{u}, Set (((ihom X).obj E) _⦋0⦌)) (hk : IsGenerating.{w} k)
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    (hi : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        IsDeterminedOn i (Q E))
    (hQ : ∀ (E : SSet.{u}) [Quasicategory E] (G : X ⟶ T) (H : T ⟶ E), diagramVertex G ∈ Q T →
      PreservesSmallColimits.{w} H → diagramVertex (G ≫ H) ∈ Q E)
    (hext : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        extendableMaps k (cocontinuousMaps.{w} T E) = extendableMaps i (Q E)) :
    ∃ b : X ⟶ T, diagramVertex b ∈ Q T ∧ NatEquiv k (i ≫ b) ∧
      ∀ (E : SSet.{u}) [Quasicategory E],
        (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        ∃ r : (fullSubcomplex _ (cocontinuousMaps.{w} T E) : SSet.{u}) ⟶
            (fullSubcomplex _ (Q E) : SSet.{u}),
          r ≫ (fullSubcomplex _ _).ι = (fullSubcomplex _ _).ι ≫ (pre b).app E ∧
            IsEquivalence r := by
  have hmem : diagramVertex k ∈ extendableMaps k (cocontinuousMaps.{w} T T) := by
    refine mem_extendableMaps_iff.2 ⟨diagramVertex (𝟙 T), ?_, ?_⟩
    · simp only [cocontinuousMaps, Set.mem_ofPred_eq, SSet.homOfVertex_diagramVertex_eq]
      exact PresentableObj.preservesSmallColimits_id T
    · rw [SSet.homOfVertex_diagramVertex_eq, SSet.homOfVertex_diagramVertex_eq, Category.comp_id]
      exact ⟨Iso.refl _⟩
  rw [hext T hT] at hmem
  obtain ⟨x, hx, hxk⟩ := mem_extendableMaps_iff.1 hmem
  rw [SSet.homOfVertex_diagramVertex_eq] at hxk
  refine ⟨homOfVertex x, (SSet.diagramVertex_homOfVertex_eq x).symm ▸ hx, natEquiv_symm hxk,
    fun E _ hE => IsDeterminedOn.exists_isEquivalence_restriction (natEquiv_symm hxk) (hk E hE)
      (hi E hE) (fun y hy => ?_) (hext E hE).ge⟩
  rw [← SSet.diagramVertex_homOfVertex_eq y, SSet.pre_app_diagramVertex]
  exact hQ E _ _ ((SSet.diagramVertex_homOfVertex_eq x).symm ▸ hx) hy

end InfinityCat
