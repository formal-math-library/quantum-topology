import Canon.InfinityCat.BiCocontinuousFunctors
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.PresentableTensor.Universal
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer

/-!
# Restriction of maps of two variables to one object of the second variable

If evaluation at an object `s` of `D` is an equivalence from the colimit-preserving maps `D ⟶ E`
to `E`, as for the sphere in spectra and a stable `E`, then restriction along `c ↦ (c, s)` is an
equivalence from the maps `C × D ⟶ E` preserving colimits in each variable to the
colimit-preserving maps `C ⟶ E`: curry, and compose with evaluation at `s`.

## Main results

* `InfinityCat.exists_isEquivalence_biCocontinuous_restriction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D E : SSet.{u}}

/-- The map named by a vertex, in its two descriptions. -/
theorem homVertexEquiv_symm_eq_homOfVertex (x : ((ihom C).obj E) _⦋0⦌) :
    (homVertexEquiv C E).symm x = homOfVertex x := by
  rw [homVertexEquiv_symm_eq_lift_ev, homOfVertex, MonoidalClosed.uncurry_eq, ← Category.assoc]
  congr 1

/-- `Fun^L` is the full part on the colimit-preserving maps. -/
theorem cocontinuousFunctors_eq :
    cocontinuousFunctors.{w} C E = fullSubcomplex _ (cocontinuousMaps.{w} C E) :=
  rfl

/-- The maps preserving colimits in each variable, in their two descriptions. -/
theorem biCocontinuousFunctors_eq :
    biCocontinuousFunctors.{w} C D E =
      fullSubcomplex _ (separatelyCocontinuousMaps.{w} C D E) := by
  refine congrArg (fullSubcomplex _) (Set.ext fun x => ?_)
  rw [Set.mem_ofPred_eq, homVertexEquiv_symm_eq_homOfVertex]
  rfl

/-- Currying followed by evaluation at an object of the second variable is restriction. -/
theorem curryFunctors_comp_map_evalAt (s : D _⦋0⦌) :
    curryFunctors C D E ≫ (ihom C).map (evalAt E s) =
      (MonoidalClosed.pre (lift (𝟙 C) (SSet.const s))).app E := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre, comp_evalAt,
    ← Category.id_comp (curryFunctors C D E), uncurry_uncurry_comp_curryFunctors]
  ext m x
  rfl

variable [Quasicategory C] [Quasicategory D] [Quasicategory E]

/-- **Restriction to an object whose evaluation is an equivalence.** -/
theorem exists_isEquivalence_biCocontinuous_restriction
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) {s : D _⦋0⦌}
    (hs : IsEquivalence ((cocontinuousFunctors.{w} D E).ι ≫ evalAt E s)) :
    ∃ R : (biCocontinuousFunctors.{w} C D E : SSet.{u}) ⟶ cocontinuousFunctors.{w} C E,
      R ≫ (cocontinuousFunctors.{w} C E).ι = (biCocontinuousFunctors.{w} C D E).ι ≫
          (MonoidalClosed.pre (lift (𝟙 C) (SSet.const s))).app E ∧ IsEquivalence R := by
  let L : SSet.{u} := (fullSubcomplex _ (cocontinuousMaps.{w} D E) : SSet.{u})
  have : Quasicategory L := quasicategory_fullSubcomplex _
  let V : L ⟶ E := (fullSubcomplex _ (cocontinuousMaps.{w} D E)).ι ≫ evalAt E s
  have hV : IsEquivalence V := hs
  have hL : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K L :=
    fun K hK => hasColimitsOfShape_fullSubcomplex (hasColimitsOfShape_functors (hE K hK))
      (cocontinuousMaps_closed hE K hK)
  obtain ⟨-, -, W, h₁, h₂⟩ := id hV
  have hW : IsEquivalence W := ⟨inferInstance, inferInstance, V, h₂.symm, h₁.symm⟩
  obtain ⟨V', hV', hV'e⟩ := exists_isEquivalence_restrict_of_iff (hV.ihom_map C)
    (P := cocontinuousMaps.{w} C L) (Q := cocontinuousMaps.{w} C E) (fun g => by
      change PreservesSmallColimits.{w} (homOfVertex g) ↔
        PreservesSmallColimits.{w} (homOfVertex (((ihom C).map V).app _ g))
      rw [homOfVertex_map]
      refine ⟨fun h => PresentableObj.preservesSmallColimits_comp h hV.preservesSmallColimits,
        fun h => ?_⟩
      refine preservesSmallColimits_of_areNaturallyEquivalent hL
        (PresentableObj.preservesSmallColimits_comp h hW.preservesSmallColimits) ?_
      simpa only [Category.assoc, Category.comp_id] using (h₁.comp_left (homOfVertex g)).symm)
    (fun a b hab ha => by
      refine preservesSmallColimits_of_areNaturallyEquivalent hE ha
        (areNaturallyEquivalent_iff_vertexIso.2 ?_)
      rw [← homVertexEquiv_symm_eq_homOfVertex, ← homVertexEquiv_symm_eq_homOfVertex,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hab)
  obtain ⟨⟨e, he⟩⟩ := nonempty_separatelyCocontinuousIso.{w} C D E hE
  rw [biCocontinuousFunctors_eq, cocontinuousFunctors_eq]
  refine ⟨e.hom ≫ V', ?_, IsEquivalence.comp (isEquivalence_of_isIso e.hom) hV'e⟩
  rw [Category.assoc, hV', Functor.map_comp, ← Category.assoc, ← Category.assoc,
    Category.assoc e.hom, he, Category.assoc, curryFunctors_comp_map_evalAt]

end InfinityCat
