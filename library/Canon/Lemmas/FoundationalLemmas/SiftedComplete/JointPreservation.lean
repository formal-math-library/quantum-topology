import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ExternalCocone
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.PairedColimits
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Maps of two variables and colimits of sifted shape

A map of two variables preserves colimits of a sifted shape jointly exactly when it preserves
them in each variable separately (Lurie, *Higher topos theory*, Proposition 5.5.8.6).

## Main results

* `FoundationalLemmas.preservesColimitsOfShape_tensor_iff_of_isSifted`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace FoundationalLemmas

open InfinityCat

variable {K C D E : SSet.{u}}

/-- A map of two variables between quasicategories with colimits of a sifted shape preserves
them jointly exactly when it preserves them in each variable separately. -/
theorem preservesColimitsOfShape_tensor_iff_of_isSifted [Quasicategory C] [Quasicategory D]
    [Quasicategory E] (hK : IsSifted K) (hC : HasColimitsOfShape K C)
    (hD : HasColimitsOfShape K D) (hE : HasColimitsOfShape K E) (T : C ⊗ D ⟶ E) :
    PreservesColimitsOfShape K T ↔
      (∀ y : D _⦋0⦌, PreservesColimitsOfShape K (lift (𝟙 C) (SSet.const y) ≫ T)) ∧
        ∀ x : C _⦋0⦌, PreservesColimitsOfShape K (lift (SSet.const x) (𝟙 D) ≫ T) := by
  constructor
  · intro hT
    refine ⟨fun y h z hh => ?_, fun x h z hh => ?_⟩
    · have := hT _ _ (isColimitCocone_lift hh (isColimitCocone_const_of_isSifted hK y))
      rw [NatTrans.comp_app_apply, comp_lift_assoc, Category.comp_id, comp_const]
      convert this using 2
      exact congrArg (fun w => T.app _ (z, w)) (SSet.const_app_vertex y z)
    · have := hT _ _ (isColimitCocone_lift (isColimitCocone_const_of_isSifted hK x) hh)
      rw [NatTrans.comp_app_apply, comp_lift_assoc, Category.comp_id, comp_const]
      convert this using 2
      exact congrArg (fun w => T.app _ (w, z)) (SSet.const_app_vertex x z)
  · rintro ⟨h₁, h₂⟩
    have hdiag := hK.2
    have : IsSplitMono (lift (𝟙 K) (𝟙 K)) := ⟨⟨⟨fst K K, lift_fst _ _⟩⟩⟩
    refine preservesColimitsOfShape_of_exists T fun d => ?_
    obtain ⟨ha, x, a₀, hA⟩ := hC (d ≫ fst C D)
    obtain ⟨hb, y, b₀, hB⟩ := hD (d ≫ snd C D)
    refine ⟨lift ha hb, (x, y), ?_, isColimitCocone_lift hA hB, ?_⟩
    · rw [comp_lift, a₀, b₀, ← comp_lift, lift_fst_snd, Category.comp_id]
    have hp : lift (𝟙 K) (𝟙 K) ▷ Δ[1] ≫ pairCocone ha hb ≫ T = lift ha hb ≫ T := by
      rw [← Category.assoc, pairCocone, comp_lift, ← comp_whiskerRight_assoc, lift_fst,
        ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp, Category.id_comp]
    -- the diagram on the product of the shapes has a colimit
    have hE' : ∃ (η : (K ⊗ K) ⊗ Δ[1] ⟶ E) (z : E _⦋0⦌),
        ι₀ ≫ η = ι₀ ≫ pairCocone ha hb ≫ T ∧ IsColimitCocone η z := by
      obtain ⟨η, z, η₀, hη⟩ := hE (lift (𝟙 K) (𝟙 K) ≫ ι₀ ≫ pairCocone ha hb ≫ T)
      obtain ⟨η₁, -⟩ := id hη
      let v := altSlice.coconeVertexOf η z η₀ η₁
      obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono
        (rlp_restrict_of_isCofinal (ι₀ ≫ pairCocone ha hb ≫ T) hdiag)
        (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _)
        (SSet.yonedaEquiv.symm v) (Subcomplex.isInitialBot.hom_ext _ _)
      have hc : (altSlice.restrict (lift (𝟙 K) (𝟙 K)) (ι₀ ≫ pairCocone ha hb ≫ T)).app _
          (SSet.yonedaEquiv l) = v := by
        rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
      obtain ⟨g, w, g₀, g₁, hg⟩ := altSlice.exists_eq_coconeVertexOf (SSet.yonedaEquiv l)
      rw [hg] at hc
      refine ⟨g, w, g₀, ?_⟩
      rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ g₀ g₁,
        ← leftFibrations.isStronglyInitial_app_iff_of_rlp
          (rlp_restrict_of_isCofinal (ι₀ ≫ pairCocone ha hb ≫ T) hdiag), hc]
      exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf η z η₀ η₁).1 hη
    have key := isColimitCocone_pairCocone_comp T hA.1 hB.1 (hb := hb) (by
        have := h₁ y ha x hA
        rwa [NatTrans.comp_app_apply, show (lift (𝟙 C) (SSet.const y)).app _ x = (x, y) from
          Prod.ext rfl (SSet.const_app_vertex y x)] at this)
      (fun k => by
        have := h₂ ((ι₀ ≫ ha).app _ k) hb y hB
        convert this using 1
        exact congrArg (fun w => T.app _ (w, y)) (SSet.const_app_vertex _ y).symm) hE'
    rw [← hp]
    exact (isColimitCocone_whiskerRight_iff_of_isCofinal hdiag key.1).2 key

end FoundationalLemmas
