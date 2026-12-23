import Canon.LanglandsStatement.ExtendByZeroOpen
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenClosed

/-!
# The maps of extensions by zero are the canonical ones

The map from an open piece of a closed subset is canonical, restriction to a closed subset factors
through restriction to a larger one by the canonical map, and restriction to a closed subset outside
of which the stalks vanish is an isomorphism.
-/

universe u

open CategoryTheory Limits TopologicalSpace SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M : SheafOfModules.{u} R} {Z Z' : Set X}

attribute [local instance] isIso_trimmedComparison in
/-- The map from an open piece of a closed subset is canonical. -/
theorem isCanonical_extendByZeroOpen (hZ : IsLocallyClosed Z) (hZ' : IsClosed Z')
    (hopen : IsClosed (Z' \ Z)) :
    IsCanonical ((extendByZeroOpen (R := R) hZ hZ' hopen).app M) := by
  intro x h h'
  let p := cokernel.π (sectionsSupportedInOfLE M (trimmedExterior_le hZ hopen))
  have := isIso_stalkAb_supportedQuotientπ M (trimmedExterior_le hZ hopen) (x := x)
    fun hW => hW.2 (subset_closure h)
  have hle : trimmedCoborder hZ hopen ≤ coborderOpens hZ := inf_le_left
  have hp : p ≫ trimmedComparison hZ hopen M =
      sectionsSupportedInOfLE M hle ≫ extendByZeroπ hZ M :=
    cokernel.π_desc _ _ _
  have hp' : p ≫ trimmedToClosed hZ hZ' hopen M =
      sectionsSupportedInOfLE M (U' := coborderOpens hZ'.isLocallyClosed)
        (fun x _ => by simp [coborderOpens, coborder_eq_univ_iff.2 hZ']) ≫
          extendByZeroπ hZ'.isLocallyClosed M :=
    cokernel.π_desc _ _ _
  change (stalkAb R x).map (inv (trimmedComparison hZ hopen M) ≫ trimmedToClosed hZ hZ' hopen M) ≫
    _ = _
  rw [← cancel_epi ((stalkAb R x).map (trimmedComparison hZ hopen M)), ← Category.assoc,
    ← Functor.map_comp, IsIso.hom_inv_id_assoc, ← cancel_epi ((stalkAb R x).map p),
    ← Category.assoc, ← Functor.map_comp, hp', Functor.map_comp, Category.assoc,
    map_extendByZeroπ_stalkExtendByZeroIso, ← Functor.map_comp, sectionsSupportedInOfLE_ι,
    ← Category.assoc, ← Functor.map_comp, hp, Functor.map_comp, Category.assoc,
    map_extendByZeroπ_stalkExtendByZeroIso, ← Functor.map_comp, sectionsSupportedInOfLE_ι]

/-- Restriction to a closed subset factors through restriction to a larger one. -/
theorem IsCanonical.restrictToClosed_comp (hZ : IsClosed Z) (hZ' : IsClosed Z') (hsub : Z' ⊆ Z)
    {f : (extendByZero hZ.isLocallyClosed).obj M ⟶ (extendByZero hZ'.isLocallyClosed).obj M}
    (hf : IsCanonical f) : restrictToClosed M hZ ≫ f = restrictToClosed M hZ' := by
  refine hom_ext_stalkAb fun x => ?_
  by_cases h' : x ∈ Z'
  · rw [← cancel_mono (stalkExtendByZeroIso hZ'.isLocallyClosed M h').hom,
      restrictToClosed_stalk hZ' h', Functor.map_comp, Category.assoc, hf x (hsub h') h',
      restrictToClosed_stalk hZ (hsub h')]
  · exact (isZero_stalkAb_extendByZero hZ'.isLocallyClosed M h').eq_of_tgt _ _

/-- Restriction to a closed subset outside of which the stalks vanish is an isomorphism. -/
theorem isIso_restrictToClosed (hZ : IsClosed Z)
    (h : ∀ x, x ∉ Z → IsZero ((stalkAb R x).obj M)) : IsIso (restrictToClosed M hZ) :=
  isIso_of_stalkAb _ fun x => by
    by_cases hx : x ∈ Z
    · have : IsIso ((stalkAb R x).map (restrictToClosed M hZ) ≫
          (stalkExtendByZeroIso hZ.isLocallyClosed M hx).hom) := by
        rw [restrictToClosed_stalk hZ hx]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ.isLocallyClosed M hx).hom
    · exact isIso_of_source_target_iso_zero _ (h x hx).isoZero
        (isZero_stalkAb_extendByZero hZ.isLocallyClosed M hx).isoZero

end LanglandsStatement
