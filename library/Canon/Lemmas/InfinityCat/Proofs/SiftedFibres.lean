import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TensorCocones

/-!
# Sifted colimits in the fibres of a symmetric monoidal infinity-category

A symmetric monoidal infinity-category that is compatible with the colimits of a sifted shape has
these colimits in all its fibres over pointed finite sets, and all functors associated to the edges
of the base preserve them.

See more: Lurie, *Higher algebra*, Proposition 3.2.3.1.

## Main results

* `InfinityCat.IsCompatibleWithColimitsOfShape.hasColimitsOfShape_fibre`
* `InfinityCat.IsCompatibleWithColimitsOfShape.preservesColimitsOfShape_associatedFunctor`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat.IsCompatibleWithColimitsOfShape

variable {V K : SSet.{u}} {q : V ⟶ NFin.{u}} [hsm : IsSymmetricMonoidal q]
  (hq : IsCompatibleWithColimitsOfShape K (𝟙 _) q)

include hq

/-- The fibres of a symmetric monoidal infinity-category have the colimits of a shape with which
it is compatible. -/
theorem hasColimitsOfShape_fibre (s : NFin.{u} _⦋0⦌) :
    HasColimitsOfShape K (fibre q s : SSet.{u}) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = NFin.pt m :=
    ⟨(nerveEquiv s).down, (nerveEquiv.symm_apply_apply s).symm⟩
  exact SymmetricMonoidalInfinityCategory.hasColimitsOfShape_fibre ⟨V, q, hsm⟩
    (hq.1 (NFin.pt 1) rfl) m

/-- The transports of a symmetric monoidal infinity-category preserve the colimits of a sifted
shape with which it is compatible. -/
theorem preservesColimitsOfShape_associatedFunctor (hK : IsSifted K) {s t : NFin.{u} _⦋0⦌}
    (f : Edge s t) {F : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF : IsAssociatedFunctor q f F) :
    PreservesColimitsOfShape K F := by
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, hsm⟩
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct C
  exact C.preservesColimitsOfShape_of_isAssociatedFunctor ⟨hK.1, (Export.isCofinal_iff_o _).1 hK.2⟩
    hT (fun y => (SatakeTheory.preservesColimitsOfShape_of_isTensorProduct hq hT y).1)
    (fun y => (SatakeTheory.preservesColimitsOfShape_of_isTensorProduct hq hT y).2) f hF

end InfinityCat.IsCompatibleWithColimitsOfShape
