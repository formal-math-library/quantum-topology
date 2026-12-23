/-
Homotopy discrete mapping spaces: the condition used in the proofs and the official one.
-/
import Canon.FusionFieldTheory.Proofs.Extension.PartTwoHom
import Canon.Lemmas.SharedLemmasB.TruncatedNCategories
import Canon.Published2.SegalSpace.TruncatedHoms

/-!
# Homotopy discrete mapping spaces

The proofs single out the simplicial spaces all of whose mapping spaces are homotopy discrete,
weakly equivalent to sets (`FusionFieldTheory.HasDiscreteHoms`).  Officially the mapping spaces may
have homotopy groups up to a given degree `j`.  The condition of the proofs is the case `j = 0`.

## Main results

* `Published2.Links.SegalSpace.hasDiscreteHoms_iff`.
-/

open CategoryTheory Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published2.Links.SegalSpace

/-- For every simplicial space, the mapping spaces are homotopy discrete in the sense of the proofs
if and only if they are officially `0`-types. -/
theorem hasDiscreteHoms_iff (W : NUpleSimplicialSpace.{0} 1) :
    FusionFieldTheory.HasDiscreteHoms W ↔ Published2.SegalSpace.HasTruncatedHoms 0 W := by
  refine forall₂_congr fun x y => ⟨fun ⟨S, f, hf⟩ => ⟨_, f, hf, inferInstance, fun _ hk g =>
    exists_boundary_ι_comp_eq_discrete (by omega) g⟩, fun ⟨K, f, hf, hK⟩ => ?_⟩
  have := hK.1
  exact (isWeakEquivalence_toComponents_iff_exists _).1
    ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence hf).2
      ((SharedLemmasB.TruncatedNCategories.isHomotopicallyDiscrete_iff K).2 hK))

end Published2.Links.SegalSpace
