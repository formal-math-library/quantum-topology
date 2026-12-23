import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.NerveEquivalence

/-!
# The nerve of a non-trivial group is not weakly discrete

The nerve of a group is connected, so every map from it to a discrete simplicial set factors
through the nerve of the trivial group. If such a map were a weak homotopy equivalence, the
homomorphism to the trivial group would induce one as well, and the group would be trivial.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- No map from the nerve of a non-trivial group to a discrete simplicial set is a weak homotopy
equivalence: the nerve is connected, and the constant endomorphism of the group is not
bijective. -/
theorem not_isWeakEquivalence_nerve_singleObj_to_discrete (G : Type u) [Group G] [Nontrivial G]
    {S : Type u} (a : nerve (SingleObj G) ⟶ discrete.obj S) : ¬ IsWeakEquivalence a := by
  intro ha
  have hsub : Subsingleton (SSet.π₀ (nerve (SingleObj G))) := by
    refine ⟨fun c c' => ?_⟩
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c'
    exact congrArg SSet.π₀.mk (nerveEquiv.injective (Subsingleton.elim _ _))
  have hva : nerveMap (SingleObj.mapHom G G 1) ≫ a = a := by
    apply discreteHomEquiv.injective
    rw [discreteHomEquiv_comp]
    funext c
    exact congrArg (discreteHomEquiv a) (Subsingleton.elim _ _)
  have hv : IsWeakEquivalence (nerveMap (SingleObj.mapHom G G 1)) :=
    IsWeakEquivalence.of_comp_right ha (by rw [hva]; exact ha)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (((isWeakEquivalence_nerveMap_mapHom_iff (1 : G →* G)).1 hv).1 rfl)

end HigherCat
