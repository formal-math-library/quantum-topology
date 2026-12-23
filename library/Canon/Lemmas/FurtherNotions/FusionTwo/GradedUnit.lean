import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.InfinitelyManySimples
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.UnitEnd

/-!
# Endomorphisms of the unit of graded 2-vector spaces

They form a fusion category with one simple object, the unit, as vector spaces do.

## Main results

* `FurtherNotions.FusionTwo.isFusion_unitEnd`: the endomorphisms of the unit are a fusion category.
* `FurtherNotions.FusionTwo.nonempty_iso_tensorUnit`: every simple one is isomorphic to the unit.
-/

open CategoryTheory Bicategory MonoidalCategory HigherFusion GradedTwoVect ShortProofs.GradedPaths
open scoped Classical

namespace FurtherNotions.FusionTwo

variable {k G : Type} [Field k] [IsAlgClosed k] [Group G] [Finite G]

/-- The unit of graded 2-vector spaces is simple. -/
instance simple_id_unit : Simple (𝟙 ((gray k G).unit 0)) := by
  let X : Space k G := unitSpace k G
  change Simple (𝟙 X)
  have : Unique (forgetObj X).ι :=
    { default := ⟨[], Finset.mem_singleton_self _⟩
      uniq := fun v => Subtype.ext (Finset.mem_singleton.1 v.2) }
  have : Unique (forgetMap (𝟙 X)).basis := (idEquiv X).unique
  have := isEquivalence_mapFunctor X X
  have := (GradedTwoVect.isFiniteSemisimple_hom (k := k) ((forget k G).obj X)
    ((forget k G).obj X)).1
  refine (Reduction.simple_iff_of_closed ((forget k G).mapFunctor X X)
    (fun X' Y r => ShortProofs.HigherFusion.exists_iso_of_retract _ X' Y r) (𝟙 X)).1 ?_
  exact simple_of_unique (forgetMap (𝟙 X))

variable (k G) in
/-- The endomorphisms of the unit of 2-vector spaces graded by a finite group form a fusion
category. -/
theorem isFusion_unitEnd : TensorCat.IsFusion k ((gray k G).EndUnit 0) :=
  have : Simple (𝟙 (unitSpace k G)) := simple_id_unit
  isFusion_end (isFiniteSemisimpleTwoCategory (k := k) (M := G)) (unitSpace k G)

/-- The unit is the only simple endomorphism of the unit. -/
theorem nonempty_iso_tensorUnit (z : (gray k G).EndUnit 0) [hz : Simple z] :
    Nonempty (z ≅ 𝟙_ ((gray k G).EndUnit 0)) := by
  let z' : (unitSpace k G : Space k G) ⟶ unitSpace k G := z
  have hz' : Simple z' := hz
  obtain ⟨q, hq⟩ : z'.paths.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    refine id_nonzero z' (cell_ext fun x y => ?_)
    rw [mat_zero, mat_id, if_neg fun hx => by simp [h] at hx]
  let η : 𝟙 (unitSpace k G) ⟶ z' :=
    ⟨fun x y => if x = ([], []) ∧ y = q then 1 else 0, fun x y h => by
      obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h).1
      exact ⟨mem_id.2 ⟨Finset.mem_singleton_self _, rfl⟩, hq, (fst_eq_nil hq).symm,
        (tip_eq_nil hq).symm⟩⟩
  have hη : η ≠ 0 := fun h => one_ne_zero (α := k)
    ((if_pos ⟨rfl, rfl⟩).symm.trans (congrArg (fun θ => mat θ ([], []) q) h))
  have hs : Simple (𝟙 (unitSpace k G)) := simple_id_unit (k := k) (G := G)
  have := ((isFiniteSemisimpleTwoCategory (k := k) (M := G)).isFiniteSemisimple
    (unitSpace k G) (unitSpace k G)).isIso_of_ne_zero hη
  exact ⟨(asIso η).symm⟩

end FurtherNotions.FusionTwo
