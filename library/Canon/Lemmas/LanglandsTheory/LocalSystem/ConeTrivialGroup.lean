import Canon.Lemmas.DerivedGeometry.SupportConditions.ParameterValue
import Canon.Lemmas.LanglandsTheory.LocalSystem.ConeBeyondWhole
import Canon.Lemmas.LanglandsTheory.LocalSystem.ObstructedPoint
import Canon.Lemmas.LanglandsTheory.LocalSystem.ParabolicWholeGroup

/-!
# The nilpotent cone of the trivial group on any scheme

The classifying stack of the trivial group is the point, and so are its local systems on any
scheme.  The ground algebra gives a smooth point with no classes of degree two, and there the
nilpotent cone is everything, which is the zero section, and is not empty.

## Main results

* `LanglandsTheory.exists_trivialGroup_cone_eq_univ`: the cone of the trivial group.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable (k : Type u) [Field k] [CharZero k]

/-- All singularities of the ground algebra are in the zero section. -/
theorem zeroSectionLocus_ground_eq_univ :
    DG.zeroSectionLocus (groundSemifree.{u} k).1 = Set.univ := by
  have := subsingleton_degreeTwoClass_ground k
  refine Set.eq_univ_of_forall fun p => ?_
  rintro _ ⟨ξ, rfl⟩
  rw [Subsingleton.elim ξ 0, map_zero]
  exact zero_mem _

variable [IsAlgClosed k]

/-- **The cone of the trivial group.**  On every scheme some smooth point of the local systems with
values in the classifying stack of the trivial group has a singularity, and there the nilpotent
cone is everything and is the zero section. -/
theorem exists_trivialGroup_cone_eq_univ (X : Over (Spec (CommRingCat.of k))) :
    ∃ (η : classifyingPoints k k ⟶ (Prestack.point k).obj)
      (y : (smoothPoints (localSystems X (Prestack.point k)) : SSet.{u + 1}) _⦋0⦌),
      IsClassifyingStack k k η ∧ nilpotentSupport X k η y = Set.univ ∧
        DG.zeroSectionLocus
          (algebraOf ((smoothPoints.algebra (localSystems X (Prestack.point k))).app _ y)).1 =
            Set.univ ∧
        (nilpotentSupport X k η y).Nonempty := by
  obtain ⟨η, hη⟩ := exists_isClassifyingStack_trivial (k := k)
  obtain ⟨y, hy⟩ := exists_smoothPoint_ground k (localSystems X (Prestack.point k))
    (isIso_localSystems_point_proj X)
  have hR : algebraOf ((smoothPoints.algebra (localSystems X (Prestack.point k))).app _ y) =
      groundSemifree k := (congrArg algebraOf hy).trans rfl
  have key : ∀ S, S = groundSemifree k → DG.zeroSectionLocus S.1 = Set.univ ∧
      (DG.zeroSectionLocus S.1).Nonempty := by
    rintro _ rfl
    exact ⟨zeroSectionLocus_ground_eq_univ k, exists_mem_zeroSectionLocus_ground k⟩
  obtain ⟨hz, hne⟩ := key _ hR
  obtain ⟨_, J, hJ, _⟩ := isParabolic_id_of_finiteType k k
  have hsub := zeroSectionLocus_subset_nilpotentSupport X hη ⟨J, hJ⟩ y
  exact ⟨η, y, hη, Set.eq_univ_of_univ_subset (hz ▸ hsub), hz, hne.mono hsub⟩

end LanglandsTheory

end
