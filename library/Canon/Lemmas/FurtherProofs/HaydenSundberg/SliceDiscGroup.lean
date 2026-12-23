/-
A cyclic fundamental group of the complement of a slice disc is infinite.
-/
import Canon.Lemmas.FoxMilnor.SliceCover
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The group of the complement of a slice disc

The complement of a slice disc is path connected and its first integral homology maps onto the
integers: it is one half of the complement of the double of the disc, whose homology comes from the
equator.  So its fundamental group is infinite cyclic when it is cyclic.

## Main results

* `FurtherProofs.HaydenSundberg.pathConnectedSpace_compl_of_isSliceDisc`;
* `FurtherProofs.HaydenSundberg.nonempty_mulEquiv_int_of_isCyclic`.
-/

open Metric Set TopManifold CategoryTheory AlgebraicTopology FoxMilnor

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {D K' : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The complement of a slice disc is path connected. -/
theorem pathConnectedSpace_compl_of_isSliceDisc (hD : IsSliceDisc D K') :
    PathConnectedSpace ↥Dᶜ := by
  have := pathConnectedSpace_compl_double hD
  let f : ↥(double 4 D)ᶜ → ↥Dᶜ := fun x => ⟨fold 4 x, fun h => x.2 (mem_double.2 h)⟩
  refine Function.Surjective.pathConnectedSpace (f := f) (fun y => ⟨⟨upper 4 y, fun h => y.2 ?_⟩,
    Subtype.ext (fold_upper _)⟩) ((continuous_fold.comp continuous_subtype_val).subtype_mk _)
  rwa [mem_double, fold_upper] at h

/-- The complement of the boundary of a slice disc in the sphere is path connected. -/
theorem pathConnectedSpace_equator_compl (hD : IsSliceDisc D K') :
    PathConnectedSpace ↥(equator 4 ⁻¹' double 4 D)ᶜ := by
  have hb := hD.boundary_eq_inter_sphere
  obtain ⟨h, hh⟩ := hD.2
  have hn : ∀ t : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((h ⟨t, sphere_subset_closedBall t.2⟩ : D) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        K' := fun t => by
    rw [← hh]
    exact ⟨⟨t, sphere_subset_closedBall t.2⟩, norm_eq_of_mem_sphere t, rfl⟩
  let κ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun t => ⟨(h ⟨t, sphere_subset_closedBall t.2⟩ : D), by
      have h1 := hn t
      rw [hb] at h1
      exact mem_sphere_zero_iff_norm.2 h1.2⟩
  have hκ : K' = ({p | ∃ t, (κ t : EuclideanSpace ℝ (Fin 4)) = p} :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [← hh]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨⟨t, sphere_subset_closedBall t.2⟩, norm_eq_of_mem_sphere t, Subtype.ext ht⟩
  rw [equator_preimage_double_eq_range (K := κ) (hκ ▸ hD)]
  refine isPathConnected_iff_pathConnectedSpace.1
    (SingularHomology.isPathConnected_compl_range_sphere_of_homeomorph_sphere (n := 3) (k := 1)
      (Homeomorph.refl _) le_rfl (by norm_num) ⟨κ, by fun_prop⟩ fun s t hst => ?_)
  have h1 : (κ s : EuclideanSpace ℝ (Fin 4)) = κ t := congrArg Subtype.val hst
  exact Subtype.ext (Subtype.mk.inj (h.injective (Subtype.ext (Subtype.ext h1))))

/-- The last of two linear maps is surjective when their composite is. -/
theorem surjective_of_comp {A B C : ModuleCat ℤ} (f : A ⟶ B) (g : B ⟶ C)
    (h : Function.Surjective (f ≫ g).hom) : Function.Surjective g.hom :=
  fun z => (h z).elim fun w hw => ⟨f.hom w, hw⟩

/-- The upper half of the complement of the double of a slice disc. -/
def upperCompl (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    C(↥Dᶜ, ↥(double 4 D)ᶜ) :=
  ⟨fun y => ⟨upper 4 y, fun h => y.2 (by rwa [mem_double, fold_upper] at h)⟩,
    (continuous_upper.comp continuous_subtype_val).subtype_mk _⟩

/-- The first homology of the complement of a slice disc maps onto that of the complement of the
double. -/
theorem surjective_homology_upperCompl (hD : IsSliceDisc D K') :
    Function.Surjective (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (upperCompl D))).hom := by
  have := pathConnectedSpace_equator_compl hD
  have h := surjective_homology_equatorCompl hD.isProperSubmanifold.2.1
    (hD.nonempty_boundary.mono hD.subset) (nonempty_homology_compl_double_addEquiv hD)
  let ι : C(↥(equator 4 ⁻¹' double 4 D)ᶜ, ↥Dᶜ) :=
    ⟨fun y => ⟨⟨y, sphere_subset_closedBall y.1.2⟩, fun h => y.2 ((equator_mem_double _).2 h)⟩,
      by fun_prop⟩
  have e : (⟨equatorCompl D, continuous_equatorCompl D⟩ :
      C(↥(equator 4 ⁻¹' double 4 D)ᶜ, ↥(double 4 D)ᶜ)) = (upperCompl D).comp ι := by
    ext1 y
    apply Subtype.ext
    exact (upper_eq_equator (n := 4) ⟨y.1, sphere_subset_closedBall y.1.2⟩
      (norm_eq_of_mem_sphere y.1)).symm
  rw [e, TopCat.ofHom_comp, Functor.map_comp] at h
  exact surjective_of_comp _ _ h

/-- **A cyclic group of the complement of a slice disc is infinite.** -/
theorem nonempty_mulEquiv_int_of_isCyclic (hD : IsSliceDisc D K') (x : ↥Dᶜ)
    (h : IsCyclic (FundamentalGroup ↥Dᶜ x)) :
    Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ) := by
  have := pathConnectedSpace_compl_of_isSliceDisc hD
  obtain ⟨l⟩ := nonempty_homology_compl_double_addEquiv hD
  have h1 := Infinite.of_surjective _ (l.surjective.comp (surjective_homology_upperCompl hD))
  have h2 := Infinite.of_injective _
    (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x).symm.injective
  have h3 : Infinite (FundamentalGroup ↥Dᶜ x) :=
    .of_surjective (fun g => Additive.ofMul (Abelianization.of g)) QuotientGroup.mk_surjective
  exact ⟨intCyclicMulEquiv.symm⟩

end FurtherProofs.HaydenSundberg

end
