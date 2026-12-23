/-
The fundamental class of the closure generates the local homology at every point.
-/
import Canon.Lemmas.HomologyCylinder.ClosureLocal
import Canon.Lemmas.HomologyCylinder.Stallings
import Canon.Lemmas.SingularHomology.DetectionBoundary
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.TopManifold.CollarRestriction
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.RelativeFundamentalClass

/-!
# The closure class generates the local homology

Off the image `S'` of `∂M` the quotient map is an open embedding of the interior of `M`, so there
a closure class restricts to the generator given by the orientation of `M`.  The closure is
connected and has no boundary, so the same holds at every point.

## Main results

* `HomologyCylinder.IsClosureClass.restrict_eq_of_interior`: at the image of an interior point of
  `M` the closure class restricts to the orientation of `M`.
* `HomologyCylinder.IsClosureClass.span_restrict_eq_top`: the image of the closure class in
  `H₃(M̂, M̂ ∖ y)` is a generator for every point `y`.
-/

open CategoryTheory AlgebraicTopology TopManifold Set Topology

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

variable {M}

/-- The interior minus a point goes into the closure minus the image of the point. -/
theorem mapsTo_interiorToClosure_compl_singleton (x : ↥(manifoldBoundary 3 M.carrier)ᶜ) :
    MapsTo M.interiorToClosure ({x}ᶜ : Set ↥(manifoldBoundary 3 M.carrier)ᶜ)
      ({M.toClosure x}ᶜ : Set M.Closure) :=
  fun _ hb h => hb (M.isOpenEmbedding_toClosure_interior.injective h)

/-- Off the image of the boundary a closure class restricts to the orientation of the
cylinder. -/
theorem IsClosureClass.restrict_eq_of_interior
    {w : (singularHomologyB ℤ 3).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w)
    {μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 M.carrier)ᶜ}
    (hμ : IsRelativeFundamentalClass μ M.fundamentalClass)
    (x : ↥(manifoldBoundary 3 M.carrier)ᶜ) :
    (relativeHomology.fromAbsolute ℤ univ ({M.toClosure x}ᶜ : Set M.Closure)
      (subset_univ _) 3).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(M.Closure, (univ : Set M.Closure)))) 3).hom
          w) =
    (relativeHomology.map ℤ M.interiorToClosure (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
      (mapsTo_interiorToClosure_compl_singleton x) 3).hom (μ.toFun x).val := by
  have hS : MapsTo (ContinuousMap.id M.Closure) (M.toClosure '' manifoldBoundary 3 M.carrier)
      {M.toClosure x}ᶜ := by
    rintro _ ⟨b, hb, rfl⟩ h
    exact x.2 ((M.eq_of_toClosure_eq x.2 (mem_singleton_iff.1 h).symm) ▸ hb)
  have hx : MapsTo M.toClosure ({(x : M.carrier)}ᶜ : Set M.carrier)
      ({M.toClosure x}ᶜ : Set M.Closure) :=
    fun b hb h => hb (M.eq_of_toClosure_eq x.2 (mem_singleton_iff.1 h).symm)
  have e1 := congrArg (fun F => F.hom ((HomologicalComplex.homologyMap (singularChainMap ℤ
      (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(M.Closure, (univ : Set M.Closure)))) 3).hom w))
    (relativeHomology.fromAbsolute_comp_map_id ℤ
      (subset_univ (M.toClosure '' manifoldBoundary 3 M.carrier))
      (subset_univ ({M.toClosure x}ᶜ : Set M.Closure)) (mapsTo_univ _ _) hS 3)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
  refine e1.symm.trans ((congrArg _ hw).trans ?_)
  have e2 := congrArg (fun F => F.hom M.fundamentalClass)
    (relativeHomology.map_comp_map_eq ℤ M.toClosure (ContinuousMap.id M.Closure)
    (ContinuousMap.id M.carrier) M.toClosure rfl (subset_univ (manifoldBoundary 3 M.carrier))
    (subset_univ (M.toClosure '' manifoldBoundary 3 M.carrier))
    (subset_univ ({(x : M.carrier)}ᶜ : Set M.carrier))
    (subset_univ ({M.toClosure x}ᶜ : Set M.Closure))
    (mapsTo_univ _ _) (mapsTo_image _ _) (mapsTo_univ _ _) hS (mapsTo_univ _ _)
    (mapsTo_id_compl_singleton_val x) (mapsTo_univ _ _) hx 3)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e2
  refine e2.trans ((congrArg _ (hμ x)).trans ?_)
  exact (congrArg (fun F => F.hom (μ.toFun x).val) (relativeHomology.map_comp ℤ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary 3 M.carrier)ᶜ, M.carrier))
    M.toClosure (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary 3 M.carrier)ᶜ))
    (subset_univ ({(x : M.carrier)}ᶜ : Set M.carrier))
    (subset_univ ({M.toClosure x}ᶜ : Set M.Closure)) (mapsTo_univ _ _)
    (mapsTo_val_compl_singleton x) (mapsTo_univ _ _) hx 3)).symm

/-- Off the image of the boundary a closure class restricts to a generator. -/
theorem IsClosureClass.span_restrict_eq_top_of_interior
    {w : (singularHomologyB ℤ 3).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w)
    (x : ↥(manifoldBoundary 3 M.carrier)ᶜ) :
    Submodule.span ℤ {(relativeHomology.fromAbsolute ℤ univ ({M.toClosure x}ᶜ : Set M.Closure)
      (subset_univ _) 3).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(M.Closure, (univ : Set M.Closure)))) 3).hom
          w)} = ⊤ := by
  have := M.t2Space_closure
  obtain ⟨μ, hμ⟩ := M.exists_orientation
  rw [hw.restrict_eq_of_interior hμ x]
  exact LinearMap.span_singleton_apply_eq_top _
    (homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ M.interiorToClosure
      M.isOpenEmbedding_toClosure_interior x isClosed_singleton
      (mapsTo_interiorToClosure_compl_singleton x) 3).2 (μ.toFun x).span_eq_top

/-- **A closure class is a fundamental class of the closure**: its image in the local homology
at every point is a generator. -/
theorem IsClosureClass.span_restrict_eq_top
    {w : (singularHomologyB ℤ 3).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w)
    (y : M.Closure) :
    Submodule.span ℤ {(relativeHomology.fromAbsolute ℤ univ ({y}ᶜ : Set M.Closure)
      (subset_univ _) 3).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(M.Closure, (univ : Set M.Closure)))) 3).hom
          w)} = ⊤ := by
  have := M.pathConnectedSpace_carrier
  have hc := isClosedManifold_iff_isTopologicalManifold.1 M.isClosedManifold_closure
  have : ConnectedSpace M.Closure :=
    M.toClosure_surjective.connectedSpace M.toClosure.continuous
  obtain ⟨x, hx⟩ := (dense_compl_boundary_of_forall_exists_chart
    fun w => M.isTopologicalManifold.exists_halfSpace_chart w).nonempty
  set u := (HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(M.Closure, (univ : Set M.Closure)))) 3).hom w
  have hN : ∀ z, z ∉ boundary 3 M.Closure := fun z h => notMem_empty z (hc.2.2 ▸ h)
  have key : ∀ z, (pairRestriction ℤ (boundary 3 M.Closure) z (hN z)).hom
      ((relativeHomology.fromAbsolute ℤ univ (boundary 3 M.Closure) (subset_univ _) 3).hom u) =
      (relativeHomology.fromAbsolute ℤ univ ({z}ᶜ : Set M.Closure) (subset_univ _) 3).hom u :=
    fun z => congrArg (fun F => F.hom u) (relativeHomology.fromAbsolute_comp_map_id ℤ
      (subset_univ (boundary 3 M.Closure)) (subset_univ ({z}ᶜ : Set M.Closure)) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val ⟨z, hN z⟩) 3)
  have h₀ := hw.span_restrict_eq_top_of_interior ⟨x, hx⟩
  rw [← key] at h₀ ⊢
  refine span_pairRestriction_eq_top_of_isPreconnected ℤ hc.1 ?_ ?_ _ (hN _) h₀ y (hN y)
  · rw [hc.2.2]; exact isClosed_empty
  · rw [hc.2.2, compl_empty]; exact isPreconnected_univ

end HomologyCylinder
