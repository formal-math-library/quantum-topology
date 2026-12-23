import Canon.Lemmas.Knot.ConormalSheaf.SplitExtension
import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk

/-!
# Maps between sheaves on a closed subset and on its complement

Let `G` be a sheaf that is supported in an open subspace `U` and `N` a sheaf that is supported in
the complement. There are no maps from `N` to `G`, and no maps from `G` to `N` in any degree. The
extensions of `N` by `G` are the maps from `N` to the cokernel of `G → j_* j^* G`.
-/

universe w u

open CategoryTheory Limits Topology DerivedCategory

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} {j : X ⟶ Y}

/-- The restriction of a sheaf to a subspace off its support vanishes. -/
theorem IsSupportedIn.isZero_pullback {N : TopCat.Sheaf (ModuleCat.{u} R) Y}
    (hN : IsSupportedIn (Set.range j)ᶜ N) : IsZero ((Sheaf.pullback (ModuleCat.{u} R) j).obj N) :=
  isZero_of_isSupportedIn_empty ((hN.pullback j).mono fun x hx ↦ hx ⟨x, rfl⟩)

/-- A sheaf that is supported in a subspace embeds into the direct image of its restriction. -/
theorem IsSupportedIn.mono_unit {G : TopCat.Sheaf (ModuleCat.{u} R) Y}
    (hG : IsSupportedIn (Set.range j) G) :
    Mono ((pullbackPushforwardAdjunction (ModuleCat.{u} R) j).unit.app G) := by
  let adj := pullbackPushforwardAdjunction (ModuleCat.{u} R) j
  refine (Presheaf.mono_iff_stalk_mono (adj.unit.app G)).2 fun y ↦ ?_
  by_cases hy : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hy
    have h : IsSplitMono ((Sheaf.pullback (ModuleCat.{u} R) j).map (adj.unit.app G)) :=
      .mk' ⟨_, adj.left_triangle_components G⟩
    exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (pullbackStalkIso j x) (.mk (adj.unit.app G)))).1
      (inferInstanceAs (Mono ((moduleStalk R x).map
        ((Sheaf.pullback (ModuleCat.{u} R) j).map (adj.unit.app G)))))
  · exact (hG y hy).mono _

/-- A sheaf that is supported off a subspace has no maps to sheaves that are supported there. -/
theorem IsSupportedIn.hom_eq_zero {N G : TopCat.Sheaf (ModuleCat.{u} R) Y}
    (hN : IsSupportedIn (Set.range j)ᶜ N) (hG : IsSupportedIn (Set.range j) G) (f : N ⟶ G) :
    f = 0 :=
  have := hG.mono_unit
  zero_of_comp_mono ((pullbackPushforwardAdjunction (ModuleCat.{u} R) j).unit.app G)
    (((pullbackPushforwardAdjunction (ModuleCat.{u} R) j).homEquiv N _).symm.injective
      (hN.isZero_pullback.eq_of_src _ _))

section

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) Y)]

/-- **Extensions across a closed subset.** Let `G` be supported in an open subspace and `N` in its
complement. The maps from `N` to the cokernel of `G → j_* j^* G` are the maps of degree one from `N`
to `G`, by composition with the connecting map. -/
theorem IsSupportedIn.comp_unitδ_bijective {N : TopCat.Sheaf (ModuleCat.{u} R) Y}
    (hN : IsSupportedIn (Set.range j)ᶜ N) (G : TopCat.Sheaf (ModuleCat.{u} R) Y)
    [Mono ((pullbackPushforwardAdjunction (ModuleCat.{u} R) j).unit.app G)] :
    Function.Bijective fun f : N ⟶
        (pullbackPushforwardAdjunction (ModuleCat.{u} R) j).unitCokernel.obj G ↦
      (singleFunctor _ 0).map f ≫ (pullbackPushforwardAdjunction (ModuleCat.{u} R) j).unitδ G :=
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) j).comp_unitδ_bijective hN.isZero_pullback

end

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- A sheaf that is supported in an open subspace has no maps of any degree to sheaves that are
supported in the complement. -/
theorem IsSupportedIn.shift_hom_eq_zero (hj : IsOpenEmbedding j)
    {G N : TopCat.Sheaf (ModuleCat.{u} R) Y} (hG : IsSupportedIn (Set.range j) G)
    (hN : IsSupportedIn (Set.range j)ᶜ N) {i : ℤ}
    (f : (singleFunctor _ 0).obj G ⟶ ((singleFunctor _ 0).obj N)⟦i⟧) : f = 0 := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  have hG' : HasStalksIn (Set.range j) ((singleFunctor _ 0).obj G) := fun y hy ↦
    ((singleFunctor _ 0).map_isZero (hG y hy)).of_iso
      (((moduleStalk R y).mapDerivedCategorySingleFunctor 0).app G)
  have hN' : IsZero ((derivedPullback R j).obj (((singleFunctor _ 0).obj N)⟦i⟧)) :=
    ((shiftFunctor _ i).map_isZero ((singleFunctor _ 0).map_isZero hN.isZero_pullback)).of_iso
      (((derivedPullback R j).commShiftIso i).app _ ≪≫ (shiftFunctor _ i).mapIso
        (((Sheaf.pullback (ModuleCat.{u} R) j).mapDerivedCategorySingleFunctor 0).app N))
  exact (derivedPullback_map_bijective hj hG').1 (hN'.eq_of_tgt _ _)

end TopCat.Sheaf.Microlocal
