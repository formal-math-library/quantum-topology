/-
The fundamental class of a cylinder over a surface with one boundary circle.
-/
import Canon.HomologyCylinder.Basic
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.SingularHomology.DetectionBoundary
import Canon.Lemmas.SingularHomology.PairExcision
import Canon.Lemmas.TopManifold.BoundaryClass

/-!
# Orientations of cylinders over a surface

Let a compact connected 3-manifold `M` have boundary the union of two embedded copies of
`Σ = Σ_{g,1}` agreeing on `∂Σ` and meeting only there, and let its second homology vanish.  The
difference of the two copies of `[Σ, ∂Σ]` is a class of `H₂(∂M)`, hence the boundary of a class
`z` of `H₃(M, ∂M)`; near an interior point of the top copy `z` is a generator, so it is a
fundamental class, and it has both sign conditions of a homology cylinder.  When the top copy
induces isomorphisms in homology the class is determined by the condition on the top copy alone.

## Main results

* `HomologyCylinder.exists_orientationClass`: the class exists.
* `HomologyCylinder.orientationClass_unique`: it is unique.
* `HomologyCylinder.map_fundamentalClass_eq`: an intertwining homeomorphism preserves it.
* `HomologyCylinder.map_fundamentalClass_eq_of_mapsTo`: it suffices to map the bottom into the
  bottom.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} (S : Surface.OneBoundary g) {M : Type} [TopologicalSpace M]

/-- The identity maps a subset into itself. -/
theorem mapsTo_idMap (A : Set M) : MapsTo (ContinuousMap.id M) A A :=
  fun _ h => h

/-- The identity maps a subset into a larger one. -/
theorem mapsTo_idMap_of_subset {A B : Set M} (h : A ⊆ B) : MapsTo (ContinuousMap.id M) A B :=
  h

/-- The identity maps a difference of subsets into the first. -/
theorem mapsTo_sdiff_left (A B : Set M) : MapsTo (ContinuousMap.id M) (A \ B) A :=
  fun _ h => h.1

/-- The image class of the surface restricted to an interior point of the embedded surface
generates the local homology of the boundary there. -/
theorem span_embeddedClass_restrict [T2Space M] (f : C(S.carrier, M)) (hf : IsEmbedding f)
    {B D : Set M} (hB : B ⊆ manifoldBoundary 3 M) (hD : IsClosed D)
    (hu : range f ∪ D = manifoldBoundary 3 M) (hi : range f ∩ D ⊆ f '' S.boundary)
    (hfB : MapsTo f S.boundary B) (hfD : MapsTo f S.boundary D) {x₀ : S.carrier}
    (hx₀ : x₀ ∉ S.boundary)
    (hm : MapsTo (ContinuousMap.id M) B (manifoldBoundary 3 M \ {f x₀})) :
    Submodule.span ℤ {(relativeHomology.map ℤ (ContinuousMap.id M) hB sdiff_subset
      (mapsTo_idMap _) hm 2).hom (embeddedClass S f B hB
        (mapsTo_univ_of_range_subset S (subset_left_of_union_eq hu)) hfB)} = ⊤ := by
  set Y := manifoldBoundary 3 M with hY
  have hfY : MapsTo f univ Y := mapsTo_univ_of_range_subset S (subset_left_of_union_eq hu)
  have hmf : MapsTo f ({x₀}ᶜ : Set S.carrier) (Y \ {f x₀}) := fun w hw =>
    ⟨hfY (mem_univ w), fun h => hw (hf.injective h)⟩
  have hfac : relativeHomology.map ℤ f (subset_univ S.boundary) hB hfY hfB 2 ≫
      relativeHomology.map ℤ (ContinuousMap.id M) hB sdiff_subset (mapsTo_idMap _) hm 2 =
      relativeHomology.map ℤ (ContinuousMap.id S.carrier) (subset_univ S.boundary)
          (subset_univ ({x₀}ᶜ : Set S.carrier)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val ⟨x₀, hx₀⟩) 2 ≫
        relativeHomology.map ℤ f (subset_univ ({x₀}ᶜ : Set S.carrier)) sdiff_subset hfY hmf 2 := by
    rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
    exact relativeHomology.map_congr ℤ (by ext; rfl) _ _ _ _ _ _ 2
  rw [show (relativeHomology.map ℤ (ContinuousMap.id M) hB sdiff_subset (mapsTo_idMap _) hm 2).hom
      (embeddedClass S f B hB hfY hfB) = _ from congrArg (fun φ => φ.hom S.fundamentalClass) hfac]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine LinearMap.span_singleton_apply_eq_top _ ?_ (S.span_restrict_fundamentalClass hx₀)
  -- `H₂(int Σ | x₀) → H₂(∂M | f x₀)` is an isomorphism, and it factors through the map in question
  let j : C(↥(S.boundary)ᶜ, M) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsEmbedding j := hf.comp IsEmbedding.subtypeVal
  have hjD : ∀ w, j w ∉ D := fun w hw => by
    obtain ⟨v, hv, he⟩ := hi ⟨⟨w.1, rfl⟩, hw⟩
    exact w.2 (hf.injective he ▸ hv)
  have hjA : MapsTo j univ (Y \ D) := fun w _ => ⟨hfY (mem_univ _), hjD w⟩
  have hjB : MapsTo j ({⟨x₀, hx₀⟩}ᶜ : Set ↥(S.boundary)ᶜ) ((Y \ {f x₀}) \ D) := fun w hw =>
    ⟨⟨hfY (mem_univ _), fun h => hw (Subtype.ext (hf.injective h))⟩, hjD w⟩
  have hsurjA : ∀ v ∈ Y \ D, ∃ w, j w = v := by
    rintro v ⟨hv, hvD⟩
    rcases hu.symm ▸ hv with ⟨w, rfl⟩ | h
    · exact ⟨⟨w, fun hw => hvD (hfD hw)⟩, rfl⟩
    · exact absurd h hvD
  have hq : ∀ {A : Set ↥(S.boundary)ᶜ} {A' : Set M} (h : MapsTo j A A'),
      (∀ v ∈ A', ∃ w ∈ A, j w = v) → QuasiIso (singularChainMap ℤ (restrictPair j h)) := by
    intro A A' h hs
    have hemb : IsEmbedding (restrictPair j h) :=
      IsEmbedding.of_comp (restrictPair j h).continuous continuous_subtype_val
        (hj.comp IsEmbedding.subtypeVal)
    have hsurj : Function.Surjective (restrictPair j h) := fun v => by
      obtain ⟨w, hw, he⟩ := hs v v.2
      exact ⟨⟨w, hw⟩, Subtype.ext he⟩
    exact quasiIso_singularChainMap_of_homotopyEquiv ℤ _
      (IsHomeomorph.homeomorph _ (isHomeomorph_iff_isEmbedding_surjective.2
        ⟨hemb, hsurj⟩)).toHomotopyEquiv fun _ => rfl
  have h1 : IsIso (relativeHomology.map ℤ j (subset_univ ({⟨x₀, hx₀⟩}ᶜ : Set ↥(S.boundary)ᶜ))
      (sdiff_subset_sdiff_left sdiff_subset : (Y \ {f x₀}) \ D ⊆ Y \ D) hjA hjB 2) := by
    refine relativeHomology.isIso_map_of_quasiIso ℤ _ _ _ _ _ (hq _ fun v hv => ?_)
      (hq _ fun v hv => ?_) 2
    · obtain ⟨w, hw⟩ := hsurjA v hv
      exact ⟨w, mem_univ _, hw⟩
    · obtain ⟨w, hw⟩ := hsurjA v ⟨hv.1.1, hv.2⟩
      refine ⟨w, fun h => hv.1.2 ?_, hw⟩
      rw [← hw, show w = ⟨x₀, hx₀⟩ from h]
      exact mem_singleton _
  have hxD : f x₀ ∉ D := hjD ⟨x₀, hx₀⟩
  have h2 := relativeHomology.isIso_map_excision ℤ (A := Y) (B := Y \ {f x₀}) (Z := D)
    (O := ({f x₀}ᶜ : Set M)) sdiff_subset isOpen_compl_singleton
    (fun v hv => fun h => hxD ((show v = f x₀ from h) ▸ hD.closure_eq ▸ hv.1))
    (fun v hv => ⟨hv.2, hv.1⟩) 2
  intro t
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map ℤ
    (ContinuousMap.id M) (sdiff_subset_sdiff_left sdiff_subset : (Y \ {f x₀}) \ D ⊆ Y \ D)
    (sdiff_subset : Y \ {f x₀} ⊆ Y) (mapsTo_sdiff_left _ _) (mapsTo_sdiff_left _ _) 2)).2 t
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map ℤ j
    (subset_univ ({⟨x₀, hx₀⟩}ᶜ : Set ↥(S.boundary)ᶜ))
    (sdiff_subset_sdiff_left sdiff_subset : (Y \ {f x₀}) \ D ⊆ Y \ D) hjA hjB 2)).2 a
  refine ⟨(relativeHomology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(S.boundary)ᶜ, S.carrier)) (subset_univ ({⟨x₀, hx₀⟩}ᶜ : Set ↥(S.boundary)ᶜ))
      (subset_univ ({x₀}ᶜ : Set S.carrier)) (mapsTo_univ _ _)
      (mapsTo_val_compl_singleton ⟨x₀, hx₀⟩) 2).hom b, ?_⟩
  rw [← ha, ← hb]
  refine (LinearMap.comp_apply _ _ b).symm.trans (Eq.trans ?_ (LinearMap.comp_apply _ _ b))
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
  refine congrArg (fun φ : relativeHomology ℤ _ _ _ 2 ⟶ relativeHomology ℤ _ _ _ 2 => φ.hom b) ?_
  rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
  exact relativeHomology.map_congr ℤ (by ext; rfl) _ _ _ _ _ _ 2

variable (hM : IsTopologicalManifold 3 M) (plus minus : C(S.carrier, M))
  (hu : range plus ∪ range minus = manifoldBoundary 3 M)
  (he : ∀ x ∈ S.boundary, plus x = minus x)

/-- A class of a pair dies in any pair whose subset contains the image. -/
theorem map_embeddedClass_eq_zero (f : C(S.carrier, M)) {B B' : Set M}
    (hB : B ⊆ manifoldBoundary 3 M) (hB' : B' ⊆ manifoldBoundary 3 M)
    (hf : MapsTo f univ (manifoldBoundary 3 M)) (hfB : MapsTo f S.boundary B)
    (hfB' : range f ⊆ B') (hm : MapsTo (ContinuousMap.id M) B B') :
    (relativeHomology.map ℤ (ContinuousMap.id M) hB hB' (mapsTo_idMap _) hm 2).hom
      (embeddedClass S f B hB hf hfB) = 0 := by
  have h1 : MapsTo f univ B' := fun w _ => hfB' ⟨w, rfl⟩
  have e : relativeHomology.map ℤ f (subset_univ S.boundary) hB hf hfB 2 ≫
      relativeHomology.map ℤ (ContinuousMap.id M) hB hB' (mapsTo_idMap _) hm 2 =
      relativeHomology.map ℤ f (subset_univ S.boundary) (Subset.rfl : B' ⊆ B') h1
          (mapsTo_univ_of_range_subset S hfB' |>.mono_left (subset_univ _)) 2 ≫
        relativeHomology.map ℤ (ContinuousMap.id M) (Subset.rfl : B' ⊆ B') hB'
          (mapsTo_idMap_of_subset hB') (mapsTo_idMap _) 2 := by
    rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
  refine (congrArg (fun φ => φ.hom S.fundamentalClass) e).trans ?_
  have := relativeHomology.subsingleton_of_subset ℤ (Subset.rfl : B' ⊆ B') Subset.rfl 2
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

/-- Moving the subset of a pair carries image classes to image classes. -/
theorem map_embeddedClass (f : C(S.carrier, M)) {B B' : Set M}
    (hB : B ⊆ manifoldBoundary 3 M) (hB' : B' ⊆ manifoldBoundary 3 M)
    (hf : MapsTo f univ (manifoldBoundary 3 M)) (hfB : MapsTo f S.boundary B)
    (hfB' : MapsTo f S.boundary B') (hm : MapsTo (ContinuousMap.id M) B B') :
    (relativeHomology.map ℤ (ContinuousMap.id M) hB hB' (mapsTo_idMap _) hm 2).hom
      (embeddedClass S f B hB hf hfB) = embeddedClass S f B' hB' hf hfB' := by
  unfold embeddedClass
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← relativeHomology.map_comp]
  exact congrArg (fun φ : relativeHomology ℤ _ S.boundary (subset_univ _) 2 ⟶
      relativeHomology ℤ (manifoldBoundary 3 M) B' hB' 2 => φ.hom S.fundamentalClass)
    (relativeHomology.map_congr ℤ (ContinuousMap.id_comp f) _ _ _ _ _ _ 2)

/-- Moving the subset of a pair carries boundary classes to boundary classes. -/
theorem map_boundaryPartClass
    (z : relativeHomology ℤ (univ : Set M) (manifoldBoundary 3 M) (subset_univ _) 3)
    {B B' : Set M} (hB : B ⊆ manifoldBoundary 3 M) (hB' : B' ⊆ manifoldBoundary 3 M)
    (hm : MapsTo (ContinuousMap.id M) B B') :
    (relativeHomology.map ℤ (ContinuousMap.id M) hB hB' (mapsTo_idMap _) hm 2).hom
      (boundaryPartClass z B hB) = boundaryPartClass z B' hB' :=
  congrArg (fun φ => φ.hom ((relativeHomology.boundary ℤ univ (manifoldBoundary 3 M)
    (subset_univ _) 2).hom z)) (relativeHomology.fromAbsolute_comp_map_id ℤ hB hB' (mapsTo_idMap _)
      hm 2)

include hM hu he in
/-- **Existence of the orientation of a cylinder.** Two embedded copies of the surface which make
up the boundary of a compact connected 3-manifold with vanishing second homology are the top and
bottom of a fundamental class with both sign conditions. -/
theorem exists_orientationClass [CompactSpace M] [ConnectedSpace M] (hp : IsEmbedding plus)
    (hi : range plus ∩ range minus = plus '' S.boundary)
    (h2 : Subsingleton ((singularHomologyB ℤ 2).obj (TopCat.of M))) :
    ∃ z : relativeHomology ℤ (univ : Set M) (manifoldBoundary 3 M) (subset_univ _) 3,
      (∃ μ, IsRelativeFundamentalClass μ z) ∧
      boundaryPartClass z (range minus) (subset_right_of_union_eq hu) =
        embeddedClass S plus (range minus) (subset_right_of_union_eq hu)
          (mapsTo_univ_of_range_subset S (subset_left_of_union_eq hu))
          (mapsTo_range_of_eqOn S he) ∧
      boundaryPartClass z (range plus) (subset_left_of_union_eq hu) =
        -embeddedClass S minus (range plus) (subset_left_of_union_eq hu)
          (mapsTo_univ_of_range_subset S (subset_right_of_union_eq hu))
          (mapsTo_range_of_eqOn S fun x hx => (he x hx).symm) := by
  have : T2Space M := hM.t2Space
  set Y := manifoldBoundary 3 M with hY
  set C : Set M := plus '' S.boundary with hC
  have hpY : MapsTo plus univ Y := mapsTo_univ_of_range_subset S (subset_left_of_union_eq hu)
  have hmY : MapsTo minus univ Y := mapsTo_univ_of_range_subset S (subset_right_of_union_eq hu)
  have hCY : C ⊆ Y := (image_subset_range _ _).trans (subset_left_of_union_eq hu)
  have hpC : MapsTo plus S.boundary C := mapsTo_image _ _
  have hmC : MapsTo minus S.boundary C := fun w hw => ⟨w, hw, he w hw⟩
  have hCm : MapsTo (ContinuousMap.id M) C (range minus) := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨w, (he w hw).symm⟩
  have hCp : MapsTo (ContinuousMap.id M) C (range plus) := fun _ h => image_subset_range _ _ h
  -- the difference of the two copies is absolute
  have hbd : (relativeHomology.boundary ℤ Y C hCY 1).hom (embeddedClass S plus C hCY hpY hpC -
      embeddedClass S minus C hCY hmY hmC) = 0 := by
    have e : restrictPair plus hpC = restrictPair minus hmC :=
      ContinuousMap.ext fun w => Subtype.ext (he w.1 w.2)
    have e1 := congrArg (fun φ => φ.hom S.fundamentalClass)
      (relativeHomology.boundary_naturality ℤ plus (subset_univ S.boundary) hCY hpY hpC 1)
    have e2 := congrArg (fun φ => φ.hom S.fundamentalClass)
      (relativeHomology.boundary_naturality ℤ minus (subset_univ S.boundary) hCY hmY hmC 1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2
    rw [map_sub, sub_eq_zero]
    exact e1.symm.trans ((congrArg (fun r => (HomologicalComplex.homologyMap
      (singularChainMap ℤ r) 1).hom ((relativeHomology.boundary ℤ univ S.boundary
        (subset_univ _) 1).hom S.fundamentalClass)) e).trans e2)
  obtain ⟨c, hc⟩ := (relativeHomology.boundary_eq_zero_iff ℤ Y C hCY 1 _).1 hbd
  obtain ⟨z, hz⟩ := relativeHomology.surjective_boundary (R := ℤ) (subset_univ Y) 2
    ((subsingleton_homology_univ_iff 2).2 h2) c
  have hpart : ∀ {B : Set M} (hB : B ⊆ Y) (hm : MapsTo (ContinuousMap.id M) C B),
      boundaryPartClass z B hB =
        (relativeHomology.map ℤ (ContinuousMap.id M) hCY hB (mapsTo_idMap _) hm 2).hom
          (embeddedClass S plus C hCY hpY hpC - embeddedClass S minus C hCY hmY hmC) := by
    intro B hB hm
    rw [← hc, ← map_boundaryPartClass z hCY hB hm]
    unfold boundaryPartClass
    rw [hz]
  refine ⟨z, ?_, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := S.exists_notMem_boundary
    obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hM
    let τ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let y : ↥(boundary 3 M) := ⟨plus x₀, hpY (mem_univ _)⟩
    have hx : k (y, τ) ∉ boundary 3 M := fun h => by
      have := congrArg Subtype.val (hkY y τ h)
      norm_num [τ] at this
    have hYc : IsClosed (boundary 3 M) :=
      isClosed_boundary_of_forall_exists_chart fun w => hM.exists_halfSpace_chart w
    have hDc : IsClosed (range minus) := (isCompact_range minus.continuous).isClosed
    have hx₀m : plus x₀ ∉ range minus := fun h => by
      obtain ⟨w, hw, e⟩ := hi.subset ⟨⟨x₀, rfl⟩, h⟩
      exact hx₀ (hp.injective e ▸ hw)
    have hgen : Submodule.span ℤ {(relativeHomology.fromAbsolute ℤ Y (Y \ {(y : M)})
        sdiff_subset 2).hom
          ((relativeHomology.boundary ℤ univ Y (subset_univ _) 2).hom z)} = ⊤ := by
      have hmY' : MapsTo (ContinuousMap.id M) C (Y \ {plus x₀}) := fun w hw =>
        ⟨hCY hw, fun h => by
          obtain ⟨v, hv, e⟩ := hw
          exact hx₀ (hp.injective (e.trans h) ▸ hv)⟩
      have e := hpart (B := Y \ {plus x₀}) sdiff_subset hmY'
      rw [map_sub] at e
      have hzero : (relativeHomology.map ℤ (ContinuousMap.id M) hCY
          (sdiff_subset : Y \ {plus x₀} ⊆ Y) (mapsTo_idMap _) hmY' 2).hom
            (embeddedClass S minus C hCY hmY hmC) = 0 :=
        map_embeddedClass_eq_zero S minus hCY sdiff_subset hmY hmC
          (fun w hw => ⟨subset_right_of_union_eq hu hw,
            fun h => hx₀m ((show w = plus x₀ from h) ▸ hw)⟩)
          hmY'
      rw [hzero, sub_zero] at e
      show Submodule.span ℤ {boundaryPartClass z (Y \ {plus x₀}) sdiff_subset} = ⊤
      rw [e]
      exact span_embeddedClass_restrict S plus hp hCY hDc hu hi.le hpC
        (fun w hw => ⟨w, (he w hw).symm⟩) hx₀ hmY'
    have hall := span_pairRestriction_eq_top_of_isPreconnected ℤ hM hYc
      (isPreconnected_compl_boundary hM) z hx
      (span_pairRestriction_collar_eq_top ℤ hk hk0 hop 2 z y rfl hx hgen)
    obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top
      (B := manifoldBoundary 3 M) hYc z fun x => hall x.1 x.2
    exact ⟨μ, fun x => (hμ x).symm⟩
  · rw [hpart _ hCm, map_sub, map_embeddedClass_eq_zero S minus hCY _ hmY hmC Subset.rfl hCm,
      sub_zero, map_embeddedClass]
  · rw [hpart _ hCp, map_sub, map_embeddedClass_eq_zero S plus hCY _ hpY hpC Subset.rfl hCp,
      zero_sub, map_embeddedClass]

/-- An embedding of the surface which induces isomorphisms in homology kills the homology of the
target in degrees two and three. -/
theorem subsingleton_homology_of_isIso
    (hiso : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom plus))) :
    Subsingleton ((singularHomologyB ℤ 2).obj (TopCat.of M)) ∧
      Subsingleton ((singularHomologyB ℤ 3).obj (TopCat.of M)) := by
  have h2 := S.subsingleton_homology_two
  have h3 := S.subsingleton_homology_three
  have := hiso 2
  have := hiso 3
  exact ⟨(ConcreteCategory.bijective_of_isIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom plus))).2.subsingleton
      (α := ↥((singularHomologyB ℤ 2).obj (TopCat.of S.carrier))),
    (ConcreteCategory.bijective_of_isIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom plus))).2.subsingleton
      (α := ↥((singularHomologyB ℤ 3).obj (TopCat.of S.carrier)))⟩

/-- **Uniqueness of the orientation.** The boundary part on the bottom copy determines the class
when the bottom is an embedded surface and the third homology vanishes. -/
theorem orientationClass_unique (hm : IsEmbedding minus)
    (h3 : Subsingleton ((singularHomologyB ℤ 3).obj (TopCat.of M)))
    {z z' : relativeHomology ℤ (univ : Set M) (manifoldBoundary 3 M) (subset_univ _) 3}
    (hD : range minus ⊆ manifoldBoundary 3 M)
    (h : boundaryPartClass z (range minus) hD = boundaryPartClass z' (range minus) hD) :
    z = z' := by
  have h0 : (relativeHomology.fromAbsolute ℤ (manifoldBoundary 3 M) (range minus) hD 2).hom
      ((relativeHomology.boundary ℤ univ (manifoldBoundary 3 M) (subset_univ _) 2).hom (z - z')) =
        0 := by
    rw [map_sub, map_sub]
    exact sub_eq_zero.2 h
  obtain ⟨v, hv⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _ hD 2 _).1 h0
  have := subsingleton_homology_range hm 2 S.subsingleton_homology_two
  rw [Subsingleton.elim v 0, map_zero] at hv
  obtain ⟨w, hw⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ _ 2 _).1 hv.symm
  have := (subsingleton_homology_univ_iff (X := M) 3).2 h3
  rw [Subsingleton.elim w 0, map_zero] at hw
  exact sub_eq_zero.1 hw.symm

variable {S}

/-- A homeomorphism which matches the top ends and maps the bottom into the bottom preserves the
orientation. -/
theorem map_fundamentalClass_eq_of_mapsTo {P Q : HomologyCylinder S}
    (h : P.carrier ≃ₜ Q.carrier) (hp : ∀ x, h (P.plus x) = Q.plus x)
    (hA : MapsTo (h : C(P.carrier, Q.carrier)) (manifoldBoundary 3 P.carrier)
      (manifoldBoundary 3 Q.carrier))
    (hB : MapsTo (h : C(P.carrier, Q.carrier)) (range P.minus) (range Q.minus)) :
    (relativeHomology.map ℤ (h : C(P.carrier, Q.carrier)) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) hA 3).hom P.fundamentalClass = Q.fundamentalClass := by
  refine orientationClass_unique S Q.minus Q.isEmbedding_minus
    (subsingleton_homology_of_isIso S Q.plus Q.isIso_plus).2
    (subset_right_of_union_eq Q.range_union_range) ?_
  rw [Q.orientation_plus]
  have hPm := subset_right_of_union_eq P.range_union_range
  have hQm := subset_right_of_union_eq Q.range_union_range
  have e : (relativeHomology.map ℤ (h : C(P.carrier, Q.carrier)) hPm hQm hA hB 2).hom
      (boundaryPartClass P.fundamentalClass (range P.minus) hPm) =
      boundaryPartClass ((relativeHomology.map ℤ (h : C(P.carrier, Q.carrier)) (subset_univ _)
        (subset_univ _) (mapsTo_univ _ _) hA 3).hom P.fundamentalClass) (range Q.minus) hQm := by
    unfold boundaryPartClass
    refine (congrArg (fun φ => φ.hom ((relativeHomology.boundary ℤ univ
      (manifoldBoundary 3 P.carrier) (subset_univ _) 2).hom P.fundamentalClass))
      (relativeHomology.fromAbsolute_naturality ℤ (h : C(P.carrier, Q.carrier)) hPm hQm hA hB
        2)).trans ?_
    exact congrArg _ (congrArg (fun φ => φ.hom P.fundamentalClass)
      (relativeHomology.boundary_naturality ℤ (h : C(P.carrier, Q.carrier))
        (subset_univ (manifoldBoundary 3 P.carrier)) (subset_univ _) (mapsTo_univ _ _) hA 2))
  rw [← e, P.orientation_plus]
  unfold embeddedClass
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← relativeHomology.map_comp]
  exact congrArg (fun φ : relativeHomology ℤ _ S.boundary (subset_univ _) 2 ⟶
      relativeHomology ℤ (manifoldBoundary 3 Q.carrier) (range Q.minus) hQm 2 =>
        φ.hom S.fundamentalClass)
    (relativeHomology.map_congr ℤ (f := (h : C(P.carrier, Q.carrier)).comp P.plus) (g := Q.plus)
      (ContinuousMap.ext fun x => hp x) _ _ _ _ _ _ 2)

/-- **An intertwining homeomorphism preserves the orientation**: it carries the fundamental class
to the fundamental class. -/
theorem map_fundamentalClass_eq {P Q : HomologyCylinder S} (h : P.carrier ≃ₜ Q.carrier)
    (hp : ∀ x, h (P.plus x) = Q.plus x) (hm : ∀ x, h (P.minus x) = Q.minus x) :
    (relativeHomology.map ℤ (h : C(P.carrier, Q.carrier)) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) (mapsTo_manifoldBoundary h hp hm) 3).hom P.fundamentalClass =
      Q.fundamentalClass :=
  map_fundamentalClass_eq_of_mapsTo h hp _ fun _ ⟨x, hx⟩ => ⟨x, hx ▸ (hm x).symm⟩

end HomologyCylinder
