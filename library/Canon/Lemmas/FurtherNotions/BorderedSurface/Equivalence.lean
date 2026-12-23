/-
The category of ribbon diagrams of a surface with boundary is that of its interior.
-/
import Canon.Lemmas.FurtherNotions.BorderedSurface.Interior

/-!
# The category of a surface with boundary and of its interior

For a surface with compact boundary the inclusion of the interior induces an equivalence of the
categories of ribbon diagrams.

## Main definitions

* `FurtherNotions.BorderedSurface.interiorFunctor`: the functor from the category of the interior.

## Main statements

* `FurtherNotions.BorderedSurface.isEquivalence_interiorFunctor`: it is an equivalence.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open RibbonGraphB
open FurtherNotions.CouponTurn
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace FurtherNotions.BorderedSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Set M}

/-! ### Isotopy classes -/

omit [IsOrientedAtlas M] [T2Space M] in
/-- The surface lies in the closure of its interior. -/
theorem subset_closure_interior
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p) :
    S ⊆ closure (interior S) := by
  intro p hp
  by_cases hi : p ∈ interior S
  · exact subset_closure hi
  obtain ⟨χ, hχS, rfl⟩ := hχ p ⟨hp, hi⟩
  have h0 : (0 : ℝ × ℝ) ∈ closure {q : ℝ × ℝ | 0 < q.1} := by
    rw [show {q : ℝ × ℝ | 0 < q.1} = Ioi 0 ×ˢ univ by ext; simp, closure_prod_eq, closure_Ioi]
    simp
  exact map_mem_closure χ.contMDiff.continuous h0 fun q hq => hχS.mem_interior_iff.2 hq

/-- Diagrams of the surface with the same ribbons and the same coupons, up to the parameters of the
coupons, are isomorphic. -/
theorem isomorphic_of_forgetParameters_eq (hS : S ⊆ closure (interior S)) {X Y : BoundaryIn S C}
    {T T' : DiagramIn X Y} (h : forgetParameters T.1.figure = forgetParameters T'.1.figure) :
    T.Isomorphic T' := by
  by_cases hU : ∃ p, p ∈ interior S
  · obtain ⟨p, hp⟩ := hU
    obtain ⟨B, hB, hBS⟩ := exists_threeBall_of_mem (V := Opens.interior S) hp
    exact .rel _ _ (.inl ⟨fun _ q => q, contMDiff_snd, fun _ => rfl, ⟨∅, ⟨isOpen_empty,
      empty_subset _, B, hB, hBS.trans (prod_mono (closure_mono interior_subset) Subset.rfl),
      by simp⟩, fun _ _ _ => rfl⟩, fun _ _ => ⟨injOn_id _, T,
        (SurfaceFigure.mapSpace_id _).symm⟩,
      h.symm.trans (congrArg _ (SurfaceFigure.mapSpace_id _).symm)⟩)
  · have hS0 : S ⊆ (⊥ : Opens M) := by
      rw [eq_empty_of_forall_notMem (not_exists.1 hU), closure_empty] at hS
      exact hS
    have e := congrArg (SurfaceDiagram.inclusion le_top) (Checks.SkeinCategory.eq_of_forall_notMem
      (U := ⊥) (fun _ => id) (extend hS0 T) (extend hS0 T'))
    obtain rfl : T = T' := Subtype.ext e
    exact .refl _

/-- Diagrams of the interior that are isotopic in the surface are isotopic in the interior. -/
theorem isomorphic_of_toIn (hc : IsCompact (S \ interior S))
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (Opens.interior S) C}
    {T T' : SurfaceDiagram (Opens.interior S) A B}
    (h : (T.toIn interior_subset).Isomorphic (T'.toIn interior_subset)) : T.Isomorphic T' := by
  obtain ⟨F, hF, hFS⟩ := exists_isInward hc hχ
  let V : Opens M := ⟨F 1 ⁻¹' interior S,
    isOpen_interior.preimage (hF.isotopy.contMDiff_apply 1).continuous⟩
  have hSV : S ⊆ V := hFS
  exact isomorphic_of_inclusion hF.isotopy hF.zero (fun t p => hF.mem_interior t) (fun p hp => hp)
    (fun p hp => hSV (interior_subset hp)) (isomorphic_extend hSV h)

/-- Diagrams of the surface between objects of the interior are isotopic to diagrams of the
interior. -/
theorem exists_isomorphic_toIn
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (Opens.interior S) C}
    (E : DiagramIn (A.toIn (interior_subset (s := S))) (B.toIn interior_subset)) :
    ∃ T : SurfaceDiagram (Opens.interior S) A B, E.Isomorphic (T.toIn interior_subset) := by
  obtain ⟨E', h, hE'⟩ := exists_isomorphic_inside hχ A.mem_surface B.mem_surface E
  obtain ⟨T, hT⟩ := E'.1.exists_figure_eq_of_pts (U := Opens.interior S) A B rfl rfl hE'
  exact ⟨T, h.trans _ _ _ (isomorphic_of_forgetParameters_eq (subset_closure_interior hχ)
    (congrArg _ hT.symm))⟩

/-! ### The presented categories -/

/-- The functor from the interior is full, as diagrams are moved into the interior. -/
theorem full_fromOpen
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p) :
    (fromOpen (U := Opens.interior S) interior_subset C).Full where
  map_surjective {X Y} g := by
    obtain ⟨X, rfl⟩ := StackSystem.obj_bijective.2 X
    obtain ⟨Y, rfl⟩ := StackSystem.obj_bijective.2 Y
    obtain ⟨T, rfl⟩ := StackSystem.exists_eq_homMk (S := inSystem S C) exists_isStack_in
      DiagramIn.exists_isVertical (A := X.toIn interior_subset) (B := Y.toIn interior_subset) g
    obtain ⟨D, h⟩ := exists_isomorphic_toIn hχ T
    exact ⟨(surfaceSystem _ C).homMk D, (fromOpen_map_homMk interior_subset D).trans
      (StackSystem.homMk_eq_of_iso h).symm⟩

/-- The functor from the interior reaches every object up to isomorphism. -/
theorem essSurj_fromOpen
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p) :
    (fromOpen (U := Opens.interior S) interior_subset C).EssSurj where
  mem_essImage Y := by
    obtain ⟨Y, rfl⟩ := StackSystem.obj_bijective.2 Y
    obtain ⟨X, ⟨e⟩, hX⟩ := exists_iso_inside hχ Y
    exact ⟨(surfaceSystem _ C).obj (X.1.restrict (Opens.interior S) hX), ⟨e.symm⟩⟩

/-- The functor from the interior of a surface with compact boundary is faithful. -/
theorem faithful_fromOpen (hc : IsCompact (S \ interior S))
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p) :
    (fromOpen (U := Opens.interior S) interior_subset C).Faithful where
  map_injective {X Y} a b h := by
    obtain ⟨F, hF, hFS⟩ := exists_isInward hc hχ
    let V : Opens M := ⟨F 1 ⁻¹' interior S,
      isOpen_interior.preimage (hF.isotopy.contMDiff_apply 1).continuous⟩
    have hSV : S ⊆ V := hFS
    have hL := Checks.SkeinCategory.surfaceSystem_laws (Opens.interior S) C
    obtain ⟨X, rfl⟩ := StackSystem.obj_bijective.2 X
    obtain ⟨Y, rfl⟩ := StackSystem.obj_bijective.2 Y
    obtain ⟨D, rfl⟩ := StackSystem.exists_eq_homMk hL.exists_isStack hL.exists_isUnit a
    obtain ⟨D', rfl⟩ := StackSystem.exists_eq_homMk hL.exists_isStack hL.exists_isUnit b
    have h1 : (surfaceSystem V C).homMk (extend hSV (D.toIn interior_subset)) =
        (surfaceSystem V C).homMk (extend hSV (D'.toIn interior_subset)) :=
      congrArg (toOpen hSV C).map h
    have h2 := (Relation.EqvGen.is_equivalence _).eqvGen_iff.1
      ((StackSystem.homMk_eq_homMk_iff (Checks.SkeinCategory.surfaceSystem_laws V C) _ _).1 h1)
    exact StackSystem.homMk_eq_of_iso (S := surfaceSystem _ C) (isomorphic_of_inclusion hF.isotopy
      hF.zero (fun t p => hF.mem_interior t) (fun p hp => hp)
      (fun p hp => hSV (interior_subset hp)) h2)

/-! ### Linear combinations -/

section Free

variable (k : Type w) [CommRing k] {𝒞 : Type*} [Category 𝒞] {𝒟 : Type*} [Category 𝒟] (F : 𝒞 ⥤ 𝒟)

set_option backward.isDefEq.respectTransparency false in
instance [F.Faithful] : (freeFunctor k F).Faithful where
  map_injective h := Finsupp.mapDomain_injective F.map_injective h

set_option backward.isDefEq.respectTransparency false in
instance [F.Full] : (freeFunctor k F).Full where
  map_surjective := Finsupp.mapDomain_surjective F.map_surjective

set_option backward.isDefEq.respectTransparency false in
instance [F.EssSurj] : (freeFunctor k F).EssSurj where
  mem_essImage Y := ⟨Free.of k (F.objPreimage Y),
    ⟨(Free.embedding k 𝒟).mapIso (F.objObjPreimageIso Y)⟩⟩

end Free

variable (k : Type w) [CommRing k]

/-- The functor from the category of ribbon diagrams of the interior of the surface `S` to that of
`S`: objects and diagrams of the interior are objects and diagrams of `S`. -/
def interiorFunctor (S : Set M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : SurfaceRibbonCat k (Opens.interior S) C ⥤ RibbonCatIn k S C :=
  freeFunctor k (fromOpen interior_subset C)

/-- **A surface and its interior.** For a surface with compact boundary the functor from the
category of ribbon diagrams of the interior is an equivalence. -/
theorem isEquivalence_interiorFunctor (hc : IsCompact (S \ interior S))
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p) :
    (interiorFunctor k S C).IsEquivalence := by
  have := full_fromOpen (C := C) hχ
  have := essSurj_fromOpen (C := C) hχ
  have := faithful_fromOpen (C := C) hc hχ
  exact ({ } : (freeFunctor k (fromOpen (U := Opens.interior S) interior_subset C)).IsEquivalence)

/-- The functor from the category of the interior sends a diagram to the same diagram. -/
theorem interiorFunctor_map_toHom {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (Opens.interior S) C}
    (T : SurfaceDiagram (Opens.interior S) A B) :
    (interiorFunctor k S C).map (X := SurfaceRibbonCat.of k A) (Y := SurfaceRibbonCat.of k B)
      (T.toHom k) = (T.toIn interior_subset).toHom k :=
  freeFunctor_map_embedding k (fromOpen (U := Opens.interior S) interior_subset C)
    ((surfaceSystem _ C).homMk T)

instance : (interiorFunctor k S C).Additive :=
  inferInstanceAs (freeFunctor k (fromOpen (U := Opens.interior S) interior_subset C)).Additive

instance : (interiorFunctor k S C).Linear k :=
  inferInstanceAs ((freeFunctor k (fromOpen (U := Opens.interior S) interior_subset C)).Linear k)

end FurtherNotions.BorderedSurface

end
