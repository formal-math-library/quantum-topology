/-
Boundary circles of boundary-incompressible surfaces in the exterior of the unknot.
-/
import Canon.Lemmas.Knot.TorusCoordCurve
import Canon.Lemmas.Knot.UnknotExteriorMaps
import Canon.Lemmas.Knot.UnknotExteriorPaths
import Canon.Lemmas.Manifold3.TubularBoundaryLoop
import Canon.Lemmas.Manifold3.TwoSidedCollapse
import Canon.Lemmas.Surface.TorusDoubleCurve

/-!
# Boundary circles of surfaces in the exterior of the unknot

The exterior of the unknot is a solid torus `V`.  Its first cohomology is infinite cyclic: a map
`V → S¹` is determined up to homotopy by its degree on the meridian of the knot, and the
longitude of the knot, which bounds a disc of `V`, is the only slope on which all these degrees
vanish.  Every path of `V` between boundary points can be pushed into the boundary.

Let `S` be a properly embedded surface of `V` and `C` a boundary circle of `S` that goes `p`
times around the boundary torus in the direction of the meridian.  Suppose `p ≠ 0`.

* If `S` is two-sided and boundary-incompressible, the component of `S` through `C` has no
  other boundary circle; `C` does not separate the boundary torus, so the map `V → S¹` that
  collapses the complement of a bicollar of that component has no continuous logarithm, yet it
  is constant on `C`, hence of degree `0` on a curve with `p ≠ 0`.
* If `S` is one-sided and the boundary `D` of a tubular neighbourhood of `S` is
  boundary-incompressible: either the two sheets of `D` over the component of `S` through `C`
  are separate, and the argument of the two-sided case applies; or they are joined, and then the
  boundary of `D` over `C` is a single simple closed curve `κ` of the boundary torus, disjoint
  from `C`, on which every map `V → S¹` has twice the degree it has on `C`.  On the torus two
  disjoint essential simple closed curves are parallel, so this is impossible.

Hence `p = 0`: the boundary circles of such surfaces, in particular of the essential surfaces of
the exterior of the unknot, are longitudes.  The statement is in terms of loops of the torus
`Circle × Circle` and of the angular coordinates `(u, w) ↦ T 0 (arg u, w)` of the boundary torus
of a tube `T`.

## Main statements

* `Knot.SphereTube.degree_snd_eq_zero_of_isBoundaryIncompressible`: in the exterior of a
  zero-framed tube of the great circle, a boundary circle of a properly embedded surface that is
  two-sided and boundary-incompressible, or one-sided with a boundary-incompressible tubular
  boundary, has degree `0` in the direction of the meridian.
-/

open scoped Manifold ContDiff
open Set Metric Topology

/-- The image under an embedding of a connected component of a set is the connected component of
the image of the set. -/
theorem Topology.IsEmbedding.image_connectedComponentIn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsEmbedding e) {A : Set X} {x : X} (hx : x ∈ A) :
    e '' connectedComponentIn A x = connectedComponentIn (e '' A) (e x) := by
  apply Subset.antisymm
  · exact he.continuous.continuousOn.image_connectedComponentIn_subset hx
  · intro y hy
    have hsub : connectedComponentIn (e '' A) (e x) ⊆ e '' A := connectedComponentIn_subset _ _
    have hpre : IsPreconnected (e ⁻¹' connectedComponentIn (e '' A) (e x)) := by
      rw [← he.isInducing.isPreconnected_image, image_preimage_eq_of_subset
        (hsub.trans (image_subset_range _ _))]
      exact isPreconnected_connectedComponentIn
    have hxm : x ∈ e ⁻¹' connectedComponentIn (e '' A) (e x) :=
      mem_connectedComponentIn (mem_image_of_mem e hx)
    have hA : e ⁻¹' connectedComponentIn (e '' A) (e x) ⊆ A := by
      intro z hz
      obtain ⟨z', hz', hzz⟩ := hsub hz
      rwa [← he.injective hzz]
    obtain ⟨z, -, rfl⟩ := hsub hy
    exact ⟨z, hpre.subset_connectedComponentIn hxm hA hy, rfl⟩

namespace Knot.SphereTube

open Manifold3

/-- **Boundary circles of boundary-incompressible surfaces in the exterior of the unknot are
longitudes.**  Let `S` be a properly embedded surface of the exterior of a zero-framed tube `T`
of the great circle.  Suppose that `S` is boundary-incompressible if it is two-sided, and that
otherwise the boundary `D` of some tubular neighbourhood of `S` is a properly embedded
boundary-incompressible surface.  Let `γ` be an injective loop of the torus `Circle × Circle`
whose image under the angular coordinates `(u, w) ↦ T 0 (arg u, w)` of the boundary torus is a
component of the boundary of `S`.  Then the second coordinate of `γ` has degree `0`: the
boundary circle does not turn in the direction of the meridian of the tube. -/
theorem degree_snd_eq_zero_of_isBoundaryIncompressible (T : Tube greatCircle)
    (hT : T.IsZeroFramed) {S : Set ↥T.exterior} (hprop : TopManifold.IsProperSubmanifold 3 2 S)
    (h2s : IsTwoSided S → IsBoundaryIncompressible S)
    (h1s : ¬ IsTwoSided S → ∃ D : Set ↥T.exterior, IsTubularBoundary S D ∧
      TopManifold.IsProperSubmanifold 3 2 D ∧ IsBoundaryIncompressible D)
    (γ : C(Circle, Circle × Circle)) (hγinj : Function.Injective γ)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ Subtype.val '' S ∩ T.boundaryTorus 0)
    (hγC : (range fun u : Circle => T 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
      connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0) x) :
    Circle.degree (ContinuousMap.snd.comp γ) = 0 := by
  by_contra hp
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  obtain ⟨⟨y₀, hy₀S, rfl⟩, hx₀T⟩ := hx
  have hclass : Torus.loopClass γ ≠ 0 := by
    intro h0
    apply hp
    rw [← Torus.loopClass_one, h0]
    rfl
  have hB : TopManifold.boundary 3 ↥T.exterior = Subtype.val ⁻¹' T.boundaryTorus 0 :=
    T.boundary_exterior_knot
  have hval : IsEmbedding (Subtype.val : ↥T.exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    IsEmbedding.subtypeVal
  have himg : Subtype.val '' (S ∩ TopManifold.boundary 3 ↥T.exterior) =
      Subtype.val '' S ∩ T.boundaryTorus 0 := by
    rw [hB]
    ext x
    constructor
    · rintro ⟨y, ⟨hyS, hyB⟩, rfl⟩
      exact ⟨⟨y, hyS, rfl⟩, hyB⟩
    · rintro ⟨⟨y, hyS, rfl⟩, hyB⟩
      exact ⟨y, ⟨hyS, hyB⟩, rfl⟩
  have hy₀ : y₀ ∈ S ∩ TopManifold.boundary 3 ↥T.exterior := ⟨hy₀S, by rw [hB]; exact hx₀T⟩
  -- the component of `y₀` in the boundary of `S`, inside the exterior
  have hcomp : Subtype.val '' connectedComponentIn (S ∩ TopManifold.boundary 3 ↥T.exterior) y₀ =
      connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0) y₀.1 := by
    rw [hval.image_connectedComponentIn hy₀, himg]
  have hcomp' : connectedComponentIn (S ∩ TopManifold.boundary 3 ↥T.exterior) y₀ =
      Subtype.val ⁻¹' connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0) y₀.1 := by
    rw [← hcomp, preimage_image_eq _ Subtype.val_injective]
  -- the complement of the curve in the boundary torus
  have hpre : IsPreconnected (TopManifold.boundary 3 ↥T.exterior \
      connectedComponentIn (S ∩ TopManifold.boundary 3 ↥T.exterior) y₀) := by
    rw [← hval.isInducing.isPreconnected_image, hcomp', hB]
    have h1 : Subtype.val '' ((Subtype.val ⁻¹' T.boundaryTorus 0 : Set ↥T.exterior) \
        Subtype.val ⁻¹' connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0) y₀.1) =
        T.boundaryTorus 0 \ connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0) y₀.1 := by
      rw [← preimage_sdiff, Subtype.image_preimage_coe]
      exact inter_eq_right.2 (sdiff_subset.trans (T.boundaryTorus_subset_exterior 0))
    rw [h1, ← hγC]
    exact T.isPreconnected_boundaryTorus_diff_range 0 hγinj hclass
  have hP : ∀ x y : ↥T.exterior, x ∈ TopManifold.boundary 3 ↥T.exterior →
      y ∈ TopManifold.boundary 3 ↥T.exterior → ∀ α : Path x y,
      ∃ β : Path x y, range β ⊆ TopManifold.boundary 3 ↥T.exterior ∧ α.Homotopic β :=
    fun x y hx hy α => exists_path_boundary_homotopic T x y hx hy α
  -- the curve, as a loop of the exterior
  set c : C(Circle, ↥T.exterior) := (exteriorTorus T).comp γ with hc
  have hcrange : range c =
      Subtype.val ⁻¹' connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0) y₀.1 := by
    rw [← hγC]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, Subtype.ext hu⟩
  -- a map that is constant on the curve has a logarithm
  have hlift : ∀ f : C(↥T.exterior, Circle),
      (∀ x ∈ connectedComponentIn (S ∩ TopManifold.boundary 3 ↥T.exterior) y₀,
        f x = Circle.exp Real.pi) → ∃ F : C(↥T.exterior, ℝ), ∀ y, f y = Circle.exp (F y) := by
    intro f hf
    refine exists_lift_of_degree_eq_zero T hT f γ hp ?_
    have hconst : (f.comp (exteriorTorus T)).comp γ =
        ContinuousMap.const Circle (Circle.exp Real.pi) := by
      ext u : 1
      refine hf _ ?_
      rw [hcomp', ← hcrange]
      exact mem_range_self u
    rw [hconst, Circle.degree_const]
  by_cases h2 : IsTwoSided S
  · have hbinc := h2s h2
    obtain ⟨f, hf, hno⟩ := exists_map_circle_of_isTwoSided hprop h2 hbinc hP y₀ hy₀ hpre
    exact hno (hlift f hf)
  · obtain ⟨D, hSD, hDprop, hDbinc⟩ := h1s h2
    have hcinj : Function.Injective c := by
      intro u v huv
      apply hγinj
      have h1 : T.boundaryCoord (γ u) = T.boundaryCoord (γ v) := Subtype.ext huv
      exact T.injective_boundaryCoord h1
    -- the base point of the curve
    have hc1mem : c 1 ∈ connectedComponentIn (S ∩ TopManifold.boundary 3 ↥T.exterior) y₀ := by
      rw [hcomp', ← hcrange]
      exact mem_range_self 1
    have hc1 : c 1 ∈ S ∩ TopManifold.boundary 3 ↥T.exterior :=
      connectedComponentIn_subset _ _ hc1mem
    have hcC : range c = connectedComponentIn (S ∩ TopManifold.boundary 3 ↥T.exterior) (c 1) := by
      rw [← connectedComponentIn_eq hc1mem, hcomp', hcrange]
    have hpre' : IsPreconnected (TopManifold.boundary 3 ↥T.exterior \ range c) := by
      rw [hcrange, ← hcomp']
      exact hpre
    rcases exists_map_circle_or_exists_loop_of_isTubularBoundary hSD hprop hDprop hDbinc hP c
      hcinj hc1 hcC hpre' with ⟨f, hf, hno⟩ | ⟨κ, hκinj, hκB, hκdisj, hκdeg⟩
    · refine hno (hlift f fun x hx => hf x ?_)
      rw [hcrange, ← hcomp']
      exact hx
    · obtain ⟨g, hg⟩ := exists_map_degree_ne_zero T hT
      have h1 := hg γ hp
      -- the second loop in the coordinates of the torus
      let κ' : C(Circle, Circle × Circle) :=
        (⟨T.boundaryHomeomorph.symm, T.boundaryHomeomorph.symm.continuous⟩ :
          C(↥(TopManifold.boundary 3 ↥T.exterior), Circle × Circle)).comp
          ⟨fun u => ⟨κ u, hκB (mem_range_self u)⟩, Continuous.subtype_mk κ.continuous _⟩
      have hκ' : ∀ u, exteriorTorus T (κ' u) = κ u := by
        intro u
        have h3 : T.boundaryHomeomorph (κ' u) = ⟨κ u, hκB (mem_range_self u)⟩ :=
          T.boundaryHomeomorph.apply_symm_apply _
        exact congrArg Subtype.val h3
      have hκ'inj : Function.Injective κ' := by
        intro u v huv
        apply hκinj
        rw [← hκ' u, ← hκ' v, huv]
      have hdisj : Disjoint (range γ) (range κ') := by
        rw [disjoint_left]
        rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
        refine hκdisj.le_bot ⟨⟨v, ?_⟩, ⟨u, rfl⟩⟩
        rw [← hκ' v, hv]
        rfl
      have h4 : (g.comp (exteriorTorus T)).comp κ' = g.comp κ := by
        ext u : 1
        show g (exteriorTorus T (κ' u)) = g (κ u)
        rw [hκ' u]
      exact Torus.false_of_degree_eq_two_mul γ κ' hγinj hκ'inj hdisj (g.comp (exteriorTorus T)) h1
        (by rw [h4, hκdeg g]; rfl)

end Knot.SphereTube
