/-
The surface of a bend without one of the new circles and without old ones.
-/
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.BendCircles
import Canon.Lemmas.Knot.SeifertOpens

/-!
# Bends off a closed set

A bend in a chart which misses a closed set is a bend in the complement of this set, which is an
open manifold. So the surface of the bend is connected off the set and off the new circles when the
old surface is connected off the set and off the centre of the chart.

## Main results

* `FurtherProofs.KuperbergFramed.isPreconnected_frontier_sdiff_off`.
-/

open Set Metric TopologicalSpace Canon.BirthModel FloerAnalysis.Grid
open FloerAnalysis.BendLevel (ovals)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {U V K : Set M} {φ : OpenPartialHomeomorph M Space}

/-- A set off a closed set is connected in the complement when it is connected. -/
theorem isPreconnected_preimage_val {X : Type*} [TopologicalSpace X] {O : Opens X} {A : Set X}
    (hA : A ⊆ O) (hc : IsPreconnected A) : IsPreconnected (Subtype.val ⁻¹' A : Set O) := by
  have h : Subtype.val '' (Subtype.val ⁻¹' A : Set O) = A :=
    image_preimage_eq_of_subset fun x hx => ⟨⟨x, hA hx⟩, rfl⟩
  exact Topology.IsInducing.subtypeVal.isPreconnected_image.1 (h.symm ▸ hc)

/-- **The surface of a bend stays connected without new circles and without a closed set** which the
chart misses. -/
theorem isPreconnected_frontier_sdiff_off (h : IsBendIn U V φ) (hK : IsClosed K)
    (hφ : Disjoint φ.source K) (hU : IsPreconnected (frontier U \ K))
    (hc : IsPreconnected ((frontier U \ K) \ {φ.symm 0})) {s : Set Space} (hs : s ⊆ ovals) :
    IsPreconnected ((frontier V \ K) \ φ.symm '' s) := by
  let O : Opens M := ⟨Kᶜ, hK.isOpen_compl⟩
  have hsub : ∀ y, φ.symm y ∈ O := fun y => disjoint_left.1 hφ (φ.map_target (h.mem_target y))
  have hO : Nonempty O := ⟨⟨_, hsub 0⟩⟩
  have hfr : ∀ A : Set M, frontier (Subtype.val ⁻¹' A : Set O) = Subtype.val ⁻¹' frontier A :=
    fun A => (O.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val A).symm
  have hsrc : ∀ y : O, y ∈ (φ.subtypeRestr hO).source ↔ (y : M) ∈ φ.source := fun y => by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    rfl
  have hatlas : ∀ {e : OpenPartialHomeomorph M Space}, e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M →
      e.subtypeRestr hO ∈ IsManifold.maximalAtlas (𝓡 3) ∞ O := fun he =>
    Manifold.subtypeRestr_mem_maximalAtlas he hO
  have hin : ∀ A : Set M, (Subtype.val ⁻¹' (A \ K) : Set O) = Subtype.val ⁻¹' A := fun A =>
    ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, x.2⟩⟩
  have hB : IsBendIn (Subtype.val ⁻¹' U : Set O) (Subtype.val ⁻¹' V) (φ.subtypeRestr hO) := by
    refine ⟨⟨?_, fun x hx => ?_⟩, hatlas h.mem_maximalAtlas, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hfr, ← hin]
      exact isPreconnected_preimage_val (fun x hx => hx.2) hU
    · rw [hfr] at hx
      obtain ⟨e, he, hxe, hex, hside⟩ := h.isFlatSide.2 x hx
      exact ⟨e.subtypeRestr hO, hatlas he, by rwa [OpenPartialHomeomorph.subtypeRestr_source], hex,
        fun y hy => hside y (by rwa [OpenPartialHomeomorph.subtypeRestr_source] at hy)⟩
    · refine eq_univ_of_forall fun y => ⟨h.mem_target y, ?_⟩
      exact (O.openPartialHomeomorphSubtypeCoe_target hO).ge (hsub y)
    · exact h.mem_iff x ((hsrc x).1 hx)
    · exact h.mem_iff_out x fun hx' => hx ((hsrc x).2 hx')
  have hsymm : ∀ y, ((φ.subtypeRestr hO).symm y : M) = φ.symm y := fun y => by
    have hy := (φ.subtypeRestr hO).map_target (hB.mem_target y)
    rw [hsrc] at hy
    rw [← φ.left_inv hy]
    exact congrArg φ.symm ((φ.subtypeRestr hO).right_inv (hB.mem_target y))
  have key := hB.isPreconnected_frontier_sdiff (s := s) ?_ hs
  · have h1 := key.image Subtype.val continuous_subtype_val.continuousOn
    convert h1 using 1
    ext x
    constructor
    · rintro ⟨⟨hx, hxK⟩, hxs⟩
      refine ⟨⟨x, hxK⟩, ⟨(hfr V).ge hx, ?_⟩, rfl⟩
      rintro ⟨y, hy, e⟩
      exact hxs ⟨y, hy, (hsymm y).symm.trans (congrArg Subtype.val e)⟩
    · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
      refine ⟨⟨(hfr V).le hx, x.2⟩, ?_⟩
      rintro ⟨y, hy, e⟩
      exact hxs ⟨y, hy, Subtype.ext ((hsymm y).trans e)⟩
  · have h1 : IsPreconnected (Subtype.val ⁻¹' ((frontier U \ K) \ {φ.symm 0}) : Set O) :=
      isPreconnected_preimage_val (fun x hx => hx.1.2) hc
    convert h1 using 1
    rw [hfr, preimage_sdiff, hin]
    refine congrArg _ (ext fun x => ?_)
    rw [mem_singleton_iff, mem_preimage, mem_singleton_iff, ← hsymm, Subtype.ext_iff]

end FurtherProofs.KuperbergFramed
