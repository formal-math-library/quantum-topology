/-
The closed four-manifold of a triangle of surgeries is connected over every arc.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.BandRemoval
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Plane
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Circuit

/-!
# Connected parts of the closed four-manifold of a triangle of surgeries

The core of a tube does not separate a connected 3-manifold.  So over every arc of the circle the
closed four-manifold of the tube is connected, since the product of the circle with the exterior is
dense in it.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.denseRange_outer`: the dense part.
* `FurtherProofs.InstantonKnot.Circuit.isPreconnected_preimage_height`: the parts over arcs.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Function
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (mk continuous_mk mk_mem_affine)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {τ : Circle × ℂ → Y} (hτ : IsTube τ)

/-- **The core of a tube** does not separate a 3-manifold. -/
theorem IsTube.isConnected_exterior [ConnectedSpace Y] : IsConnected (hτ.exterior : Set Y) := by
  have h1 := hτ.isLocalDiffeomorph.contMDiff.continuous
  have h2 : range τ \ (range fun a => τ (a, 0)) = τ '' (univ ×ˢ {0}ᶜ) := by
    ext y
    constructor
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨q, ⟨trivial, fun h => hq ⟨q.1, by rw [← show q.2 = 0 from h]⟩⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_range_self q, hτ.tube_mem_exterior_iff.2 hq.2⟩
  have h3 := isConnected_diff_of_isOpen (Q := range τ) (R := range fun a => τ (a, 0))
    isPreconnected_univ hτ.isLocalDiffeomorph.isOpen_range (subset_univ _)
    (isCompact_range (h1.comp (Continuous.prodMk_left (0 : ℂ)))).isClosed
    (by
      rintro _ ⟨-, a, rfl⟩
      exact mem_range_self _) (by
      rw [h2]
      exact (isConnected_univ.prod (isConnected_compl_singleton_of_one_lt_rank (by
        rw [Complex.rank_real_complex]
        exact Nat.one_lt_ofNat) 0)).image _ h1.continuousOn)
  rwa [← compl_eq_univ_sdiff] at h3

namespace Circuit

/-- The points off the coordinate lines are dense in the plane. -/
theorem dense_share_ne_zero : Dense {p : ProjectivePlane | ∀ j, share j p ≠ 0} := fun p => by
  obtain ⟨x, hx, rfl, -⟩ := exists_unit p
  let v (s : ℂ) : Fin 3 → ℂ := fun j => if x j = 0 then s else x j
  have hv (s : ℂ) : v s ≠ 0 := fun h0 => hx (funext fun j => by
    by_contra hj
    exact hj ((if_neg hj).symm.trans (congrFun h0 j)))
  have hvc : Continuous fun s => mk ⟨v s, hv s⟩ := by
    refine continuous_mk.comp (Continuous.subtype_mk (continuous_pi fun j => ?_) _)
    by_cases hj : x j = 0 <;> simp only [v, hj, if_true, if_false] <;> fun_prop
  have h0 : mk ⟨v 0, hv 0⟩ = mk ⟨x, hx⟩ :=
    congrArg mk (Subtype.ext (funext fun j => ite_eq_right_iff.2 fun h => h.symm))
  rw [← h0]
  refine mem_closure_of_tendsto (hvc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun s (hs : s ∈ ({0} : Set ℂ)ᶜ) j => ?_)
  rw [share_ne_zero_iff, mk_mem_affine]
  show (if x j = 0 then s else x j) ≠ 0
  split_ifs with h
  exacts [hs, h]

variable [IsManifold (𝓡 3) ∞ Y]

/-- **The circle times the exterior** is dense in the closed manifold. -/
theorem denseRange_outer : DenseRange (outer hτ) := fun x => by
  obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := exists_plane_or_outer hτ x
  · have h1 : p ∈ closure {q : planePart | ∀ j, share j (q : ProjectivePlane) ≠ 0} :=
      (dense_share_ne_zero.preimage planePart.isOpen.isOpenMap_subtype_val) p
    refine closure_mono ?_ (image_closure_subset_closure_image
      (isLocalDiffeomorph_plane hτ).contMDiff.continuous (mem_image_of_mem _ h1))
    rintro _ ⟨q, hq, rfl⟩
    have h2 : (tube 0 (q : ProjectivePlane)).2 ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_tube]
      have h3 (j) : 0 < share j (q : ProjectivePlane) := (share_nonneg j _).lt_of_ne' (hq j)
      have := norm_pos_iff.2 q.2
      have := mul_pos (mul_pos (h3 0) (h3 1)) (h3 2)
      positivity
    exact ⟨_, ((plane_eq_outer_iff hτ (x := (angle q, ⟨_, hτ.tube_mem_exterior_iff.2 h2⟩))).2
      ⟨h2, rfl, rfl⟩).symm⟩
  · exact subset_closure (mem_range_self y)

/-- **Over every arc** the closed manifold is connected. -/
theorem isPreconnected_preimage_height [ConnectedSpace Y] {J : Set Circle} (hJ : IsOpen J)
    (hJ' : IsPreconnected J) : IsPreconnected (height hτ ⁻¹' J) := by
  have : PreconnectedSpace hτ.exterior :=
    isPreconnected_iff_preconnectedSpace.1 hτ.isConnected_exterior.isPreconnected
  refine ((hJ'.prod isPreconnected_univ).image (outer hτ)
    (isLocalDiffeomorph_outer hτ).contMDiff.continuous.continuousOn).subset_closure ?_
    (((denseRange_outer hτ).open_subset_closure_inter
      (hJ.preimage (contMDiff_height hτ).continuous)).trans (closure_mono ?_))
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_preimage, height_outer]
    exact hy.1
  · rintro _ ⟨hy, y, rfl⟩
    rw [mem_preimage, height_outer] at hy
    exact mem_image_of_mem _ ⟨hy, trivial⟩

end Circuit

end FurtherProofs.InstantonKnot
