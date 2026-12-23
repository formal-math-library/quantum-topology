/-
A compact oriented surface in any universe is diffeomorphic to the carrier of a bordism.
-/
import Canon.Lemmas.Bordism.StateSumFunctor
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.Proofs.SurfaceBoundaryCollar

/-!
# Compact oriented surfaces of any universe as bordisms

The carrier of a bordism is a type of the lowest universe.  A compact smooth surface on a type of
any universe is small: finitely many chart domains cover it, and each of them is in bijection
with a subset of the half-plane.  So the surface has a copy in the lowest universe, with the
smooth structure and the orientation pulled back, and the copy with a smooth collar of its
boundary (`BordismB.exists_collar_of_compact`) is a bordism from the empty one-manifold.

## Main results

* `BordismB.exists_bordism_diffeomorph_of_compact`: a compact Hausdorff oriented smooth surface,
  on a type of any universe, is the image of the carrier of a bordism with empty incoming end
  under an orientation-preserving diffeomorphism.
-/

open scoped Manifold ContDiff
open Set Function

universe u

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open ClosedOrientedManifold

/-- **A compact oriented surface is a bordism, in any universe.**  Let `K` be a compact Hausdorff
oriented smooth surface with boundary, on a type of any universe.  There are a closed oriented
one-manifold `L`, a bordism `W` from the empty one-manifold to `L` and an orientation-preserving
diffeomorphism from the carrier of `W` onto `K`. -/
theorem exists_bordism_diffeomorph_of_compact {K : Type u} [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]
    (o : Manifold.Orientation (𝓡∂ 2) K) :
    ∃ (L : ClosedOrientedManifold 1) (W : BordismB (ClosedOrientedManifold.empty 1) L)
      (e : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K), W.orientation.Preserves o e := by
  -- the surface is small: finitely many chart domains cover it
  have hsmall : Small.{0} K := by
    obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
      (fun x : K => (chartAt (EuclideanHalfSpace 2) x).source)
      fun x => chart_source_mem_nhds (EuclideanHalfSpace 2) x
    have hmem : ∀ x : K, ∃ c ∈ t, x ∈ (chartAt (EuclideanHalfSpace 2) c).source := fun x => by
      have hx : x ∈ ⋃ c ∈ t, (chartAt (EuclideanHalfSpace 2) c).source := ht ▸ mem_univ x
      simpa using hx
    choose c hct hcx using hmem
    have : Small.{0} (↥t) := Countable.toSmall _
    refine small_of_injective
      (f := fun x : K => ((⟨c x, hct x⟩ : ↥t), chartAt (EuclideanHalfSpace 2) (c x) x))
      fun x y hxy => ?_
    have h1 : c x = c y := congrArg (fun p => (p.1 : K)) hxy
    have h2 : chartAt (EuclideanHalfSpace 2) (c x) x = chartAt (EuclideanHalfSpace 2) (c y) y :=
      congrArg Prod.snd hxy
    rw [← h1] at h2
    exact (chartAt (EuclideanHalfSpace 2) (c x)).injOn (hcx x) (h1 ▸ hcx y) h2
  -- a copy of the surface in the lowest universe
  let ψ : Shrink.{0} K ≃ₜ K := (Shrink.homeomorph K).symm
  let _ : ChartedSpace (EuclideanHalfSpace 2) (Shrink.{0} K) := ψ.chartedSpacePullback
  have : IsManifold (𝓡∂ 2) ∞ (Shrink.{0} K) := ψ.isManifold_pullback (𝓡∂ 2) ∞
  let d : Shrink.{0} K ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K := ψ.diffeomorphPullback (𝓡∂ 2) ∞
  let o₀ : Manifold.Orientation (𝓡∂ 2) (Shrink.{0} K) :=
    o.comap d (d.contMDiff.of_le (mod_cast le_top))
      fun x => (d.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have ho₀ : o₀.Preserves o d := Manifold.Orientation.preserves_comap o _ _ _
  have : CompactSpace (Shrink.{0} K) := ψ.symm.compactSpace
  have : T2Space (Shrink.{0} K) := ψ.symm.t2Space
  -- the copy with a collar of its boundary is a bordism
  obtain ⟨L, c, hc, hinj, hrev, hbd⟩ := exists_collar_of_compact o₀
  exact ⟨L,
    { carrier := Shrink.{0} K
      orientation := o₀
      inCollar := fun p => isEmptyElim p.2
      outCollar := c
      isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
      injective_inCollar := fun p => isEmptyElim p.2
      preserves_inCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_outCollar := hc
      injective_outCollar := hinj
      reverses_outCollar := hrev
      disjoint_range := by
        rw [range_eq_empty
          (fun p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.empty 1).carrier =>
            (isEmptyElim p.2 : Shrink.{0} K))]
        exact empty_disjoint _
      boundary_eq := hbd.trans ((empty_union _).symm.trans
        (congrArg (fun s => s ∪ _) (image_eq_empty.2 (eq_empty_of_isEmpty _)).symm)) },
    d, ho₀⟩

end FurtherProofs.RationalSurgery.BordismB
