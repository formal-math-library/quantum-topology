import Canon.Lemmas.Links.Geometry.EmbeddingIsotopy
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.RibbonGraph.Surface.LevelMap

/-!
# Isotopies of embeddings between open subsets of oriented surfaces

Ribbon graphs over a surface use smooth families of maps between two surfaces that carry an open
subset `U` of the first one into an open subset `V` of the second one. The condition
`RibbonGraphB.IsEmbeddingIsotopy` asks that the maps are injective on `U` and preserve the
orientation there at all times from `0` to `1`. So the restrictions to `U` form an isotopy of
oriented embeddings `Published.Geometry.IsOrientedEmbeddingIsotopy` of `U` in `V`.

## Main results

* `Published.Links.SurfaceIsotopy.isEmbeddingIsotopy_iff`: the two conditions are equivalent for a
  smooth family of maps of the surfaces.
-/

open Function Manifold Module Set TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace Published.Links.SurfaceIsotopy

open RibbonGraphB

/-- The orientation of a surface with an oriented atlas that is given in all preferred charts by one
orientation `o` of the plane. -/
def atlasOrientation (M : Type*) [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
    (o : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))) :
    Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) M where
  toFun _ := o
  locally_const x₀ := by
    filter_upwards [(chartAt (ℝ × ℝ) x₀).open_source.mem_nhds (mem_chart_source _ x₀)] with x hx
    let A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := tangentCoordChangeEquiv (I := 𝓘(ℝ, ℝ × ℝ)) hx
    exact ⟨A, fun v => rfl, (_root_.Orientation.map_eq_iff_det_pos _ A (by simp)).2
      (det_tangentCoordChange_self_pos rfl hx)⟩

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]
  (o : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))))

/-- A map of surfaces with oriented atlases preserves the orientation at a point if and only if its
differential has a positive determinant there. -/
theorem preservesAt_iff {f : M → N} {x : M} :
    (atlasOrientation M o).PreservesAt (atlasOrientation N o) f x ↔
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f x : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  refine Orientation.preservesAt_iff_carriesOrientation.trans
    ((carriesOrientation_iff_sign_det o o o _).trans ?_)
  rw [if_pos rfl, one_mul, eq_comm, sign_eq_one_iff]
  rfl

/-- **Isotopies of embeddings of surfaces.** Let `M` and `N` be surfaces with oriented atlases, and
let `f` be a family of maps from `M` to `N`. It satisfies `RibbonGraphB.IsEmbeddingIsotopy` for the
open subsets `U` and `V` if and only if it is smooth, carries `U` into `V` at all times in `[0, 1]`,
and its restriction to `U` is an isotopy `Published.Geometry.IsOrientedEmbeddingIsotopy` of oriented
embeddings in `V`. -/
theorem isEmbeddingIsotopy_iff {f : ℝ → M → N} {U : Opens M} {V : Opens N} :
    RibbonGraphB.IsEmbeddingIsotopy f U V ↔
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => f z.1 z.2) ∧
        ∃ h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, f t x ∈ V, Geometry.IsOrientedEmbeddingIsotopy
          ((atlasOrientation M o).restrictOpens U) ((atlasOrientation N o).restrictOpens V)
            fun p : U × unitInterval => ⟨f p.2 p.1, h p.2 p.2.2 p.1 p.1.2⟩ := by
  have hs (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × M => f z.1 z.2)
      (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (f t) :=
    (hf.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)
  constructor
  · refine fun h => ⟨h.contMDiff, h.mapsTo, ?_, fun t => ?_⟩
    · exact (EmbeddingIsotopy.opens_iff U V f h.mapsTo).2 ⟨h.contMDiff.contMDiffOn, fun t ht =>
        ⟨h.injOn t ht, fun x hx => injective_of_det_pos (h.det_pos t ht x hx)⟩⟩
    · exact Orientation.preserves_restrictOpens_of_eq (hs h.contMDiff t)
        (fun x => (preservesAt_iff o).2 (h.det_pos t t.2 x x.2)) fun x => rfl
  · rintro ⟨hf, h, hi, hp⟩
    refine ⟨hf, h, fun t ht => (((EmbeddingIsotopy.opens_iff U V f h).1 hi).2 t ht).1,
      fun t ht x hx => (preservesAt_iff o).1 ?_⟩
    have hd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) := (hs hf t).mdifferentiable one_ne_zero
    have hU : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → M) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
    refine Orientation.PreservesAt.of_comp_right (j := (Subtype.val : U → M)) (w := ⟨x, hx⟩)
      (Orientation.restrictOpens_preserves _ U _) ?_ (hd x) (hU _)
    exact (Orientation.restrictOpens_preserves _ V _).comp (hp ⟨t, ht⟩ ⟨x, hx⟩)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (((hi.isSmoothEmbedding ⟨t, ht⟩).contMDiff.mdifferentiable (by simp)) _)

end Published.Links.SurfaceIsotopy
