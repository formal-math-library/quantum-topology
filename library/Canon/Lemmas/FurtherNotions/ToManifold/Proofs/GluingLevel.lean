/-
A compact 3-manifold as the part of a gluing of tetrahedra below a level.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingChain
import Canon.Lemmas.FurtherNotions.ToManifold.Proofs.GreatestCoordinate
import Canon.Lemmas.FurtherNotions.ToManifold.Proofs.InteriorUnique
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# Gluings cut off near their vertices

If the space of a gluing of tetrahedra without its vertices is the interior of a compact
3-manifold, the points with no coordinate above a number near one form this manifold.

## Main results

* `FurtherNotions.ToManifold.exists_homeomorph_rootHeight`
-/

open Set Geometry Canon Canon.Ends TetrahedralGluing

noncomputable section

namespace FurtherNotions.ToManifold

universe u

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] {σ : Type} [Finite σ]
  (K : TetrahedralGluing σ)

/-- **The manifold in the gluing.**  If the gluing without its vertices is the interior of a compact
3-manifold, the part below a level near one is the manifold. -/
theorem exists_homeomorph_rootHeight (hM : TopManifold.IsTopologicalManifold 3 M)
    (e : ↥(range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ ≃ₜ ↥(TopManifold.boundary 3 M)ᶜ) :
    ∃ t₀ < (1 : ℝ), ∀ t, t₀ < t → t < 1 →
      Nonempty ({z : K.space // K.rootHeight univ z ≤ t} ≃ₜ M) := by
  classical
  let := Fintype.ofFinite (secondSubdivision K).Vertices
  let : LinearOrder ((secondSubdivision K).Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
  have hV := ((originalVertices K).toFinite.image SpineModels.corner).coe_toFinset
  obtain ⟨a⟩ := exists_homeomorph_offVertices hV
  obtain ⟨l, hl⟩ := exists_linearMap_secondWeights K
  have hvert := K.image_secondWeights_vertices
  have hlt : ∀ z, K.rootHeight univ z < 1 ↔ z ∉ range fun x : σ × Fin 4 => K.vertex x.1 x.2 :=
    fun z => by
      rw [rootHeight_lt_one_iff]
      exact ⟨fun h ⟨c, hc⟩ => h c trivial hc.symm, fun h c _ hc => h ⟨c, hc.symm⟩⟩
  obtain ⟨t₀, ht₀, ht⟩ := exists_homeomorph_level hM (hasConeStars_secondSubdivision K hV) l
    (fun x hx => by
      obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hvert.superset (hV.subset (Finset.mem_coe.2 hx))
      rw [hl, K.rootHeight_vertex univ c, if_pos (mem_univ _)])
    (fun x hx hxV => by
      obtain ⟨z, rfl⟩ := K.range_secondWeights.superset hx
      rw [hl, hlt]
      exact fun hz => hxV (Finset.mem_coe.1 (hV.superset (hvert.subset (mem_image_of_mem _ hz)))))
    (a.trans e)
  refine ⟨t₀, ht₀, fun t h0 h1 => ?_⟩
  obtain ⟨f⟩ := ht t h0 h1
  obtain ⟨k⟩ := nonempty_homeomorph_of_bijOn
    (isClosed_le (K.continuous_rootHeight univ) continuous_const).isCompact
    (K.continuous_secondWeights.continuousOn (s := {z | K.rootHeight univ z ≤ t}))
    (t := {x ∈ (SpineModels.realise
      (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex).space | l x ≤ t})
    ⟨fun z hz => ⟨K.range_secondWeights.subset (mem_range_self z), (hl z).trans_le hz⟩,
      K.injective_secondWeights.injOn, fun x hx => by
        obtain ⟨z, rfl⟩ := K.range_secondWeights.superset hx.1
        exact ⟨z, (hl z).symm.trans_le hx.2, rfl⟩⟩
  exact ⟨k.trans f⟩

end FurtherNotions.ToManifold
