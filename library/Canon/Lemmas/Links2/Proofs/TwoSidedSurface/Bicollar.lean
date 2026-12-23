/-
Smooth two-sided surfaces and bicollars.
-/
import Canon.Lemmas.Links2.Proofs.ThreeManifold.SmoothTwoSided
import Canon.Lemmas.Links2.Proofs.TwoSidedSurface.Equation
import Canon.Lemmas.Port.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Lemmas.TopManifold.Boundary

/-!
# Smooth and topological two-sided surfaces

`Published2.TwoSidedSurface.IsTwoSidedSurface` speaks of smooth surfaces in smooth 3-manifolds,
which are two-sided by an equation, and `Manifold3.IsTwoSided` of subsets of a space, which are
two-sided by a bicollar.  A compact subset of a smooth 3-manifold is two-sided in the first sense
exactly when it is a properly embedded smooth surface, that is, flat in charts of the manifold, and
two-sided in the second sense.

## Main results

* `Published2.Links.TwoSidedSurface.isTwoSided`: a compact two-sided smooth surface has a bicollar.
* `Published2.Links.TwoSidedSurface.isTwoSidedSurface_iff`: the two notions agree for properly
  embedded smooth surfaces.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.TwoSidedSurface

open Published2.TwoSidedSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SigmaCompactSpace M] {S : Set M}

/-- A compact smooth two-sided surface is two-sided in the topological sense: it has a bicollar. -/
theorem isTwoSided (hS : IsTwoSidedSurface S) (hSc : IsCompact S) : Manifold3.IsTwoSided S := by
  obtain ⟨-, U, f, hU, hf, h0, hreg⟩ := ThreeManifold.isTwoSidedSurface_iff_port.1 hS
  obtain ⟨-, -, c, -, hc, -, -, -, -, hc0, hcb⟩ :=
    Port.IsSmoothTwoSidedSurface.exists_productNeighbourhood_of_isCompact hSc hU hf h0 hreg
  let j : Icc (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun t =>
    ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hj : IsEmbedding j := by
    refine (Continuous.isClosedEmbedding (by fun_prop) fun s t h => ?_).isEmbedding
    have := congrArg Subtype.val h
    exact Subtype.ext (by simpa [j] using this)
  refine ⟨c ∘ Prod.map id j, hc.isEmbedding.comp (IsEmbedding.id.prodMap hj), fun s t ht => ?_,
    ?_, ?_⟩
  · rw [← hc0 s]
    exact congrArg (fun r => c (s, r)) (Subtype.ext (by simp [j, ht]))
  · refine mem_nhdsSet_iff_forall.2 fun s hs => Filter.mem_of_superset
      ((hc.isOpenMap _ (((isOpen_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2)).preimage
        continuous_subtype_val).preimage continuous_snd)).mem_nhds
          ⟨(⟨s, hs⟩, ⟨0, by simp⟩), ?_, hc0 ⟨s, hs⟩⟩) ?_
    · exact ⟨by norm_num, by norm_num⟩
    · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
      have h1 : -(1 / 2 : ℝ) < t := ht.1
      have h2 : (t : ℝ) < 1 / 2 := ht.2
      exact ⟨(x, ⟨2 * t, by linarith, by linarith⟩),
        congrArg (fun r => c (x, r)) (Subtype.ext (by simp [j]))⟩
  · rw [TopManifold.boundary_eq_modelBoundary]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, (hcb _ _).2 hp⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (hcb _ _).1 hp, rfl⟩

/-- A compact subset of a smooth 3-manifold with boundary is a two-sided smooth surface exactly when
it is a properly embedded smooth surface, which means that each of its points has a chart of the
manifold that carries it to the plane of vanishing third coordinate, and has a bicollar. -/
theorem isTwoSidedSurface_iff (hSc : IsCompact S) :
    IsTwoSidedSurface S ↔
      (∀ x ∈ S, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ e.source ∧
        ∀ y ∈ e.source, y ∈ S ↔ (e y).val 2 = 0) ∧ Manifold3.IsTwoSided S :=
  ⟨fun hS => ⟨fun _ hx => (ThreeManifold.isTwoSidedSurface_iff_port.1 hS).exists_chart hx,
    isTwoSided hS hSc⟩, fun h => isTwoSidedSurface_of_isTwoSidedRel hSc.isClosed h.1 h.2⟩

end Published2.Links.TwoSidedSurface
