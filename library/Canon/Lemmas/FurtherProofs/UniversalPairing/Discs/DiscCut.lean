/-
Manifolds bounded by a surface, cut along a properly embedded disc.
-/
import Canon.Bordism.SigmaManifold
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Coordinates

/-!
# Cutting along a disc

An annulus in a surface `S` is cut along its core, and the surface is completed by two points.  If
the annulus consists of the rims of a thick disc in a manifold bounded by `S`, that manifold is cut
along the disc and completed by two boundary points; the result is bounded by the new surface.

## Main definitions

* `UniversalPairing.IsBand`: an annulus in a surface.
* `UniversalPairing.IsThickDisc`: a thick disc over an annulus.
* `UniversalPairing.IsDiscCut`: the result of the cut.

## Main results

* `UniversalPairing.IsThickDisc.boundaryMap_mem_iff`: the disc meets the surface in the core.
-/

open Set Function Topology Manifold BordismB
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S S' : ClosedOrientedManifold 2}

/-- The map `k` is an annulus in the surface `S`, smooth off the core. -/
structure IsBand (k : Circle × ℝ → S.carrier) : Prop where
  /-- The annulus is an open subset. -/
  isOpenEmbedding : IsOpenEmbedding k
  /-- The two halves of the annulus are smooth. -/
  isLocalDiffeomorphAt : ∀ b v, v ≠ 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (k ∘ planePolar b) v

/-- The map `d` is a thick disc in the manifold `A` bounded by `S`, smooth off the middle disc; the
rims of its discs make up the annulus `k` in `S`. -/
structure IsThickDisc (A : SigmaManifold S) (k : Circle × ℝ → S.carrier)
    (d : Disc × ℝ → A.carrier) : Prop where
  /-- The thick disc is an open subset. -/
  isOpenEmbedding : IsOpenEmbedding d
  /-- The rims make up the annulus. -/
  apply_rimPoint : ∀ u t, d (rimPoint u, t) = A.boundaryMap (k (u, t))
  /-- Only the rims meet the boundary. -/
  norm_eq : ∀ q, d q ∈ range A.boundaryMap → ‖(q.1 : ℂ)‖ = 1
  /-- The two halves of the thick disc are smooth. -/
  isLocalDiffeomorphAt : ∀ b x, x ≠ 0 →
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (d ∘ halfPolar b) x

/-- The manifold `A'` bounded by `S'` is the manifold `A` bounded by `S`, cut along the middle of
the thick disc `d` and completed by two boundary points.  The ends of the cut are covered by the two
half spaces `j`, and the complement of the cut is embedded by `f`; on the surfaces these are the two
planes `i` and the map `e`, which cap `S`, cut along the core of the annulus `k`. -/
structure IsDiscCut (A : SigmaManifold S) (A' : SigmaManifold S') (k : Circle × ℝ → S.carrier)
    (d : Disc × ℝ → A.carrier)
    (i : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S'.carrier)
    (e : S.carrier → S'.carrier) (j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → A'.carrier)
    (f : A.carrier → A'.carrier) : Prop where
  /-- The surface is cut along the core of an annulus. -/
  isBand : IsBand k
  /-- The manifold is cut along the middle of a thick disc. -/
  isThickDisc : IsThickDisc A k d
  /-- The cut surface is capped. -/
  isCapped_boundary : IsCapped (𝓡 2) (k '' {q | q.2 = 0}) (centres 0) (bandEnds planePolar k) i e
  /-- The cut manifold is capped. -/
  isCapped : IsCapped (𝓡∂ 3) (d '' {q | q.2 = 0}) (centres 0) (bandEnds halfPolar d) j f
  /-- The planes are the boundaries of the half spaces. -/
  boundaryMap_onSide : ∀ b v, A'.boundaryMap (i (onSide b v)) = j (onSide b (floor v))
  /-- Off the cut the boundary is that of `A`. -/
  apply_boundaryMap : ∀ p ∉ k '' {q | q.2 = 0}, f (A.boundaryMap p) = A'.boundaryMap (e p)
  /-- Off the cut the orientation is that of `A`. -/
  preservesAt : ∀ x ∉ d '' {q | q.2 = 0}, A.orientation.PreservesAt A'.orientation f x

variable {A : SigmaManifold S} {k : Circle × ℝ → S.carrier} {d : Disc × ℝ → A.carrier}

/-- The core of an annulus is closed. -/
theorem IsBand.isClosed_core (hk : IsBand k) : IsClosed (k '' {q | q.2 = 0}) := by
  have h : k '' {q | q.2 = 0} = k '' (univ ×ˢ {0}) := congrArg (k '' ·) (by ext; simp)
  rw [h]
  exact ((isCompact_univ.prod isCompact_singleton).image hk.isOpenEmbedding.continuous).isClosed

/-- The middle of a thick disc is closed. -/
theorem IsThickDisc.isClosed_middle (hd : IsThickDisc A k d) : IsClosed (d '' {q | q.2 = 0}) := by
  have h : d '' {q | q.2 = 0} = d '' (univ ×ˢ {0}) := congrArg (d '' ·) (by ext; simp)
  rw [h]
  exact ((isCompact_univ.prod isCompact_singleton).image hd.isOpenEmbedding.continuous).isClosed

/-- **The middle disc meets the surface in the core of the annulus.** -/
theorem IsThickDisc.boundaryMap_mem_iff (hd : IsThickDisc A k d) (p : S.carrier) :
    A.boundaryMap p ∈ d '' {q | q.2 = 0} ↔ p ∈ k '' {q | q.2 = 0} := by
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨w, hw⟩ := exists_rimPoint_eq (hd.norm_eq q ⟨p, h.symm⟩)
    refine ⟨(w, q.2), hq, A.isBoundary_boundaryMap.2.1.injective ?_⟩
    rw [← h, ← hd.apply_rimPoint, hw]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(rimPoint q.1, q.2), hq, hd.apply_rimPoint _ _⟩

end UniversalPairing
