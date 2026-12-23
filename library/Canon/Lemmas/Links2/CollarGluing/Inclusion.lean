/-
The two inclusions into a manifold glued along collars are smooth.
-/
import Canon.Lemmas.Links2.CollarGluing.Basic

/-!
# The inclusions into a manifold glued along collars are smooth

The manifold `X ∪_Y X'` is glued from `X` and `X'` along collars of `Y`.  The inclusions of `X` and
`X'` are local diffeomorphisms away from `Y`.  At a point of `Y` they are still smooth, as maps of
manifolds with boundary: on the collar of `X` the inclusion is the two-sided collar, run backwards.

## Main results

* `Published2.CollarGluing.contMDiff_inl`, `Published2.CollarGluing.contMDiff_inr`.
-/

open Set Function Manifold
open scoped ContDiff

noncomputable section

namespace Published2.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] (c : CollarGluing I J X X' Y)

/-- A point of the collar of `X` lies on the two-sided collar at the opposite height. -/
theorem inl_left (p : EuclideanHalfSpace 1 × Y) :
    c.inl (c.left p) = c.bicollar (-halfLineCoord p.1, p.2) :=
  c.inl_eq_bicollar_iff.2
    ⟨neg_nonpos.2 (halfLineCoord_nonneg p.1), by rw [neg_neg, halfLineMk_coord]⟩

/-- A point of the collar of `X'` lies on the two-sided collar at its own height. -/
theorem inr_right (p : EuclideanHalfSpace 1 × Y) :
    c.inr (c.right p) = c.bicollar (halfLineCoord p.1, p.2) :=
  c.inr_eq_bicollar_iff.2 ⟨halfLineCoord_nonneg p.1, by rw [halfLineMk_coord]⟩

/-- The inclusion of the first manifold is smooth. -/
theorem contMDiff_inl : ContMDiff I I ∞ c.inl := by
  intro x
  by_cases hx : x ∈ range fun y => c.left (0, y)
  · obtain ⟨y, rfl⟩ := hx
    refine CollarPieces.contMDiffAt_of_comp (c.isLocalDiffeomorph_left (0, y)) ?_
    rw [show c.inl ∘ c.left = _ from funext c.inl_left]
    exact ((c.isLocalDiffeomorph_bicollar _).contMDiffAt).comp (0, y)
      (((contMDiff_halfLineCoord.comp contMDiff_fst).neg.prodMk contMDiff_snd) (0, y))
  · exact (c.isLocalDiffeomorphAt_inl hx).contMDiffAt

/-- The inclusion of the second manifold is smooth. -/
theorem contMDiff_inr : ContMDiff I I ∞ c.inr := by
  intro x
  by_cases hx : x ∈ range fun y => c.right (0, y)
  · obtain ⟨y, rfl⟩ := hx
    refine CollarPieces.contMDiffAt_of_comp (c.isLocalDiffeomorph_right (0, y)) ?_
    rw [show c.inr ∘ c.right = _ from funext c.inr_right]
    exact ((c.isLocalDiffeomorph_bicollar _).contMDiffAt).comp (0, y)
      (((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd) (0, y))
  · exact (c.isLocalDiffeomorphAt_inr hx).contMDiffAt

end Published2.CollarGluing
