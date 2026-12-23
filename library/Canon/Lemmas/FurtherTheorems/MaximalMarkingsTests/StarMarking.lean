/-
The marking of the one-holed torus by one cut and a star.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Chart
import Canon.Lemmas.FurtherTheory.GraphMarking.Star

/-!
# A marking of the one-holed torus

The one-holed torus is marked by the curve `u = -1` and, in the pair of pants which it leaves, by
the star with vertex `-(3/4) i`.  Its distinguished edge leads to the boundary.

## Main definitions

* `FurtherTheorems.MaximalMarkings.OneHoledTorus.starMarking`
-/

open scoped Manifold ContDiff
open Set Surface.Planar FurtherTheory BordismPresentation.OneHoledTorus
open Surface hiding Marking

noncomputable section

namespace FurtherTheorems.MaximalMarkings.OneHoledTorus

/-- The vertex of the star in the pair of pants. -/
def starVertex : ℂ :=
  -(3 / 4 : ℝ) * Complex.I

/-- The vertex lies inside the outer circle. -/
theorem norm_starVertex_lt : ‖starVertex‖ < (2 : ℝ) := by
  rw [starVertex, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I]
  norm_num

/-- The vertex lies below the holes. -/
theorem starVertex_im_lt : starVertex.im < -1 / 2 := by
  simp [starVertex]
  norm_num

/-- The star is a standard graph of the pair of pants. -/
theorem isStandardGraph_star : IsStandardGraph 2 pantsHoles
    (segment ℝ starVertex '' vertices 2 pantsHoles)
    {segment ℝ starVertex (-(2 : ℝ) * Complex.I)} := by
  refine ⟨?_, ?_, starVertex, norm_starVertex_lt, starVertex_im_lt, rfl, rfl⟩
  · simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton]
    rintro z (rfl | rfl) <;> norm_num
  · simp only [pantsHoles, Finset.coe_insert, Finset.coe_singleton]
    rintro z (rfl | rfl) w (rfl | rfl) hne <;>
      first | exact absurd rfl hne | norm_num [dist_eq_norm]

/-- The edges enter the piece. -/
theorem inter_nonempty_of_mem_star {s : Set ℂ}
    (hs : s ∈ segment ℝ starVertex '' vertices 2 pantsHoles) :
    (chart '' s ∩ chart '' openHoledDisc 2 pantsHoles).Nonempty := by
  obtain ⟨z, hz, hz'⟩ := (isStandardGraph_star.edge hs).2
  exact ⟨chart z, mem_image_of_mem _ hz, mem_image_of_mem _ hz'⟩

/-- The marking of the one-holed torus by the curve `u = -1` and a star whose distinguished edge
leads to the boundary. -/
def starMarking : Marking eSurface where
  curves := {curve}
  points := {basePoint}
  edges := (fun s => chart '' s) '' (segment ℝ starVertex '' vertices 2 pantsHoles)
  distinguished := (fun s => chart '' s) '' {segment ℝ starVertex (-(2 : ℝ) * Complex.I)}
  finite_curves := finite_singleton _
  isSimpleClosedCurve := by rintro c rfl; exact isSimpleClosedCurve_curve
  pairwise_disjoint := pairwise_singleton _ _
  disjoint_boundary := by rintro c rfl; exact disjoint_curve
  points_subset := singleton_subset_iff.2 ⟨curve, rfl, mem_curve_basePoint⟩
  existsUnique_point := by
    rintro c rfl
    exact ⟨basePoint, ⟨rfl, mem_curve_basePoint⟩, fun p hp => hp.1⟩
  distinguished_subset := image_mono isStandardGraph_star.ncard_eq.2.2
  edge_meets := by
    rintro _ ⟨s, hs, rfl⟩
    exact image_chart_open ▸ inter_nonempty_of_mem_star hs
  exists_chart x hx := Or.inl ⟨2, pantsHoles, _, _, chart, isStandardGraph_star,
    isPieceChart_chart, image_chart_open ▸ hx,
    sep_eq_self_iff_mem_true.2 (by rintro _ ⟨s, hs, rfl⟩; exact inter_nonempty_of_mem_star hs),
    sep_eq_self_iff_mem_true.2 (by
      rintro _ ⟨s, hs, rfl⟩
      exact inter_nonempty_of_mem_star (isStandardGraph_star.ncard_eq.2.2 hs))⟩

end FurtherTheorems.MaximalMarkings.OneHoledTorus
