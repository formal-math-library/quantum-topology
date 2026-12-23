/-
Lengths of paths in the charts of a hyperbolic manifold.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Lemmas.Geometry.GX.Atlas
import Canon.Lemmas.Hyperbolic.SegmentPath
import Canon.Lemmas.Topology.Variation.LocalIsometry

/-!
# Lengths of paths in the charts of a hyperbolic manifold

The hyperbolic length of a path that lies in the domain of a chart of a hyperbolic manifold is
the length of its image under the chart. This file computes it for the structure pulled back by
a local homeomorphism to hyperbolic space. It also contains a lower bound for sums along chains
of points, and the length of the segments of the vertical axis of the upper half-space.

## Main results

* `Hyperbolic.eVariationOn_chart_eq_of_mem_atlas_ofLocalHomeomorph`: for the structure pulled
  back by a local homeomorphism `f`, the length of a path in a chart is the length of its image
  under `f`.
* `ENNReal.le_iInf_sum_zipWith_of_triangle`: a function of two points that satisfies the
  triangle inequality and is bounded by `c` is bounded by the sums of `c` along chains.
* `Hyperbolic.HalfSpaceModel.dist_axisPoint`: the distance of two points of the vertical axis.
* `Hyperbolic.HalfSpaceModel.eVariationOn_segment_axisPoint_le`: the length of a segment of the
  vertical axis.
-/

open Set Topology unitInterval
open scoped ENNReal

/-- Let `e` satisfy the triangle inequality and be bounded by `c`. Then `e x y` is at most the
sum of the values of `c` along every finite chain of points from `x` to `y`. -/
theorem ENNReal.le_iInf_sum_zipWith_of_triangle {α : Type*} {c e : α → α → ℝ≥0∞}
    (htri : ∀ x y z, e x z ≤ e x y + e y z) (hle : ∀ x y, e x y ≤ c x y) (x y : α) :
    e x y ≤ ⨅ l : List α, ((x :: l).zipWith c (l ++ [y])).sum := by
  refine le_iInf fun l => ?_
  induction l generalizing x with
  | nil => simpa using hle x y
  | cons a l ih =>
    calc e x y ≤ e x a + e a y := htri x a y
      _ ≤ c x a + ((a :: l).zipWith c (l ++ [y])).sum := add_le_add (hle x a) (ih a)
      _ = ((x :: a :: l).zipWith c ((a :: l) ++ [y])).sum := by simp

noncomputable section

namespace Hyperbolic

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- For the hyperbolic structure pulled back by a local homeomorphism `f` to hyperbolic space,
the length of a path in a chart is the length of its image under `f`. -/
theorem eVariationOn_chart_eq_of_mem_atlas_ofLocalHomeomorph {f : M → Space d}
    (hf : IsLocalHomeomorph f) {φ : OpenPartialHomeomorph M (Space d)}
    (hφ : φ ∈ (GX.Structure.ofLocalHomeomorph (Space d ≃ᵢ Space d) hf).atlas) {γ : I → M}
    (hγ : Continuous γ) (hγφ : range γ ⊆ φ.source) :
    eVariationOn (fun t => φ (γ t)) univ = eVariationOn (fun t => f (γ t)) univ := by
  refine (eVariationOn_univ_eq_of_eventually_eq_isometry fun t => ?_).symm
  obtain ⟨g, hg⟩ := GX.Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hf hφ
    (hγφ ⟨t, rfl⟩)
  exact ⟨g, g.isometry, (hγ.tendsto t).eventually hg⟩

/-- For the hyperbolic structure pulled back by a local homeomorphism `f` to hyperbolic space,
the length of a path in a chart is at least the distance of the images under `f` of its end
points. -/
theorem edist_le_eVariationOn_chart_of_mem_atlas_ofLocalHomeomorph {f : M → Space d}
    (hf : IsLocalHomeomorph f) {φ : OpenPartialHomeomorph M (Space d)}
    (hφ : φ ∈ (GX.Structure.ofLocalHomeomorph (Space d ≃ᵢ Space d) hf).atlas) {x y : M}
    (γ : Path x y) (hγφ : range γ ⊆ φ.source) :
    edist (f x) (f y) ≤ eVariationOn (fun t => φ (γ t)) univ := by
  rw [eVariationOn_chart_eq_of_mem_atlas_ofLocalHomeomorph hf hφ γ.continuous hγφ]
  have h := eVariationOn.edist_le (fun t => f (γ t)) (mem_univ (0 : I)) (mem_univ (1 : I))
  simpa only [γ.source, γ.target] using h

namespace HalfSpaceModel

variable {n : ℕ}

/-- The point of the vertical axis of the upper half-space at height `h`. -/
def axisPoint (n : ℕ) (h : ℝ) (hh : 0 < h) : HalfSpaceModel n :=
  ⟨EuclideanSpace.single (Fin.last n) h, by simpa using hh⟩

theorem height_axisPoint {h : ℝ} (hh : 0 < h) : (axisPoint n h hh).height = h := by
  simp [axisPoint, height]

/-- Two points of the vertical axis, at the heights `a` and `b`, are at Euclidean distance
`|a - b|`. -/
theorem norm_axisPoint_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖(axisPoint n a ha).1 - (axisPoint n b hb).1‖ = |a - b| := by
  have h0 : (axisPoint n a ha).1 - (axisPoint n b hb).1 =
      EuclideanSpace.single (Fin.last n) (a - b) := by
    change EuclideanSpace.single (Fin.last n) a - EuclideanSpace.single (Fin.last n) b = _
    ext i
    by_cases hi : i = Fin.last n <;> simp [hi]
  rw [h0, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

/-- Two points of the vertical axis, at the heights `a` and `b`, are at hyperbolic distance
`|log (b / a)|`. -/
theorem dist_axisPoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dist (axisPoint n a ha) (axisPoint n b hb) = |Real.log (b / a)| := by
  have h1 : ‖(axisPoint n a ha).1 - (axisPoint n b hb).1‖ ^ 2 = (a - b) ^ 2 := by
    rw [norm_axisPoint_sub, sq_abs]
  have h2 : Real.cosh (dist (axisPoint n a ha) (axisPoint n b hb)) =
      Real.cosh (Real.log (b / a)) := by
    rw [cosh_dist, h1, height_axisPoint, height_axisPoint, Real.cosh_log (div_pos hb ha)]
    field_simp
    ring
  have h3 : |dist (axisPoint n a ha) (axisPoint n b hb)| = |Real.log (b / a)| :=
    le_antisymm (Real.cosh_le_cosh.1 h2.le) (Real.cosh_le_cosh.1 h2.ge)
  rwa [abs_of_nonneg dist_nonneg] at h3

/-- The points of the straight segment between two points of the vertical axis lie on the
vertical axis. -/
theorem segment_axisPoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : I) :
    ∃ h : 0 < (1 - (t : ℝ)) * a + (t : ℝ) * b,
      segment (axisPoint n a ha) (axisPoint n b hb) t =
        axisPoint n ((1 - (t : ℝ)) * a + (t : ℝ) * b) h := by
  have h : 0 < (1 - (t : ℝ)) * a + (t : ℝ) * b := by
    nlinarith [lt_min ha hb, min_le_left a b, min_le_right a b, t.2.1, t.2.2]
  refine ⟨h, Subtype.ext ?_⟩
  change (1 - (t : ℝ)) • EuclideanSpace.single (Fin.last n) a +
    (t : ℝ) • EuclideanSpace.single (Fin.last n) b = EuclideanSpace.single (Fin.last n) _
  ext i
  by_cases hi : i = Fin.last n <;> simp [hi]

/-- The hyperbolic length of the segment of the vertical axis from the height `a` up to the
height `b` is at most `log (b / a)`. -/
theorem eVariationOn_segment_axisPoint_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    eVariationOn (segment (axisPoint n a ha) (axisPoint n b (ha.trans_le hab))) univ ≤
      ENNReal.ofReal (Real.log (b / a)) := by
  have hb : 0 < b := ha.trans_le hab
  have hpos : ∀ t : I, 0 < (1 - (t : ℝ)) * a + (t : ℝ) * b := fun t =>
    (segment_axisPoint (n := n) ha hb t).1
  let g : I → ℝ := fun t => Real.log ((1 - (t : ℝ)) * a + (t : ℝ) * b)
  have hmono : Monotone g := fun s t hst => by
    have hst' : (s : ℝ) ≤ t := hst
    exact Real.log_le_log (hpos s) (by nlinarith)
  have hkey : ∀ s t : I, edist (segment (axisPoint n a ha) (axisPoint n b hb) t)
      (segment (axisPoint n a ha) (axisPoint n b hb) s) = edist (g t) (g s) := by
    intro s t
    obtain ⟨hs, hs'⟩ := segment_axisPoint (n := n) ha hb s
    obtain ⟨ht, ht'⟩ := segment_axisPoint (n := n) ha hb t
    rw [hs', ht', edist_dist, edist_dist, dist_axisPoint, Real.dist_eq, abs_sub_comm,
      Real.log_div hs.ne' ht.ne']
  have h1 : eVariationOn (segment (axisPoint n a ha) (axisPoint n b hb)) univ =
      eVariationOn g univ := by
    simp only [eVariationOn, hkey]
  have h2 := ((hmono.monotoneOn univ).eVariationOn_eq (mem_univ (0 : I)) (mem_univ (1 : I))).le
  have h3 : (univ : Set I) ∩ Icc 0 1 = univ := by
    rw [univ_inter]
    exact eq_univ_of_forall fun s => ⟨unitInterval.nonneg' (t := s), unitInterval.le_one' (t := s)⟩
  rw [h3] at h2
  rw [h1]
  refine h2.trans (le_of_eq ?_)
  simp only [g, Set.Icc.coe_zero, Set.Icc.coe_one]
  rw [Real.log_div hb.ne' ha.ne']
  norm_num

end HalfSpaceModel

end Hyperbolic
