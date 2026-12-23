/-
Busemann functions of hyperbolic space in coordinates.
-/
import Canon.Lemmas.Links.Hyperbolic.BoundaryMap
import Canon.Published.Hyperbolic.Busemann

/-!
# Busemann functions in coordinates

The Busemann function of a point at infinity is the logarithm of the quotient of the levels of two
horospheres. The isometries carry Busemann functions, horospheres and horoballs to one another.

## Main results

* `Published.Hyperbolic.tendsto_busemann`: the limit that defines the Busemann function exists.
* `Published.Hyperbolic.exp_busemann`: its exponential as a quotient of levels.
* `Published.Hyperbolic.busemann_apply`: the Busemann functions of isometric points.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The Busemann function is the logarithm of a quotient of levels. -/
theorem busemann_eq_log (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x : HalfSpaceModel n) :
    busemann p o x = Real.log (horoLevel p x / horoLevel p o) :=
  (tendsto_dist_sub_dist p o x).limUnder_eq

/-- The limit that defines the Busemann function exists. -/
theorem tendsto_busemann (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x : HalfSpaceModel n) :
    Tendsto (fun y => dist x y - dist o y) (nhdsAtInfinity p) (𝓝 (busemann p o x)) := by
  rw [busemann_eq_log]
  exact tendsto_dist_sub_dist p o x

/-- The exponential of the Busemann function is a quotient of levels. -/
theorem exp_busemann (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x : HalfSpaceModel n) :
    Real.exp (busemann p o x) = horoLevel p x / horoLevel p o := by
  rw [busemann_eq_log, Real.exp_log (div_pos (horoLevel_pos p x) (horoLevel_pos p o))]

/-- The Busemann functions of isometric points at infinity. -/
theorem busemann_apply (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x : HalfSpaceModel n) :
    busemann (boundaryMap g p) (g o) (g x) = busemann p o x :=
  tendsto_nhds_unique ((tendsto_busemann _ (g o) (g x)).comp (tendsto_boundaryMap g p))
    ((tendsto_busemann p o x).congr fun y => by
      rw [Function.comp_apply, g.dist_eq, g.dist_eq])

/-- A point is in the horoball at `p` bounded by the horosphere through `o` if its level is smaller
than that of `o`. -/
theorem mem_horoball_iff {p : OnePoint (EuclideanSpace ℝ (Fin n))} {o x : HalfSpaceModel n} :
    x ∈ horoball p o ↔ horoLevel p x < horoLevel p o := by
  change busemann p o x < 0 ↔ _
  rw [← Real.exp_lt_one_iff, exp_busemann, div_lt_one (horoLevel_pos p o)]

/-- A point is on the horosphere at `p` through `o` if its level is that of `o`. -/
theorem mem_horosphere_iff {p : OnePoint (EuclideanSpace ℝ (Fin n))} {o x : HalfSpaceModel n} :
    x ∈ horosphere p o ↔ horoLevel p x = horoLevel p o := by
  change busemann p o x = 0 ↔ _
  rw [← Real.exp_eq_one_iff, exp_busemann, div_eq_one_iff_eq (horoLevel_pos p o).ne']

/-- The horoball at `∞` consists of the points above its horosphere. -/
theorem mem_horoball_infty {o x : HalfSpaceModel n} :
    x ∈ horoball OnePoint.infty o ↔ o.height < x.height :=
  mem_horoball_iff.trans (inv_lt_inv₀ x.2 o.2)

/-- The horosphere at `∞` through a point is the horizontal plane through it. -/
theorem mem_horosphere_infty {o x : HalfSpaceModel n} :
    x ∈ horosphere OnePoint.infty o ↔ x.height = o.height :=
  mem_horosphere_iff.trans inv_inj

/-- Some points have an arbitrarily small level. -/
theorem exists_horoLevel_lt (p : OnePoint (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : 0 < c) :
    ∃ x : HalfSpaceModel n, horoLevel p x < c := by
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨point 0 (2 / c) (by positivity), ?_⟩
    rw [horoLevel_infty_point, inv_div]
    linarith
  | coe a =>
    refine ⟨point a (c / 2) (by positivity), ?_⟩
    rw [horoLevel_coe_point, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, sq,
      mul_self_div_self]
    linarith

/-- Two horoballs at the same point at infinity meet. -/
theorem nonempty_horoball_inter (p : OnePoint (EuclideanSpace ℝ (Fin n)))
    (o o' : HalfSpaceModel n) : (horoball p o ∩ horoball p o').Nonempty := by
  obtain ⟨x, hx⟩ := exists_horoLevel_lt p (lt_min (horoLevel_pos p o) (horoLevel_pos p o'))
  exact ⟨x, mem_horoball_iff.2 (hx.trans_le (min_le_left _ _)),
    mem_horoball_iff.2 (hx.trans_le (min_le_right _ _))⟩

/-- An isometry carries horoballs to horoballs. -/
theorem image_horoball (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o : HalfSpaceModel n) :
    g '' horoball p o = horoball (boundaryMap g p) (g o) := by
  ext x
  obtain ⟨y, rfl⟩ := g.surjective x
  rw [g.injective.mem_set_image]
  change busemann p o y < 0 ↔ busemann _ _ _ < 0
  rw [busemann_apply]

/-- An isometry carries horospheres to horospheres. -/
theorem image_horosphere (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o : HalfSpaceModel n) :
    g '' horosphere p o = horosphere (boundaryMap g p) (g o) := by
  ext x
  obtain ⟨y, rfl⟩ := g.surjective x
  rw [g.injective.mem_set_image]
  change busemann p o y = 0 ↔ busemann _ _ _ = 0
  rw [busemann_apply]

end Published.Hyperbolic

end
