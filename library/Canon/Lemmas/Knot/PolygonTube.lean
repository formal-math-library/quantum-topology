/-
A simple closed polygon of Euclidean 3-space, or of arcs of great circles in the 3-sphere, is the
core circle of an embedded solid torus.
-/
import Canon.Lemmas.Knot.CyclicArcs
import Canon.Lemmas.PiecewiseLinear.CubeSphere
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.CompactOpen

/-!
# Solid tori around simple closed polygons

Let `P (i, s) = (1 - s) • v i + s • v (i + 1)` be a closed polygonal path through points
`v 0, …, v n` of Euclidean `3`-space that passes through no point twice.  The main result,
`Knot.exists_solidTorus_of_closedPolygon`, is a continuous injective map of the solid torus
`S¹ × D²` into Euclidean `3`-space that maps the core circle `S¹ × {0}` onto the set of the points
of the path.

## The construction

Choose a vector `e` with nonzero third coordinate that lies in no plane spanned by two consecutive
edges (`Knot.PolygonTube.exists_apply_two_ne_zero_and_notMem_span`).  At each vertex there is a
linear functional that is positive on the two edges at the vertex and on `e`
(`Knot.PolygonTube.exists_functional_pos`, by the Hahn–Banach theorem); along an edge the
functionals at its two ends are interpolated (`Knot.PolygonTube.edgeFunctional`).  The disc over a
point of the polygon is the horizontal disc of a small radius, projected along `e` into the kernel
of the functional at that point and moved to the point (`Knot.PolygonTube.slant`).

The discs over distinct points are disjoint (`Knot.PolygonTube.Data.eq_and_eq`): over one edge and
over consecutive edges because the functionals are positive on the edges, over other pairs of
edges because these have positive distance (`Knot.PolygonTube.exists_pos_le_norm_lineMap_sub`).
The discs thus form a closed chain of arcs without self-intersection in the space of continuous
maps of the disc, and the circle that parametrizes this chain
(`Knot.exists_circle_embedding_of_chain`) parametrizes the solid torus.

## Polygons of arcs of great circles

A closed polygon on the boundary of the cube `[-1, 1]⁴`, seen from the origin, is a closed curve
of arcs of great circles on the round `3`-sphere.  The second main result,
`Knot.exists_solidTorus_of_closedPolygon_sphere`, is a continuous injective map of the solid torus
into the round `3`-sphere that maps the core circle onto this curve, provided that the polygon
passes through no point twice.

The space `ℝ⁴` is identified with the quaternions.  The vector fields `x ↦ x * u`, for `u` an
imaginary quaternion, form a frame on the sphere, and along the arc from `a` to `b` the velocity
is, in this frame, a positive multiple of the imaginary part of `star a * b`.  So the arcs play
the part of the straight edges of the first construction, with the imaginary quaternions in the
place of Euclidean `3`-space: the disc over the point `p` consists of the quaternions
`p * (1 + ε • m)`, for `m` in a slanted disc of imaginary quaternions, and discs over distinct
points contain no two quaternions of which one is a positive multiple of the other
(`Knot.PolygonTube.RayData.eq_and_eq`, `Knot.exists_rayTube_of_closedPolygon`).
-/

open Set Metric Quaternion

namespace Knot

namespace PolygonTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The functional at the parameter `s` of the `i`-th edge of a closed polygon whose vertices
carry the functionals `ℓ 0, …, ℓ n`: the combination `(1 - s) • ℓ i + s • ℓ (i + 1)`. -/
def edgeFunctional (ℓ : Fin (n + 1) → E →L[ℝ] ℝ) (i : Fin (n + 1)) (s : ℝ) : E →L[ℝ] ℝ :=
  (1 - s) • ℓ i + s • ℓ (i + 1)

/-- The slanted disc: the linear map `w ↦ f e • J w - f (J w) • e` of the plane into the kernel
of the functional `f`. -/
noncomputable def slant (J : ℂ →L[ℝ] E) (e : E) (f : E →L[ℝ] ℝ) (w : ℂ) : E :=
  f e • J w - f (J w) • e

/-- The slanted disc lies in the kernel of the functional. -/
theorem apply_slant (J : ℂ →L[ℝ] E) (e : E) (f : E →L[ℝ] ℝ) (w : ℂ) : f (slant J e f w) = 0 := by
  simp [slant, mul_comm]

theorem slant_zero (J : ℂ →L[ℝ] E) (e : E) (f : E →L[ℝ] ℝ) : slant J e f 0 = 0 := by
  simp [slant]

/-- A bound for the size of the slanted disc. -/
theorem norm_slant_le (J : ℂ →L[ℝ] E) (e : E) (f : E →L[ℝ] ℝ) (w : ℂ) :
    ‖slant J e f w‖ ≤ 2 * ‖f‖ * ‖e‖ * ‖J‖ * ‖w‖ := by
  have h1 : ‖f e‖ ≤ ‖f‖ * ‖e‖ := f.le_opNorm e
  have h2 : ‖J w‖ ≤ ‖J‖ * ‖w‖ := J.le_opNorm w
  have h3 : ‖f (J w)‖ ≤ ‖f‖ * (‖J‖ * ‖w‖) :=
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  calc ‖slant J e f w‖ ≤ ‖f e • J w‖ + ‖f (J w) • e‖ := norm_sub_le _ _
    _ = ‖f e‖ * ‖J w‖ + ‖f (J w)‖ * ‖e‖ := by rw [norm_smul, norm_smul]
    _ ≤ (‖f‖ * ‖e‖) * (‖J‖ * ‖w‖) + (‖f‖ * (‖J‖ * ‖w‖)) * ‖e‖ := by gcongr
    _ = 2 * ‖f‖ * ‖e‖ * ‖J‖ * ‖w‖ := by ring

/-- The slanted disc is embedded if `e` is outside the plane `J` and the kernel of `f`. -/
theorem slant_injective {J : ℂ →L[ℝ] E} {e : E} (hJ : ∀ (w : ℂ) (r : ℝ), J w = r • e → w = 0)
    {f : E →L[ℝ] ℝ} (hf : f e ≠ 0) : Function.Injective (slant J e f) := by
  intro w w' h
  have h1 : f e • J (w - w') = f (J (w - w')) • e := by
    simp only [slant] at h
    simp only [map_sub, smul_sub, sub_smul]
    linear_combination (norm := module) h
  have h2 : J (w - w') = ((f e)⁻¹ * f (J (w - w'))) • e := by
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hf, one_smul]
  exact sub_eq_zero.1 (hJ _ _ h2)

/-- The functionals along an edge depend affinely on the parameter. -/
theorem edgeFunctional_sub_edgeFunctional (ℓ : Fin (n + 1) → E →L[ℝ] ℝ) (i : Fin (n + 1))
    (s t : ℝ) : edgeFunctional ℓ i s - edgeFunctional ℓ i t = (s - t) • (ℓ (i + 1) - ℓ i) := by
  simp only [edgeFunctional]
  module

/-- The slanted disc of a functional along an edge, written out. -/
theorem slant_edgeFunctional (J : ℂ →L[ℝ] E) (e : E) (ℓ : Fin (n + 1) → E →L[ℝ] ℝ)
    (i : Fin (n + 1)) (s : ℝ) (w : ℂ) :
    slant J e (edgeFunctional ℓ i s) w =
      ((1 - s) * ℓ i e + s * ℓ (i + 1) e) • J w -
        ((1 - s) * ℓ i (J w) + s * ℓ (i + 1) (J w)) • e := by
  simp [slant, edgeFunctional]

/-- The functionals along the edges are bounded by a bound for the functionals at the vertices. -/
theorem norm_edgeFunctional_le (ℓ : Fin (n + 1) → E →L[ℝ] ℝ) {L : ℝ} (hL : ∀ i, ‖ℓ i‖ ≤ L)
    (i : Fin (n + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖edgeFunctional ℓ i s‖ ≤ L := by
  have h1 : 0 ≤ 1 - s := by linarith [hs.2]
  calc ‖edgeFunctional ℓ i s‖ ≤ ‖(1 - s) • ℓ i‖ + ‖s • ℓ (i + 1)‖ := norm_add_le _ _
    _ = (1 - s) * ‖ℓ i‖ + s * ‖ℓ (i + 1)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hs.1]
    _ ≤ (1 - s) * L + s * L :=
      add_le_add (mul_le_mul_of_nonneg_left (hL i) h1)
        (mul_le_mul_of_nonneg_left (hL (i + 1)) hs.1)
    _ = L := by ring

/-- Hypotheses on the discs `Q i s w` around a closed polygon with vertices `v`: they lie in the
kernels of the functionals along the edges and have size at most `B`. -/
structure Data (v : Fin (n + 1) → E) (ℓ : Fin (n + 1) → E →L[ℝ] ℝ)
    (Q : Fin (n + 1) → ℝ → ℂ → E) (c Λ B : ℝ) : Prop where
  le_apply (i : Fin (n + 1)) : c ≤ ℓ i (v (i + 1) - v i)
  le_apply_succ (i : Fin (n + 1)) : c ≤ ℓ (i + 1) (v (i + 1) - v i)
  norm_succ_sub_le (i : Fin (n + 1)) : ‖ℓ (i + 1) - ℓ i‖ ≤ Λ
  apply_eq_zero (i : Fin (n + 1)) (s : ℝ) (w : ℂ) : edgeFunctional ℓ i s (Q i s w) = 0
  norm_le (i : Fin (n + 1)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖Q i s w‖ ≤ B

variable {v : Fin (n + 1) → E} {ℓ : Fin (n + 1) → E →L[ℝ] ℝ} {Q : Fin (n + 1) → ℝ → ℂ → E}
  {c Λ B ε : ℝ}

/-- Two discs over points of one edge are disjoint unless the points agree. -/
theorem Data.eq_of_eq (h : Data v ℓ Q c Λ B) (hε : 0 < ε) (hεc : ε * B * Λ < c)
    {i : Fin (n + 1)} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {w w' : ℂ}
    (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (heq : AffineMap.lineMap (v i) (v (i + 1)) s + ε • Q i s w =
      AffineMap.lineMap (v i) (v (i + 1)) t + ε • Q i t w') : s = t := by
  by_contra hst
  have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (h.norm_succ_sub_le i)
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.norm_le i s hs w hw)
  -- the difference of the two points of the edge is a difference of disc vectors
  have h1 : (s - t) • (v (i + 1) - v i) = ε • (Q i t w' - Q i s w) := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module'] at heq
    linear_combination (norm := module) heq
  -- apply the functional at `s`
  have h2 : (s - t) * edgeFunctional ℓ i s (v (i + 1) - v i) =
      ε * edgeFunctional ℓ i s (Q i t w') := by
    have := congrArg (edgeFunctional ℓ i s) h1
    simpa [h.apply_eq_zero] using this
  have h3 : edgeFunctional ℓ i s (Q i t w') = (s - t) * (ℓ (i + 1) - ℓ i) (Q i t w') := by
    have := congrArg (fun f : E →L[ℝ] ℝ => f (Q i t w'))
      (edgeFunctional_sub_edgeFunctional ℓ i s t)
    simp only [sub_apply, smul_apply, smul_eq_mul,
      h.apply_eq_zero, sub_zero] at this
    exact this
  rw [h3] at h2
  have h4 : edgeFunctional ℓ i s (v (i + 1) - v i) = ε * (ℓ (i + 1) - ℓ i) (Q i t w') := by
    have : (s - t) * edgeFunctional ℓ i s (v (i + 1) - v i) =
        (s - t) * (ε * (ℓ (i + 1) - ℓ i) (Q i t w')) := by rw [h2]; ring
    exact mul_left_cancel₀ hst' this
  have h5 : c ≤ edgeFunctional ℓ i s (v (i + 1) - v i) := by
    simp only [edgeFunctional, add_apply, smul_apply,
      smul_eq_mul]
    nlinarith [h.le_apply i, h.le_apply_succ i, hs.1, hs.2]
  have h6 : (ℓ (i + 1) - ℓ i) (Q i t w') ≤ Λ * B := by
    refine (le_abs_self _).trans (((ℓ (i + 1) - ℓ i).le_opNorm _).trans ?_)
    exact mul_le_mul (h.norm_succ_sub_le i) (h.norm_le i t ht w' hw') (norm_nonneg _) hΛ
  nlinarith [mul_le_mul_of_nonneg_left h6 hε.le]

/-- Two discs over points of consecutive edges are disjoint, unless both points are the common
vertex. -/
theorem Data.not_eq_succ (h : Data v ℓ Q c Λ B) (hε : 0 < ε) (hεc : ε * B * Λ < c)
    {i : Fin (n + 1)} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {w w' : ℂ}
    (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) :
    AffineMap.lineMap (v i) (v (i + 1)) s + ε • Q i s w ≠
      AffineMap.lineMap (v (i + 1)) (v (i + 1 + 1)) t + ε • Q (i + 1) t w' := by
  intro heq
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (h.norm_succ_sub_le i)
  have h1 : (1 - s) • (v (i + 1) - v i) + t • (v (i + 1 + 1) - v (i + 1)) =
      ε • (Q i s w - Q (i + 1) t w') := by
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module'] at heq
    linear_combination (norm := module) (-1 : ℝ) • heq
  -- apply the functional of the common vertex
  have h2 : (1 - s) * ℓ (i + 1) (v (i + 1) - v i) + t * ℓ (i + 1) (v (i + 1 + 1) - v (i + 1)) =
      ε * (ℓ (i + 1) (Q i s w) - ℓ (i + 1) (Q (i + 1) t w')) := by
    have := congrArg (ℓ (i + 1)) h1
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at this
    simp only [map_sub]
    exact this
  have hp0 : (1 - s) * ℓ i (Q i s w) + s * ℓ (i + 1) (Q i s w) = 0 := by
    have := h.apply_eq_zero i s w
    simpa [edgeFunctional] using this
  have hq0 : (1 - t) * ℓ (i + 1) (Q (i + 1) t w') + t * ℓ (i + 1 + 1) (Q (i + 1) t w') = 0 := by
    have := h.apply_eq_zero (i + 1) t w'
    simpa [edgeFunctional] using this
  have h5 : ℓ (i + 1) (Q i s w) - ℓ i (Q i s w) ≤ Λ * B := by
    have := (ℓ (i + 1) - ℓ i).le_opNorm (Q i s w)
    rw [sub_apply] at this
    exact (le_abs_self _).trans (this.trans
      (mul_le_mul (h.norm_succ_sub_le i) (h.norm_le i s hs' w hw) (norm_nonneg _) hΛ))
  have h6 : ℓ (i + 1 + 1) (Q (i + 1) t w') - ℓ (i + 1) (Q (i + 1) t w') ≤ Λ * B := by
    have := (ℓ (i + 1 + 1) - ℓ (i + 1)).le_opNorm (Q (i + 1) t w')
    rw [sub_apply] at this
    exact (le_abs_self _).trans (this.trans
      (mul_le_mul (h.norm_succ_sub_le (i + 1)) (h.norm_le (i + 1) t ht w' hw') (norm_nonneg _) hΛ))
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have eb : ℓ (i + 1) (Q i s w) = (1 - s) * (ℓ (i + 1) (Q i s w) - ℓ i (Q i s w)) := by
    linarith [hp0]
  have ea : -ℓ (i + 1) (Q (i + 1) t w') =
      t * (ℓ (i + 1 + 1) (Q (i + 1) t w') - ℓ (i + 1) (Q (i + 1) t w')) := by
    linarith [hq0]
  have e1 : (1 - s) * c ≤ (1 - s) * ℓ (i + 1) (v (i + 1) - v i) :=
    mul_le_mul_of_nonneg_left (h.le_apply_succ i) hs1.le
  have e2 : t * c ≤ t * ℓ (i + 1) (v (i + 1 + 1) - v (i + 1)) :=
    mul_le_mul_of_nonneg_left (h.le_apply (i + 1)) ht.1
  have e3 : ℓ (i + 1) (Q i s w) ≤ (1 - s) * (Λ * B) := by
    rw [eb]
    exact mul_le_mul_of_nonneg_left h5 hs1.le
  have e4 : -ℓ (i + 1) (Q (i + 1) t w') ≤ t * (Λ * B) := by
    rw [ea]
    exact mul_le_mul_of_nonneg_left h6 ht.1
  have h9 : c * ((1 - s) + t) ≤ ε * (Λ * B) * ((1 - s) + t) :=
    calc c * ((1 - s) + t) = (1 - s) * c + t * c := by ring
      _ ≤ (1 - s) * ℓ (i + 1) (v (i + 1) - v i) +
          t * ℓ (i + 1) (v (i + 1 + 1) - v (i + 1)) := add_le_add e1 e2
      _ = ε * (ℓ (i + 1) (Q i s w) - ℓ (i + 1) (Q (i + 1) t w')) := h2
      _ ≤ ε * ((1 - s) * (Λ * B) + t * (Λ * B)) :=
        mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = ε * (Λ * B) * ((1 - s) + t) := by ring
  have h10 : 0 < (1 - s) + t := by linarith [ht.1]
  have h11 : c ≤ ε * (Λ * B) := le_of_mul_le_mul_right h9 h10
  linarith [mul_comm Λ B, mul_assoc ε B Λ]

/-- The discs over two points of a closed polygon are disjoint unless the points agree, provided
that the discs are small against the distance `δ` of edges that are not consecutive. -/
theorem Data.eq_and_eq (h : Data v ℓ Q c Λ B) (hε : 0 < ε) (hεc : ε * B * Λ < c) {δ : ℝ}
    (hδ : ∀ i j : Fin (n + 1), j ≠ i → j ≠ i + 1 → i ≠ j + 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1,
        δ ≤ ‖AffineMap.lineMap (v i) (v (i + 1)) s - AffineMap.lineMap (v j) (v (j + 1)) t‖)
    (hεδ : 2 * ε * B < δ) {i j : Fin (n + 1)} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (heq : AffineMap.lineMap (v i) (v (i + 1)) s + ε • Q i s w =
      AffineMap.lineMap (v j) (v (j + 1)) t + ε • Q j t w') :
    i = j ∧ s = t ∧ Q i s w = Q j t w' := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  by_cases hij : j = i
  · subst hij
    have hst := h.eq_of_eq hε hεc hs' ht' hw hw' heq
    subst hst
    exact ⟨rfl, rfl, smul_right_injective E hε.ne' (add_left_cancel heq)⟩
  by_cases hj : j = i + 1
  · subst hj
    exact absurd heq (h.not_eq_succ hε hεc hs ht' hw hw')
  by_cases hi : i = j + 1
  · subst hi
    exact absurd heq.symm (h.not_eq_succ hε hεc ht hs' hw' hw)
  exfalso
  have h1 := hδ i j hij hj hi s hs' t ht'
  have h2 : AffineMap.lineMap (v i) (v (i + 1)) s - AffineMap.lineMap (v j) (v (j + 1)) t =
      ε • (Q j t w' - Q i s w) := by
    linear_combination (norm := module) heq
  have h3 : ‖ε • (Q j t w' - Q i s w)‖ ≤ ε * (B + B) := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (h.norm_le j t ht' w' hw') (h.norm_le i s hs' w hw)))
      hε.le
  rw [h2] at h1
  linarith

section Polygon

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Two consecutive edges of a closed polygonal path without self-intersection do not point in
opposite directions, and none of them is reduced to a point. -/
theorem eq_zero_of_smul_add_smul_eq_zero (v : Fin (n + 1) → F) (P : Fin (n + 1) × ℝ → F)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) (i : Fin (n + 1)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a • (v (i + 1) - v i) + b • (v (i + 1 + 1) - v (i + 1)) = 0) :
    a = 0 ∧ b = 0 := by
  by_contra hne
  have hab : 0 < a + b := by
    rcases ha.lt_or_eq with ha' | ha'
    · linarith
    · rcases hb.lt_or_eq with hb' | hb'
      · linarith
      · exact absurd ⟨ha'.symm, hb'.symm⟩ hne
  rcases ha.lt_or_eq with ha' | ha'
  · -- a point of the `i`-th edge before its end is a point of the next edge
    have hM : 0 < 2 * (a + b) := by linarith
    have h1 : P (i, 1 - a / (2 * (a + b))) = P (i + 1, b / (2 * (a + b))) := by
      rw [hP, hP, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
      have h' : (a / (2 * (a + b))) • (v (i + 1) - v i) +
          (b / (2 * (a + b))) • (v (i + 1 + 1) - v (i + 1)) = 0 := by
        have := congrArg (fun x : F => (2 * (a + b))⁻¹ • x) h
        simp only [smul_add, smul_smul, smul_zero] at this
        rw [div_eq_inv_mul, div_eq_inv_mul]
        exact this
      linear_combination (norm := module) (-1 : ℝ) • h'
    have ha1 : 0 < a / (2 * (a + b)) := div_pos ha' hM
    have ha2 : a / (2 * (a + b)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM two_pos]
      nlinarith
    have hb1 : 0 ≤ b / (2 * (a + b)) := div_nonneg hb hM.le
    have hb2 : b / (2 * (a + b)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hM two_pos]
      nlinarith
    have h2 := hinj (mk_mem_prod (mem_univ _) ⟨by linarith, by linarith⟩)
      (mk_mem_prod (mem_univ _) ⟨hb1, by linarith⟩) h1
    have h3 : 1 - a / (2 * (a + b)) = b / (2 * (a + b)) := congrArg Prod.snd h2
    have h4 : a / (2 * (a + b)) + b / (2 * (a + b)) = 1 / 2 := by
      field_simp
    linarith
  · -- the next edge is reduced to a point
    have hb' : 0 < b := by linarith
    rw [← ha', zero_smul, zero_add] at h
    have hd : v (i + 1 + 1) - v (i + 1) = 0 := by
      rcases smul_eq_zero.1 h with h' | h'
      · exact absurd h' hb'.ne'
      · exact h'
    have h1 : P (i + 1, 0) = P (i + 1, 1 / 2) := by
      rw [hP, hP, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', hd]
      simp
    have h2 := hinj (mk_mem_prod (mem_univ _) ⟨le_rfl, one_pos⟩)
      (mk_mem_prod (mem_univ _) ⟨by norm_num, by norm_num⟩) h1
    have h3 : (0 : ℝ) = 1 / 2 := congrArg Prod.snd h2
    norm_num at h3

/-- Two closed edges of a closed polygonal path without self-intersection that are neither equal
nor consecutive are disjoint. -/
theorem lineMap_ne_lineMap (v : Fin (n + 1) → F) (P : Fin (n + 1) × ℝ → F)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) {i j : Fin (n + 1)} (h1 : j ≠ i) (h2 : j ≠ i + 1)
    (h3 : i ≠ j + 1) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (v i) (v (i + 1)) s ≠ AffineMap.lineMap (v j) (v (j + 1)) t := by
  intro h
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hend : ∀ k : Fin (n + 1), AffineMap.lineMap (v k) (v (k + 1)) (1 : ℝ) = P (k + 1, 0) := by
    intro k
    rw [hP, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
  rcases hs.2.lt_or_eq with hs1 | hs1 <;> rcases ht.2.lt_or_eq with ht1 | ht1
  · have := hinj (mk_mem_prod (mem_univ _) ⟨hs.1, hs1⟩) (mk_mem_prod (mem_univ _) ⟨ht.1, ht1⟩)
      (by rw [hP, hP]; exact h)
    exact h1 (congrArg Prod.fst this).symm
  · rw [ht1, hend j, ← hP] at h
    have := hinj (mk_mem_prod (mem_univ _) ⟨hs.1, hs1⟩) (mk_mem_prod (mem_univ _) h0) h
    exact h3 (congrArg Prod.fst this)
  · rw [hs1, hend i, ← hP] at h
    have := hinj (mk_mem_prod (mem_univ _) h0) (mk_mem_prod (mem_univ _) ⟨ht.1, ht1⟩) h
    exact h2 (congrArg Prod.fst this).symm
  · rw [hs1, ht1, hend i, hend j] at h
    have := hinj (mk_mem_prod (mem_univ _) h0) (mk_mem_prod (mem_univ _) h0) h
    exact h1 (add_right_cancel (congrArg Prod.fst this)).symm

end Polygon

/-- The edges of a closed polygonal path without self-intersection that are neither equal nor
consecutive have a positive distance. -/
theorem exists_pos_le_norm_lineMap_sub (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin (n + 1), j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        δ ≤ ‖AffineMap.lineMap (v i) (v (i + 1)) s - AffineMap.lineMap (v j) (v (j + 1)) t‖ := by
  have key : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ δ : ℝ, 0 < δ ∧
      (p.2 ≠ p.1 → p.2 ≠ p.1 + 1 → p.1 ≠ p.2 + 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        δ ≤ ‖AffineMap.lineMap (v p.1) (v (p.1 + 1)) s -
          AffineMap.lineMap (v p.2) (v (p.2 + 1)) t‖) := by
    rintro ⟨i, j⟩
    by_cases hadj : j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1
    · have hg : Continuous fun x : ℝ × ℝ => ‖AffineMap.lineMap (v i) (v (i + 1)) x.1 -
          AffineMap.lineMap (v j) (v (j + 1)) x.2‖ := by
        simp only [AffineMap.lineMap_apply_module']
        fun_prop
      obtain ⟨x, hx, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
        (⟨(0, 0), mk_mem_prod ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩⟩ :
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty) hg.continuousOn
      refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2
        (lineMap_ne_lineMap v P hP hinj hadj.1 hadj.2.1 hadj.2.2 hx.1 hx.2)), ?_⟩
      intro _ _ _ s hs t ht
      exact hmin (mk_mem_prod hs ht : (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    · exact ⟨1, one_pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hadj⟩
  choose δ hδpos hδ using key
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min δ
  exact ⟨δ p₀, hδpos p₀, fun i j h1 h2 h3 s hs t ht =>
    (hp₀ (i, j)).trans (hδ (i, j) h1 h2 h3 s hs t ht)⟩

/-- If two vectors `p`, `q` do not point in opposite directions and a third vector `e` is not in
their span, some linear functional is positive on all three. -/
theorem exists_functional_pos {p q e : E}
    (hpq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • p + b • q = 0 → a = 0 ∧ b = 0)
    (he : e ∉ Submodule.span ℝ {p, q}) : ∃ f : E →L[ℝ] ℝ, 0 < f p ∧ 0 < f q ∧ 0 < f e := by
  have h0 : (0 : E) ∉ convexHull ℝ {e, p, q} := by
    intro h
    rw [convexHull_insert ⟨p, mem_insert _ _⟩, convexHull_pair, mem_convexJoin] at h
    obtain ⟨a, ha, b, hb, hab⟩ := h
    rw [mem_singleton_iff] at ha
    subst ha
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hb
    obtain ⟨x', y', hx', hy', hxy', h0⟩ := hab
    by_cases hx0 : x' = 0
    · have hy1 : y' = 1 := by linarith
      rw [hx0, hy1, zero_smul, zero_add, one_smul] at h0
      obtain ⟨h1, h2⟩ := hpq x y hx hy h0
      linarith
    · apply he
      have h1 : x' • a = (-(y' * x)) • p + (-(y' * y)) • q := by
        linear_combination (norm := module) h0
      have h2 : x' • a ∈ Submodule.span ℝ {p, q} := by
        rw [h1]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem _ rfl)))
      exact (Submodule.smul_mem_iff _ hx0).1 h2
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((toFinite {e, p, q}).isClosed_convexHull ℝ) h0
  rw [map_zero] at hu
  have hsub := subset_convexHull ℝ ({e, p, q} : Set E)
  exact ⟨f, hu.trans (hf p (hsub (mem_insert_of_mem _ (mem_insert _ _)))),
    hu.trans (hf q (hsub (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)))),
    hu.trans (hf e (hsub (mem_insert _ _)))⟩

/-- In Euclidean `3`-space some vector with nonzero third coordinate lies in none of the planes
spanned by finitely many given pairs of vectors. -/
theorem exists_apply_two_ne_zero_and_notMem_span {ι : Type*} [Finite ι]
    (a b : ι → EuclideanSpace ℝ (Fin 3)) :
    ∃ e : EuclideanSpace ℝ (Fin 3), e 2 ≠ 0 ∧ ∀ i, e ∉ Submodule.span ℝ {a i, b i} := by
  classical
  obtain ⟨e, he⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun o : Option ι => o.elim
      (LinearMap.ker
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap)
      fun i => Submodule.span ℝ {a i, b i}) (by
    rintro (_ | i) htop
    · have : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
          (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := Submodule.mem_top
      rw [← htop] at this
      simp at this
    · have h1 : Module.finrank ℝ (Submodule.span ℝ ({a i, b i} : Set (EuclideanSpace ℝ (Fin 3))))
          ≤ ({a i, b i} : Finset (EuclideanSpace ℝ (Fin 3))).card := by
        have := finrank_span_finset_le_card (R := ℝ)
          ({a i, b i} : Finset (EuclideanSpace ℝ (Fin 3)))
        rwa [Finset.coe_insert, Finset.coe_singleton] at this
      have h2 : Module.finrank ℝ
          (Submodule.span ℝ ({a i, b i} : Set (EuclideanSpace ℝ (Fin 3)))) = 3 := by
        have : Submodule.span ℝ ({a i, b i} : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := htop
        rw [this, finrank_top, finrank_euclideanSpace_fin]
      have h3 := Finset.card_le_two (a := a i) (b := b i)
      omega)
  exact ⟨e, by simpa using he none, fun i => he (some i)⟩

/-- The inclusion of the plane into Euclidean `3`-space as the plane of the first two
coordinates. -/
noncomputable def planeMap : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

theorem planeMap_apply_zero (w : ℂ) : planeMap w 0 = w.re := by simp [planeMap]

theorem planeMap_apply_one (w : ℂ) : planeMap w 1 = w.im := by simp [planeMap]

theorem planeMap_apply_two (w : ℂ) : planeMap w 2 = 0 := by simp [planeMap]

/-- A vector with nonzero third coordinate is outside the plane of the first two coordinates. -/
theorem eq_zero_of_planeMap_eq_smul {e : EuclideanSpace ℝ (Fin 3)} (he : e 2 ≠ 0) (w : ℂ) (r : ℝ)
    (h : planeMap w = r • e) : w = 0 := by
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [planeMap_apply_two, PiLp.smul_apply, smul_eq_mul] at h2
  have hr : r = 0 := by
    rcases mul_eq_zero.1 h2.symm with h' | h'
    · exact h'
    · exact absurd h' he
  rw [hr, zero_smul] at h
  apply Complex.ext
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    simpa [planeMap_apply_zero] using this
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    simpa [planeMap_apply_one] using this

end PolygonTube

open PolygonTube in
/-- **A simple closed polygon of Euclidean `3`-space is the core circle of an embedded solid
torus.**  Let `P (i, s) = (1 - s) • v i + s • v (i + 1)` be a closed polygonal path through the
points `v 0, …, v n` of Euclidean `3`-space that passes through no point twice.  Then there is a
continuous injective map of the solid torus `S¹ × D²` into Euclidean `3`-space that maps the core
circle `S¹ × {0}` onto the set of the points of the path. -/
theorem exists_solidTorus_of_closedPolygon {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (P : Fin (n + 1) × ℝ → EuclideanSpace ℝ (Fin 3))
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ ν : Circle × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3),
      Continuous ν ∧ Function.Injective ν ∧
        ν '' {p | (p.2 : ℂ) = 0} = P '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  classical
  -- a vector in general position
  obtain ⟨e, he2, hespan⟩ := exists_apply_two_ne_zero_and_notMem_span
    (fun i => v (i + 1) - v i) fun i => v (i + 1 + 1) - v (i + 1)
  -- a functional at each vertex, positive on the two edges at the vertex and on `e`
  have hex : ∀ i : Fin (n + 1), ∃ f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      0 < f (v (i + 1) - v i) ∧ 0 < f (v (i + 1 + 1) - v (i + 1)) ∧ 0 < f e := fun i =>
    exists_functional_pos
      (fun a b ha hb h => eq_zero_of_smul_add_smul_eq_zero v P hP hinj i ha hb h) (hespan i)
  choose F hF1 hF2 hF3 using hex
  set ℓ : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun k => F (k - 1) with hℓ
  have hℓsucc : ∀ i, ℓ (i + 1) = F i := fun i => by rw [hℓ]; simp only [add_sub_cancel_right]
  have hℓ0 : ∀ i, 0 < ℓ i (v (i + 1) - v i) := fun i => by
    have := hF2 (i - 1)
    rwa [sub_add_cancel] at this
  have hℓ1 : ∀ i, 0 < ℓ (i + 1) (v (i + 1) - v i) := fun i => by rw [hℓsucc]; exact hF1 i
  have hℓe : ∀ i, 0 < ℓ i e := fun i => hF3 (i - 1)
  -- the constants
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i : Fin (n + 1) =>
    min (ℓ i (v (i + 1) - v i)) (ℓ (i + 1) (v (i + 1) - v i))
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i : Fin (n + 1) => ‖ℓ (i + 1) - ℓ i‖
  obtain ⟨i₂, hi₂⟩ := Finite.exists_max fun i : Fin (n + 1) => ‖ℓ i‖
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_le_norm_lineMap_sub v P hP hinj
  set c : ℝ := min (ℓ i₀ (v (i₀ + 1) - v i₀)) (ℓ (i₀ + 1) (v (i₀ + 1) - v i₀)) with hc
  set Λ : ℝ := ‖ℓ (i₁ + 1) - ℓ i₁‖ with hΛ
  set B : ℝ := 2 * ‖ℓ i₂‖ * ‖e‖ * ‖planeMap‖ with hB
  have hc0 : 0 < c := lt_min (hℓ0 i₀) (hℓ1 i₀)
  have hΛ0 : 0 ≤ Λ := norm_nonneg _
  have hB0 : 0 ≤ B := by positivity
  set ε : ℝ := min (c / (2 * (B * Λ + 1))) (δ / (4 * (B + 1))) with hε
  have hX : 0 < 2 * (B * Λ + 1) := by positivity
  have hY : 0 < 4 * (B + 1) := by positivity
  have hε0 : 0 < ε := lt_min (div_pos hc0 hX) (div_pos hδ0 hY)
  have hεc : ε * B * Λ < c := by
    have h1 : ε * (2 * (B * Λ + 1)) ≤ c := (le_div_iff₀ hX).1 (min_le_left _ _)
    nlinarith [mul_nonneg hB0 hΛ0]
  have hεδ : 2 * ε * B < δ := by
    have h1 : ε * (4 * (B + 1)) ≤ δ := (le_div_iff₀ hY).1 (min_le_right _ _)
    nlinarith
  have hdata : Data v ℓ (fun i s w => slant planeMap e (edgeFunctional ℓ i s) w) c Λ B :=
    { le_apply := fun i => (hi₀ i).trans (min_le_left _ _)
      le_apply_succ := fun i => (hi₀ i).trans (min_le_right _ _)
      norm_succ_sub_le := hi₁
      apply_eq_zero := fun i s w => apply_slant _ _ _ _
      norm_le := fun i s hs w hw => by
        have h1 := norm_slant_le planeMap e (edgeFunctional ℓ i s) w
        have h2 := norm_edgeFunctional_le ℓ hi₂ i hs
        calc ‖slant planeMap e (edgeFunctional ℓ i s) w‖
            ≤ 2 * ‖edgeFunctional ℓ i s‖ * ‖e‖ * ‖planeMap‖ * ‖w‖ := h1
          _ ≤ 2 * ‖ℓ i₂‖ * ‖e‖ * ‖planeMap‖ * 1 := by gcongr
          _ = B := by rw [hB]; ring }
  have hslinj : ∀ (i : Fin (n + 1)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      Function.Injective (slant planeMap e (edgeFunctional ℓ i s)) := fun i s hs =>
    slant_injective (eq_zero_of_planeMap_eq_smul he2) (by
      have h1 : 0 ≤ 1 - s := by linarith [hs.2]
      have : 0 < edgeFunctional ℓ i s e := by
        simp only [edgeFunctional, add_apply, smul_apply, smul_eq_mul]
        rcases hs.1.lt_or_eq with h | h
        · nlinarith [hℓe i, hℓe (i + 1)]
        · rw [← h]; simpa using hℓe i
      exact this.ne')
  -- the chain of arcs in the space of maps of the disc
  let Pc : Fin (n + 1) × ℝ → C(closedBall (0 : ℂ) 1, EuclideanSpace ℝ (Fin 3)) := fun p =>
    ⟨fun w => AffineMap.lineMap (v p.1) (v (p.1 + 1)) p.2 +
      ε • slant planeMap e (edgeFunctional ℓ p.1 p.2) (w : ℂ), by
      simp only [slant]
      fun_prop⟩
  have hPc : ∀ i s (w : closedBall (0 : ℂ) 1), Pc (i, s) w =
      AffineMap.lineMap (v i) (v (i + 1)) s + ε • slant planeMap e (edgeFunctional ℓ i s) (w : ℂ) :=
    fun i s w => rfl
  have hcont : ∀ i, ContinuousOn (fun s => Pc (i, s)) (Icc 0 1) := by
    intro i
    refine Continuous.continuousOn (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    have : (Function.uncurry fun (s : ℝ) (w : closedBall (0 : ℂ) 1) => Pc (i, s) w) =
        fun x : ℝ × closedBall (0 : ℂ) 1 => AffineMap.lineMap (v i) (v (i + 1)) x.1 +
          ε • slant planeMap e (edgeFunctional ℓ i x.1) (x.2 : ℂ) := rfl
    rw [this]
    simp only [slant_edgeFunctional, AffineMap.lineMap_apply_module']
    fun_prop
  have hglue : ∀ i, Pc (i, 1) = Pc (i + 1, 0) := by
    intro i
    ext1 w
    rw [hPc, hPc]
    simp [edgeFunctional]
  have hinjc : InjOn Pc (univ ×ˢ Ico (0 : ℝ) 1) := by
    rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, t⟩ ⟨-, ht⟩ h
    have h0 := DFunLike.congr_fun h ⟨0, by simp⟩
    rw [hPc, hPc] at h0
    simp only [slant_zero, smul_zero, add_zero] at h0
    exact hinj (mk_mem_prod (mem_univ _) hs) (mk_mem_prod (mem_univ _) ht)
      (by rw [hP, hP]; exact h0)
  obtain ⟨γ, hγ, hγr⟩ := exists_circle_embedding_of_chain Pc hcont hglue hinjc
  have hγP : ∀ z, ∃ i s, s ∈ Ico (0 : ℝ) 1 ∧ γ z = Pc (i, s) := by
    intro z
    have : γ z ∈ Pc '' (univ ×ˢ Ico (0 : ℝ) 1) := by rw [← hγr]; exact mem_range_self z
    obtain ⟨⟨i, s⟩, ⟨-, hs⟩, h⟩ := this
    exact ⟨i, s, hs, h.symm⟩
  refine ⟨fun p => γ p.1 p.2, (hγ.continuous.comp continuous_fst).eval continuous_snd, ?_, ?_⟩
  · rintro ⟨z, w⟩ ⟨z', w'⟩ h
    obtain ⟨i, s, hs, hz⟩ := hγP z
    obtain ⟨j, t, ht, hz'⟩ := hγP z'
    have h' : Pc (i, s) w = Pc (j, t) w' := by rw [← hz, ← hz']; exact h
    rw [hPc, hPc] at h'
    obtain ⟨rfl, rfl, hQ⟩ := hdata.eq_and_eq hε0 hεc hδ hεδ hs ht
      (mem_closedBall_zero_iff.1 w.2) (mem_closedBall_zero_iff.1 w'.2) h'
    have hw : (w : ℂ) = w' := hslinj i s ⟨hs.1, hs.2.le⟩ hQ
    have hzz : z = z' := hγ.injective (hz.trans hz'.symm)
    exact Prod.ext hzz (Subtype.ext hw)
  · ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      have hw' : (w : ℂ) = 0 := hw
      obtain ⟨i, s, hs, hz⟩ := hγP z
      refine ⟨(i, s), mk_mem_prod (mem_univ _) hs, ?_⟩
      show P (i, s) = γ z w
      rw [hz, hPc, hw', slant_zero, smul_zero, add_zero, hP]
    · rintro ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
      have : Pc (i, s) ∈ range γ := by
        rw [hγr]
        exact ⟨(i, s), mk_mem_prod (mem_univ _) hs, rfl⟩
      obtain ⟨z, hz⟩ := this
      refine ⟨(z, ⟨0, by simp⟩), rfl, ?_⟩
      show γ z ⟨0, _⟩ = P (i, s)
      rw [hz, hPc, slant_zero, smul_zero, add_zero, hP]

/-! ### Polygons of arcs of great circles -/

namespace PolygonTube

variable {n : ℕ}

/-- The imaginary part of a quaternion, as a continuous linear map. -/
noncomputable def imCLM : ℍ →L[ℝ] ℍ :=
  ContinuousLinearMap.id ℝ ℍ - (innerSL ℝ (1 : ℍ)).smulRight (1 : ℍ)

theorem imCLM_apply (q : ℍ) : imCLM q = q.im := by
  apply Quaternion.ext <;> simp [imCLM, Quaternion.inner_def]

theorem imCLM_coe (r : ℝ) : imCLM (r : ℍ) = 0 := by
  rw [imCLM_apply]; simp

theorem imCLM_of_re_eq_zero {q : ℍ} (hq : q.re = 0) : imCLM q = q := by
  rw [imCLM_apply]
  apply Quaternion.ext <;> simp [hq]

/-- The real part of a quaternion is bounded by its norm. -/
theorem abs_re_le_norm (q : ℍ) : |q.re| ≤ ‖q‖ := by
  have h : q.re = inner ℝ q (1 : ℍ) := by simp [Quaternion.inner_def]
  rw [h]
  simpa using abs_real_inner_le_norm q (1 : ℍ)

/-- The imaginary part of a quaternion is bounded by its norm. -/
theorem norm_im_le (q : ℍ) : ‖q.im‖ ≤ ‖q‖ := by
  have h1 : ‖q.im‖ * ‖q.im‖ ≤ ‖q‖ * ‖q‖ := by
    rw [← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
    nlinarith [sq_nonneg q.re]
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 h1

/-- Along the segment from `a` to `b` the product `star p * q` of two points has the imaginary part
of `star a * b`, multiplied by the difference of the parameters, as its imaginary part. -/
theorem star_lineMap_mul_lineMap (a b : ℍ) (s t : ℝ) :
    star (AffineMap.lineMap a b s) * AffineMap.lineMap a b t =
      ((star (AffineMap.lineMap a b s) * AffineMap.lineMap a b t).re : ℍ) +
        (t - s) • (star a * b).im := by
  apply Quaternion.ext <;>
    simp [AffineMap.lineMap_apply_module'] <;> ring

/-- The points of a segment are bounded by a bound for its end points. -/
theorem norm_lineMap_le {a b : ℍ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖AffineMap.lineMap a b s‖ ≤ M := by
  have h1 : 0 ≤ 1 - s := by linarith [hs.2]
  rw [AffineMap.lineMap_apply_module]
  calc ‖(1 - s) • a + s • b‖ ≤ ‖(1 - s) • a‖ + ‖s • b‖ := norm_add_le _ _
    _ = (1 - s) * ‖a‖ + s * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hs.1]
    _ ≤ (1 - s) * M + s * M :=
      add_le_add (mul_le_mul_of_nonneg_left ha h1) (mul_le_mul_of_nonneg_left hb hs.1)
    _ = M := by ring

/-- Hypotheses on the discs `N i s w` of imaginary quaternions around a closed polygon of arcs of
great circles with vertices `v`. -/
structure RayData (v : Fin (n + 1) → ℍ) (ℓ : Fin (n + 1) → ℍ →L[ℝ] ℝ)
    (N : Fin (n + 1) → ℝ → ℂ → ℍ) (c Λ L B M : ℝ) : Prop where
  le_apply (i : Fin (n + 1)) : c ≤ ℓ i (star (v i) * v (i + 1)).im
  le_apply_succ (i : Fin (n + 1)) : c ≤ ℓ (i + 1) (star (v i) * v (i + 1)).im
  norm_succ_sub_le (i : Fin (n + 1)) : ‖ℓ (i + 1) - ℓ i‖ ≤ Λ
  norm_functional_le (i : Fin (n + 1)) : ‖ℓ i‖ ≤ L
  apply_coe (i : Fin (n + 1)) (r : ℝ) : ℓ i (r : ℍ) = 0
  norm_vertex_le (i : Fin (n + 1)) : ‖v i‖ ≤ M
  re_eq_zero (i : Fin (n + 1)) (s : ℝ) (w : ℂ) : (N i s w).re = 0
  apply_eq_zero (i : Fin (n + 1)) (s : ℝ) (w : ℂ) : edgeFunctional ℓ i s (N i s w) = 0
  norm_le (i : Fin (n + 1)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖N i s w‖ ≤ B

variable {v : Fin (n + 1) → ℍ} {ℓ : Fin (n + 1) → ℍ →L[ℝ] ℝ} {N : Fin (n + 1) → ℝ → ℂ → ℍ}
  {c Λ L B M ε : ℝ}

/-- The key computation.  Let `p` and `q` be the points of the parameters `s` and `t` on one arc,
and let `x = q * (1 + ε • m)` be a point of the disc over `q`.  The functional at `p`, applied to
`star p * x`, is the difference `t - s` times a number that is positive once `ε` is small. -/
theorem RayData.apply_star_mul (h : RayData v ℓ N c Λ L B M) (hε : 0 ≤ ε) (i : Fin (n + 1))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ D : ℝ, c - ε * (M ^ 2 * B * (Λ + L)) ≤ D ∧
      edgeFunctional ℓ i s (star (AffineMap.lineMap (v i) (v (i + 1)) s) *
        (AffineMap.lineMap (v i) (v (i + 1)) t * (1 + ε • N i t w))) = (t - s) * D := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.norm_vertex_le i)
  have hΛ : 0 ≤ Λ := le_trans (norm_nonneg (ℓ (i + 1) - ℓ i)) (h.norm_succ_sub_le i)
  have hL : 0 ≤ L := le_trans (norm_nonneg (ℓ i)) (h.norm_functional_le i)
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.norm_le i t ht w hw)
  set U : ℍ := (star (v i) * v (i + 1)).im with hU
  set R : ℝ := (star (AffineMap.lineMap (v i) (v (i + 1)) s) *
    AffineMap.lineMap (v i) (v (i + 1)) t).re with hR
  set f := edgeFunctional ℓ i s with hf
  refine ⟨f U - ε * R * (ℓ (i + 1) (N i t w) - ℓ i (N i t w)) + ε * f (U * N i t w), ?_, ?_⟩
  · -- the bound
    have h1 : c ≤ f U := by
      simp only [hf, edgeFunctional, add_apply, smul_apply, smul_eq_mul]
      nlinarith [h.le_apply i, h.le_apply_succ i, hs.1, hs.2]
    have h2 : |R| ≤ M * M := by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_lineMap_le (h.norm_vertex_le i) (h.norm_vertex_le (i + 1)) hs)
        (norm_lineMap_le (h.norm_vertex_le i) (h.norm_vertex_le (i + 1)) ht) (norm_nonneg _) hM
    have h3 : |ℓ (i + 1) (N i t w) - ℓ i (N i t w)| ≤ Λ * B := by
      rw [← sub_apply]
      exact ((ℓ (i + 1) - ℓ i).le_opNorm _).trans
        (mul_le_mul (h.norm_succ_sub_le i) (h.norm_le i t ht w hw) (norm_nonneg _) hΛ)
    have h4 : ‖U‖ ≤ M * M := by
      refine (norm_im_le _).trans ?_
      rw [norm_mul, norm_star]
      exact mul_le_mul (h.norm_vertex_le i) (h.norm_vertex_le (i + 1)) (norm_nonneg _) hM
    have h5 : |f (U * N i t w)| ≤ L * (M * M * B) := by
      refine (f.le_opNorm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul (norm_edgeFunctional_le ℓ h.norm_functional_le i hs)
        (mul_le_mul h4 (h.norm_le i t ht w hw) (norm_nonneg _) (by positivity))
        (by positivity) hL
    have h6 : |R * (ℓ (i + 1) (N i t w) - ℓ i (N i t w))| ≤ M * M * (Λ * B) := by
      rw [abs_mul]
      exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    have h7 : ε * R * (ℓ (i + 1) (N i t w) - ℓ i (N i t w)) ≤ ε * (M * M * (Λ * B)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h6) hε
    have h8 : -(ε * (L * (M * M * B))) ≤ ε * f (U * N i t w) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le h5) hε
    nlinarith
  · -- the identity
    have e1 : star (AffineMap.lineMap (v i) (v (i + 1)) s) *
        (AffineMap.lineMap (v i) (v (i + 1)) t * (1 + ε • N i t w)) =
        (R : ℍ) + (t - s) • U + (ε * R) • N i t w + (ε * (t - s)) • (U * N i t w) := by
      rw [← mul_assoc, star_lineMap_mul_lineMap, ← hR, ← hU]
      rw [add_mul, mul_add, mul_add, mul_one, mul_one, mul_smul_comm, Quaternion.coe_mul_eq_smul,
        smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (t - s) ε]
      abel
    have e2 : f (R : ℍ) = 0 := by
      simp only [hf, edgeFunctional, add_apply, smul_apply, h.apply_coe, smul_zero, add_zero]
    have e3 : f (N i t w) = (s - t) * (ℓ (i + 1) (N i t w) - ℓ i (N i t w)) := by
      have h1 := congrArg (fun g : ℍ →L[ℝ] ℝ => g (N i t w))
        (edgeFunctional_sub_edgeFunctional ℓ i s t)
      simp only [sub_apply, smul_apply, smul_eq_mul, h.apply_eq_zero, sub_zero] at h1
      exact h1
    rw [e1, map_add, map_add, map_add, map_smul, map_smul, map_smul, e2, e3]
    simp only [smul_eq_mul]
    ring

/-- Two discs over points of one arc are disjoint, also up to positive factors, unless the points
agree. -/
theorem RayData.eq_of_eq (h : RayData v ℓ N c Λ L B M) (hε : 0 ≤ ε)
    (hεc : ε * (M ^ 2 * B * (Λ + L)) < c) {i : Fin (n + 1)} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) {r : ℝ} (hr : 0 < r)
    (heq : AffineMap.lineMap (v i) (v (i + 1)) s * (1 + ε • N i s w) =
      r • (AffineMap.lineMap (v i) (v (i + 1)) t * (1 + ε • N i t w'))) : s = t := by
  obtain ⟨D₁, -, h1⟩ := h.apply_star_mul hε i hs hs hw
  obtain ⟨D₂, hD₂, h2⟩ := h.apply_star_mul hε i hs ht hw'
  rw [heq, mul_smul_comm, map_smul, h2, sub_self, zero_mul, smul_eq_mul] at h1
  have hD : 0 < D₂ := by linarith
  rcases mul_eq_zero.1 h1 with h3 | h3
  · exact absurd h3 hr.ne'
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 hD.ne'

/-- Two discs over points of consecutive arcs are disjoint, also up to positive factors, unless
both points are the common vertex. -/
theorem RayData.not_eq_succ (h : RayData v ℓ N c Λ L B M) (hε : 0 ≤ ε)
    (hεc : ε * (M ^ 2 * B * (Λ + L)) < c) {i : Fin (n + 1)} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    AffineMap.lineMap (v i) (v (i + 1)) s * (1 + ε • N i s w) ≠
      r • (AffineMap.lineMap (v (i + 1)) (v (i + 1 + 1)) t * (1 + ε • N (i + 1) t w')) := by
  intro heq
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨D₁, hD₁, h1⟩ := h.apply_star_mul hε i h1' ⟨hs.1, hs.2.le⟩ hw
  obtain ⟨D₂, hD₂, h2⟩ := h.apply_star_mul hε (i + 1) h0 ht hw'
  have e1 : edgeFunctional ℓ i 1 = ℓ (i + 1) := by simp [edgeFunctional]
  have e2 : edgeFunctional ℓ (i + 1) 0 = ℓ (i + 1) := by simp [edgeFunctional]
  rw [e1, AffineMap.lineMap_apply_one, heq, mul_smul_comm, map_smul] at h1
  rw [e2, AffineMap.lineMap_apply_zero] at h2
  rw [h2, smul_eq_mul, sub_zero] at h1
  have hD₁' : 0 < D₁ := by linarith
  have hD₂' : 0 < D₂ := by linarith
  have h3 : (s - 1) * D₁ < 0 := mul_neg_of_neg_of_pos (by linarith [hs.2]) hD₁'
  have h4 : 0 ≤ r * (t * D₂) := mul_nonneg hr.le (mul_nonneg ht.1 hD₂'.le)
  linarith

/-- The discs over two points of a closed polygon of arcs of great circles are disjoint, also up
to positive factors, unless the points agree. -/
theorem RayData.eq_and_eq (h : RayData v ℓ N c Λ L B M) (hε : 0 < ε)
    (hεc : ε * (M ^ 2 * B * (Λ + L)) < c) {m₀ C δ : ℝ} (hm₀ : 0 < m₀)
    (hm : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, m₀ ≤ ‖AffineMap.lineMap (v i) (v (i + 1)) s‖)
    (hC : M * (1 + ε * B) ≤ C * m₀)
    (hδ : ∀ i j : Fin (n + 1), j ≠ i → j ≠ i + 1 → i ≠ j + 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) C,
        δ ≤ ‖AffineMap.lineMap (v i) (v (i + 1)) s - r • AffineMap.lineMap (v j) (v (j + 1)) t‖)
    (hεδ : ε * (M * B * (1 + C)) < δ) {i j : Fin (n + 1)} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) {r : ℝ} (hr : 0 < r)
    (heq : AffineMap.lineMap (v i) (v (i + 1)) s * (1 + ε • N i s w) =
      r • (AffineMap.lineMap (v j) (v (j + 1)) t * (1 + ε • N j t w'))) :
    i = j ∧ s = t ∧ N i s w = N j t w' := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  by_cases hij : j = i
  · subst hij
    have hst := h.eq_of_eq hε.le hεc hs' ht' hw hw' hr heq
    subst hst
    refine ⟨rfl, rfl, ?_⟩
    have hp : AffineMap.lineMap (v j) (v (j + 1)) s ≠ 0 := by
      intro h0
      have := hm j s hs'
      rw [h0, norm_zero] at this
      linarith
    rw [← mul_smul_comm] at heq
    have h1 : (1 : ℍ) + ε • N j s w = r • (1 + ε • N j s w') := mul_left_cancel₀ hp heq
    have h2 : r = 1 := by
      have := congrArg (fun x : ℍ => x.re) h1
      simp only [Quaternion.re_add, Quaternion.re_one, Quaternion.re_smul, h.re_eq_zero,
        smul_eq_mul, mul_zero, add_zero, mul_one] at this
      exact this.symm
    rw [h2, one_smul] at h1
    exact smul_right_injective ℍ hε.ne' (add_left_cancel h1)
  by_cases hj : j = i + 1
  · subst hj
    exact absurd heq (h.not_eq_succ hε.le hεc hs ht' hw hw' hr)
  by_cases hi : i = j + 1
  · subst hi
    have heq' : AffineMap.lineMap (v j) (v (j + 1)) t * (1 + ε • N j t w') =
        r⁻¹ • (AffineMap.lineMap (v (j + 1)) (v (j + 1 + 1)) s * (1 + ε • N (j + 1) s w)) := by
      rw [heq, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact absurd heq' (h.not_eq_succ hε.le hεc ht hs' hw' hw (inv_pos.2 hr))
  exfalso
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.norm_vertex_le i)
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.norm_le i s hs' w hw)
  set p := AffineMap.lineMap (v i) (v (i + 1)) s with hp
  set q := AffineMap.lineMap (v j) (v (j + 1)) t with hq
  have hpM : ‖p‖ ≤ M := norm_lineMap_le (h.norm_vertex_le i) (h.norm_vertex_le (i + 1)) hs'
  have hqM : ‖q‖ ≤ M := norm_lineMap_le (h.norm_vertex_le j) (h.norm_vertex_le (j + 1)) ht'
  -- the factor is bounded
  have hrC : r ≤ C := by
    have h1 : ‖p * (1 + ε • N i s w)‖ ≤ M * (1 + ε * B) := by
      rw [norm_mul]
      refine mul_le_mul hpM ?_ (norm_nonneg _) hM
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_smul, Real.norm_of_nonneg hε.le]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.norm_le i s hs' w hw) hε.le)
    have h2 : m₀ ≤ ‖q * (1 + ε • N j t w')‖ := by
      rw [norm_mul]
      have h3 : 1 ≤ ‖(1 : ℍ) + ε • N j t w'‖ := by
        refine le_trans ?_ (abs_re_le_norm _)
        simp [h.re_eq_zero]
      calc m₀ = m₀ * 1 := (mul_one _).symm
        _ ≤ ‖q‖ * ‖(1 : ℍ) + ε • N j t w'‖ := mul_le_mul (hm j t ht') h3 zero_le_one (norm_nonneg _)
    have h4 : r * m₀ ≤ C * m₀ := by
      calc r * m₀ ≤ r * ‖q * (1 + ε • N j t w')‖ := mul_le_mul_of_nonneg_left h2 hr.le
        _ = ‖p * (1 + ε • N i s w)‖ := by rw [heq, norm_smul, Real.norm_of_nonneg hr.le]
        _ ≤ M * (1 + ε * B) := h1
        _ ≤ C * m₀ := hC
    exact le_of_mul_le_mul_right h4 hm₀
  have h1 := hδ i j hij hj hi s hs' t ht' r ⟨hr.le, hrC⟩
  have h2 : p - r • q = (r * ε) • (q * N j t w') - ε • (p * N i s w) := by
    have : p + ε • (p * N i s w) = r • q + (r * ε) • (q * N j t w') := by
      have h3 := heq
      rw [mul_add, mul_one, mul_smul_comm, mul_add, mul_one, mul_smul_comm, smul_add,
        smul_smul] at h3
      exact h3
    linear_combination (norm := module) this
  have h3 : ‖(r * ε) • (q * N j t w') - ε • (p * N i s w)‖ ≤ ε * (M * B * (1 + C)) := by
    refine (norm_sub_le _ _).trans ?_
    have e1 : ‖(r * ε) • (q * N j t w')‖ = r * ε * (‖q‖ * ‖N j t w'‖) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr.le hε.le), norm_mul]
    have e2 : ‖ε • (p * N i s w)‖ = ε * (‖p‖ * ‖N i s w‖) := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, norm_mul]
    rw [e1, e2]
    have h4 : ‖q‖ * ‖N j t w'‖ ≤ M * B :=
      mul_le_mul hqM (h.norm_le j t ht' w' hw') (norm_nonneg _) hM
    have h5 : ‖p‖ * ‖N i s w‖ ≤ M * B :=
      mul_le_mul hpM (h.norm_le i s hs' w hw) (norm_nonneg _) hM
    have h6 : r * ε * (‖q‖ * ‖N j t w'‖) ≤ C * ε * (M * B) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hrC hε.le) h4 (by positivity)
        (mul_nonneg (hr.le.trans hrC) hε.le)
    have h7 : ε * (‖p‖ * ‖N i s w‖) ≤ ε * (M * B) := mul_le_mul_of_nonneg_left h5 hε.le
    nlinarith
  rw [h2] at h1
  linarith

section Ray

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Two closed edges of a closed polygonal path that are neither equal nor consecutive contain no
two points of which one is a nonnegative multiple of the other, if this holds for the path. -/
theorem lineMap_ne_smul_lineMap (v : Fin (n + 1) → F) (P : Fin (n + 1) × ℝ → F)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (h0 : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, P p ≠ 0)
    (hray : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      P p = r • P q → p = q) {i j : Fin (n + 1)} (h1 : j ≠ i) (h2 : j ≠ i + 1) (h3 : i ≠ j + 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) :
    AffineMap.lineMap (v i) (v (i + 1)) s ≠ r • AffineMap.lineMap (v j) (v (j + 1)) t := by
  intro h
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hend : ∀ k : Fin (n + 1), AffineMap.lineMap (v k) (v (k + 1)) (1 : ℝ) = P (k + 1, 0) := by
    intro k
    rw [hP, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
  rcases hr.lt_or_eq with hr' | hr'
  · rcases hs.2.lt_or_eq with hs1 | hs1 <;> rcases ht.2.lt_or_eq with ht1 | ht1
    · have := hray _ (mk_mem_prod (mem_univ _) ⟨hs.1, hs1⟩) _
        (mk_mem_prod (mem_univ _) ⟨ht.1, ht1⟩) r hr' (by rw [hP, hP]; exact h)
      exact h1 (congrArg Prod.fst this).symm
    · rw [ht1, hend j, ← hP] at h
      have := hray _ (mk_mem_prod (mem_univ _) ⟨hs.1, hs1⟩) _ (mk_mem_prod (mem_univ _) hz) r hr' h
      exact h3 (congrArg Prod.fst this)
    · rw [hs1, hend i, ← hP] at h
      have := hray _ (mk_mem_prod (mem_univ _) hz) _ (mk_mem_prod (mem_univ _) ⟨ht.1, ht1⟩) r hr' h
      exact h2 (congrArg Prod.fst this).symm
    · rw [hs1, ht1, hend i, hend j] at h
      have := hray _ (mk_mem_prod (mem_univ _) hz) _ (mk_mem_prod (mem_univ _) hz) r hr' h
      exact h1 (add_right_cancel (congrArg Prod.fst this)).symm
  · rw [← hr', zero_smul] at h
    rcases hs.2.lt_or_eq with hs1 | hs1
    · exact h0 _ (mk_mem_prod (mem_univ _) ⟨hs.1, hs1⟩) (by rw [hP]; exact h)
    · rw [hs1, hend i] at h
      exact h0 _ (mk_mem_prod (mem_univ _) hz) h

end Ray

section RayNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points of a closed polygonal path that does not pass through the origin have a positive
distance from the origin. -/
theorem exists_pos_le_norm_lineMap (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (h0 : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, P p ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ i : Fin (n + 1), ∀ s ∈ Icc (0 : ℝ) 1,
      m ≤ ‖AffineMap.lineMap (v i) (v (i + 1)) s‖ := by
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hne : ∀ (i : Fin (n + 1)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      AffineMap.lineMap (v i) (v (i + 1)) s ≠ 0 := by
    intro i s hs
    rcases hs.2.lt_or_eq with hs1 | hs1
    · rw [← hP]
      exact h0 _ (mk_mem_prod (mem_univ _) ⟨hs.1, hs1⟩)
    · have := h0 _ (mk_mem_prod (mem_univ (i + 1)) hz)
      rw [hP, AffineMap.lineMap_apply_zero] at this
      rw [hs1, AffineMap.lineMap_apply_one]
      exact this
  have key : ∀ i : Fin (n + 1), ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      m ≤ ‖AffineMap.lineMap (v i) (v (i + 1)) s‖ := by
    intro i
    have hg : Continuous fun s : ℝ => ‖AffineMap.lineMap (v i) (v (i + 1)) s‖ := by
      simp only [AffineMap.lineMap_apply_module']
      fun_prop
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
      (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : (Icc (0 : ℝ) 1).Nonempty) hg.continuousOn
    exact ⟨_, norm_pos_iff.2 (hne i x hx), fun s hs => hmin hs⟩
  choose m hmpos hm using key
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min m
  exact ⟨m i₀, hmpos i₀, fun i s hs => (hi₀ i).trans (hm i s hs)⟩

/-- On the edges of a closed polygonal path that are neither equal nor consecutive, a point has a
positive distance from the multiples of another point by bounded nonnegative factors, provided
that no point of the path is a nonnegative multiple of another point. -/
theorem exists_pos_le_norm_lineMap_sub_smul (v : Fin (n + 1) → E) (P : Fin (n + 1) × ℝ → E)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (h0 : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, P p ≠ 0)
    (hray : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      P p = r • P q → p = q) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin (n + 1), j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) C,
        δ ≤ ‖AffineMap.lineMap (v i) (v (i + 1)) s -
          r • AffineMap.lineMap (v j) (v (j + 1)) t‖ := by
  have key : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ δ : ℝ, 0 < δ ∧
      (p.2 ≠ p.1 → p.2 ≠ p.1 + 1 → p.1 ≠ p.2 + 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ r ∈ Icc (0 : ℝ) C, δ ≤ ‖AffineMap.lineMap (v p.1) (v (p.1 + 1)) s -
          r • AffineMap.lineMap (v p.2) (v (p.2 + 1)) t‖) := by
    rintro ⟨i, j⟩
    by_cases hadj : j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1
    · have hg : Continuous fun x : ℝ × ℝ × ℝ => ‖AffineMap.lineMap (v i) (v (i + 1)) x.1 -
          x.2.2 • AffineMap.lineMap (v j) (v (j + 1)) x.2.1‖ := by
        simp only [AffineMap.lineMap_apply_module']
        fun_prop
      have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (max C 0)) :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn
        (⟨(0, 0, 0), mk_mem_prod ⟨le_rfl, zero_le_one⟩
          (mk_mem_prod ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, le_max_right _ _⟩)⟩ :
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (max C 0)).Nonempty) hg.continuousOn
      refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2
        (lineMap_ne_smul_lineMap v P hP h0 hray hadj.1 hadj.2.1 hadj.2.2 hx.1 hx.2.1 hx.2.2.1)), ?_⟩
      intro _ _ _ s hs t ht r hr
      exact hmin (mk_mem_prod hs (mk_mem_prod ht ⟨hr.1, hr.2.trans (le_max_left _ _)⟩) :
        (s, t, r) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (max C 0))
    · exact ⟨1, one_pos, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hadj⟩
  choose δ hδpos hδ using key
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min δ
  exact ⟨δ p₀, hδpos p₀, fun i j h1 h2 h3 s hs t ht r hr =>
    (hp₀ (i, j)).trans (hδ (i, j) h1 h2 h3 s hs t ht r hr)⟩

end RayNorm

/-- If the product `star V * x` of quaternions is real, then `x` is a real multiple of `V`. -/
theorem exists_eq_smul_of_im_star_mul_eq_zero {V x : ℍ} (hV : V ≠ 0)
    (h : (star V * x).im = 0) : ∃ κ : ℝ, x = κ • V := by
  have h3 : star V * x = ((star V * x).re : ℍ) := by
    conv_lhs => rw [← Quaternion.re_add_im (star V * x), h, add_zero]
  have h4 : (Quaternion.normSq V) • x = (star V * x).re • V := by
    have : V * (star V * x) = V * ((star V * x).re : ℍ) := by rw [← h3]
    rw [← mul_assoc, Quaternion.self_mul_star, Quaternion.coe_mul_eq_smul,
      Quaternion.mul_coe_eq_smul] at this
    exact this
  have hN : Quaternion.normSq V ≠ 0 := by simpa using hV
  refine ⟨(Quaternion.normSq V)⁻¹ * (star V * x).re, ?_⟩
  rw [mul_smul, ← h4, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Two consecutive arcs of a closed polygon of arcs of great circles without self-intersection
do not run in opposite directions, and none of them is reduced to a point: the imaginary parts of
the products `star (v i) * v (i + 1)` of consecutive vertices satisfy no linear relation with
nonnegative coefficients. -/
theorem eq_zero_of_smul_im_add_smul_im_eq_zero (v : Fin (n + 1) → ℍ) (P : Fin (n + 1) × ℝ → ℍ)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (h0 : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, P p ≠ 0)
    (hray : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      P p = r • P q → p = q) (i : Fin (n + 1)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a • (star (v i) * v (i + 1)).im + b • (star (v (i + 1)) * v (i + 1 + 1)).im = 0) :
    a = 0 ∧ b = 0 := by
  by_contra hne
  have hmem : ∀ (k : Fin (n + 1)) {s : ℝ}, 0 ≤ s → s < 1 → (k, s) ∈ univ ×ˢ Ico (0 : ℝ) 1 :=
    fun k s h1 h2 => mk_mem_prod (mem_univ _) ⟨h1, h2⟩
  have hi : i + 1 ≠ i := by
    intro hi
    have h1 : P (i, 0) = (1 : ℝ) • P (i, 1 / 2) := by
      rw [hP, hP, hi, one_smul]
      simp
    have h2 := hray _ (hmem i le_rfl one_pos) _ (hmem i (by norm_num) (by norm_num)) 1 one_pos h1
    have h3 : (0 : ℝ) = 1 / 2 := congrArg Prod.snd h2
    norm_num at h3
  have hV0 : v (i + 1) ≠ 0 := by
    have := h0 _ (hmem (i + 1) le_rfl one_pos)
    rwa [hP, AffineMap.lineMap_apply_zero] at this
  -- the key relation
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, b • v (i + 1 + 1) - a • v i = κ • v (i + 1) := by
    apply exists_eq_smul_of_im_star_mul_eq_zero hV0
    have h2 : (star (v (i + 1)) * v i).im = -(star (v i) * v (i + 1)).im := by
      apply Quaternion.ext <;> simp <;> ring
    rw [mul_sub, mul_smul_comm, mul_smul_comm, Quaternion.im_sub, Quaternion.im_smul,
      Quaternion.im_smul, h2, smul_neg, sub_neg_eq_add, add_comm]
    exact h
  rcases hb.lt_or_eq with hb' | hb'
  · obtain ⟨α, β, hα, hα0, hv''⟩ : ∃ α β : ℝ, 0 ≤ α ∧ (a = 0 → α = 0) ∧
        v (i + 1 + 1) = α • v i + β • v (i + 1) := by
      refine ⟨a / b, κ / b, div_nonneg ha hb, fun h' => by rw [h', zero_div], ?_⟩
      have h1 := congrArg (fun x : ℍ => b⁻¹ • x) hκ
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ hb'.ne', one_smul] at h1
      rw [div_eq_inv_mul, div_eq_inv_mul]
      linear_combination (norm := module) h1
    rcases hα.lt_or_eq with hα' | hα'
    · -- a point of the next arc near the vertex is a multiple of a point of the arc
      have hβ : 0 < 1 + |β| := by positivity
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (2 * (1 + |β|)) := ⟨_, rfl⟩
      have ht0 : 0 < t := by rw [ht]; positivity
      have ht1 : t * (1 + |β|) = 1 / 2 := by
        rw [ht]; field_simp
      have ht2 : t ≤ 1 / 2 := by nlinarith [abs_nonneg β]
      obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 1 - t + t * β := ⟨_, rfl⟩
      obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = t * α := ⟨_, rfl⟩
      have hA : 0 < A := by
        rw [hAdef]
        nlinarith [neg_abs_le β]
      have hC : 0 < C := by
        rw [hCdef]
        exact mul_pos ht0 hα'
      have hAC : A + C ≠ 0 := by positivity
      have key : P (i + 1, t) = (A + C) • P (i, A / (A + C)) := by
        have e1 : (A + C) * (1 - A / (A + C)) = C := by
          field_simp
          ring
        have e2 : (A + C) * (A / (A + C)) = A := by
          field_simp
        have e3 : (A + C) • ((1 - A / (A + C)) • v i + (A / (A + C)) • v (i + 1)) =
            C • v i + A • v (i + 1) := by
          rw [smul_add, smul_smul, smul_smul, e1, e2]
        rw [hP, hP, hv'', AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, e3,
          hAdef, hCdef]
        module
      have h2 := hray _ (hmem (i + 1) ht0.le (by linarith)) _
        (hmem i (div_nonneg hA.le (by positivity)) (by rw [div_lt_one (by positivity)]; linarith))
        _ (by positivity) key
      exact hi (congrArg Prod.fst h2)
    · -- the next arc runs along the ray of the vertex
      rw [← hα', zero_smul, zero_add] at hv''
      by_cases hβ : 0 < 1 + β
      · have key : P (i + 1, 1 / 2) = ((1 + β) / 2) • P (i + 1, 0) := by
          rw [hP, hP, hv'', AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_zero]
          module
        have h2 := hray _ (hmem (i + 1) (by norm_num) (by norm_num)) _
          (hmem (i + 1) le_rfl one_pos) _ (by positivity) key
        have h3 : (1 / 2 : ℝ) = 0 := congrArg Prod.snd h2
        norm_num at h3
      · have hβ' : β ≤ -1 := by linarith [not_lt.1 hβ]
        have hpos : 0 < 1 - β := by linarith
        have key : P (i + 1, 1 / (1 - β)) = 0 := by
          have e1 : (1 - 1 / (1 - β)) + (1 / (1 - β)) * β = 0 := by
            field_simp
            ring
          rw [hP, hv'', AffineMap.lineMap_apply_module, smul_smul, ← add_smul, e1, zero_smul]
        exact h0 _ (hmem (i + 1) (by positivity) (by rw [div_lt_one hpos]; linarith)) key
  · -- the arc runs along the ray of its end point
    have ha' : 0 < a := by
      rcases ha.lt_or_eq with h' | h'
      · exact h'
      · exact absurd ⟨h'.symm, hb'.symm⟩ hne
    rw [← hb', zero_smul, zero_sub] at hκ
    obtain ⟨μ, hvi⟩ : ∃ μ : ℝ, v i = μ • v (i + 1) := by
      refine ⟨a⁻¹ * -κ, ?_⟩
      have h1 : a • v i = (-κ) • v (i + 1) := by rw [neg_smul, ← hκ, neg_neg]
      rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]
    by_cases hμ : 0 < μ
    · have key : P (i, 0) = μ • P (i + 1, 0) := by
        rw [hP, hP, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_zero]
        exact hvi
      have h2 := hray _ (hmem i le_rfl one_pos) _ (hmem (i + 1) le_rfl one_pos) _ hμ key
      exact hi (congrArg Prod.fst h2).symm
    · have hμ' : μ ≤ 0 := not_lt.1 hμ
      have hneg : μ - 1 < 0 := by linarith
      have key : P (i, μ / (μ - 1)) = 0 := by
        have e1 : (1 - μ / (μ - 1)) * μ + μ / (μ - 1) = 0 := by
          have := hneg.ne
          field_simp
          ring
        rw [hP, AffineMap.lineMap_apply_module]
        nth_rewrite 1 [hvi]
        rw [smul_smul, ← add_smul, e1, zero_smul]
      exact h0 _ (hmem i (div_nonneg_of_nonpos hμ' hneg.le)
        (by rw [div_lt_one_of_neg hneg]; linarith)) key

/-- Some imaginary quaternion with nonzero last coordinate lies in none of the planes spanned by
finitely many given pairs of quaternions. -/
theorem exists_re_eq_zero_and_notMem_span {ι : Type*} [Finite ι] (a b : ι → ℍ) :
    ∃ e : ℍ, e.re = 0 ∧ e.imK ≠ 0 ∧ ∀ i, e ∉ Submodule.span ℝ {a i, b i} := by
  let T : ℍ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun q => !₂[q.imI, q.imJ, q.imK]
      map_add' := fun p q => by
        ext k
        fin_cases k <;> simp
      map_smul' := fun r q => by
        ext k
        fin_cases k <;> simp }
  obtain ⟨e', he2, he'⟩ :=
    exists_apply_two_ne_zero_and_notMem_span (fun i => T (a i)) fun i => T (b i)
  have hT : T ⟨0, e' 0, e' 1, e' 2⟩ = e' := by
    ext k
    fin_cases k <;> simp [T]
  refine ⟨⟨0, e' 0, e' 1, e' 2⟩, rfl, he2, fun i hi => he' i ?_⟩
  have h1 := Submodule.mem_map_of_mem (f := T) hi
  rwa [Submodule.map_span, Set.image_pair, hT] at h1

/-- The inclusion of the plane into the quaternions as the plane spanned by the first two
imaginary units. -/
noncomputable def planeQuaternion : ℂ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ⟨0, w.re, w.im, 0⟩
      map_add' := fun w w' => by
        apply Quaternion.ext
        · exact (add_zero (0 : ℝ)).symm
        · exact Complex.add_re w w'
        · exact Complex.add_im w w'
        · exact (add_zero (0 : ℝ)).symm
      map_smul' := fun r w => by
        apply Quaternion.ext
        · exact (mul_zero r).symm
        · exact Complex.real_smul ▸ Complex.re_ofReal_mul r w
        · exact Complex.real_smul ▸ Complex.im_ofReal_mul r w
        · exact (mul_zero r).symm }

theorem planeQuaternion_apply (w : ℂ) : planeQuaternion w = ⟨0, w.re, w.im, 0⟩ := rfl

theorem re_planeQuaternion (w : ℂ) : (planeQuaternion w).re = 0 := rfl

/-- An imaginary quaternion with nonzero last coordinate is outside the plane of the first two
imaginary units. -/
theorem eq_zero_of_planeQuaternion_eq_smul {e : ℍ} (he : e.imK ≠ 0) (w : ℂ) (r : ℝ)
    (h : planeQuaternion w = r • e) : w = 0 := by
  rw [planeQuaternion_apply] at h
  have h2 := congrArg (fun x : ℍ => x.imK) h
  simp only [Quaternion.imK_smul, smul_eq_mul] at h2
  have hr : r = 0 := by
    rcases mul_eq_zero.1 h2.symm with h' | h'
    · exact h'
    · exact absurd h' he
  rw [hr, zero_smul] at h
  apply Complex.ext
  · simpa using congrArg (fun x : ℍ => x.imI) h
  · simpa using congrArg (fun x : ℍ => x.imJ) h

end PolygonTube

open PolygonTube in
/-- **A simple closed polygon of arcs of great circles is the core of a solid torus of rays.**
Let `P (i, s) = (1 - s) • v i + s • v (i + 1)` be a closed polygonal path through quaternions
`v 0, …, v n` that does not pass through the origin and no point of which is a positive multiple
of another point.  Then there is a continuous map `X` of the solid torus `S¹ × D²` into the
nonzero quaternions, no value of which is a positive multiple of another value, that maps the
core circle `S¹ × {0}` onto the set of the points of the path. -/
theorem exists_rayTube_of_closedPolygon {n : ℕ} (v : Fin (n + 1) → ℍ) (P : Fin (n + 1) × ℝ → ℍ)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (h0 : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, P p ≠ 0)
    (hray : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      P p = r • P q → p = q) :
    ∃ X : Circle × closedBall (0 : ℂ) 1 → ℍ, Continuous X ∧ (∀ p, X p ≠ 0) ∧
      (∀ p q, ∀ r : ℝ, 0 < r → X p = r • X q → p = q) ∧
        X '' {p | (p.2 : ℂ) = 0} = P '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  classical
  have hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1) := fun p hp q hq h =>
    hray p hp q hq 1 one_pos (by rw [one_smul]; exact h)
  -- an imaginary quaternion in general position
  obtain ⟨e, hre, he2, hespan⟩ := exists_re_eq_zero_and_notMem_span
    (fun i => (star (v i) * v (i + 1)).im) fun i => (star (v (i + 1)) * v (i + 1 + 1)).im
  -- a functional at each vertex, positive on the two arcs at the vertex and on `e`
  have hex : ∀ i : Fin (n + 1), ∃ f : ℍ →L[ℝ] ℝ, 0 < f (star (v i) * v (i + 1)).im ∧
      0 < f (star (v (i + 1)) * v (i + 1 + 1)).im ∧ 0 < f e := fun i =>
    exists_functional_pos (fun a b ha hb h =>
      eq_zero_of_smul_im_add_smul_im_eq_zero v P hP h0 hray i ha hb h) (hespan i)
  choose F hF1 hF2 hF3 using hex
  set ℓ : Fin (n + 1) → ℍ →L[ℝ] ℝ := fun k => (F (k - 1)).comp imCLM with hℓ
  have hℓim : ∀ (k : Fin (n + 1)) (q : ℍ), ℓ k q.im = F (k - 1) q.im := fun k q => by
    rw [hℓ]
    simp only [ContinuousLinearMap.comp_apply]
    rw [imCLM_of_re_eq_zero (Quaternion.re_im q)]
  have hℓsucc : ∀ (i : Fin (n + 1)) (q : ℍ), ℓ (i + 1) q.im = F i q.im := fun i q => by
    rw [hℓim, add_sub_cancel_right]
  have hℓ0 : ∀ i, 0 < ℓ i (star (v i) * v (i + 1)).im := fun i => by
    have := hF2 (i - 1)
    rw [sub_add_cancel] at this
    rw [hℓim]
    exact this
  have hℓ1 : ∀ i, 0 < ℓ (i + 1) (star (v i) * v (i + 1)).im := fun i => by
    rw [hℓsucc]
    exact hF1 i
  have hℓe : ∀ i, 0 < ℓ i e := fun i => by
    rw [hℓ]
    simp only [ContinuousLinearMap.comp_apply]
    rw [imCLM_of_re_eq_zero hre]
    exact hF3 (i - 1)
  have hℓcoe : ∀ (i : Fin (n + 1)) (r : ℝ), ℓ i (r : ℍ) = 0 := fun i r => by
    rw [hℓ]
    simp only [ContinuousLinearMap.comp_apply]
    rw [imCLM_coe, map_zero]
  -- the constants
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i : Fin (n + 1) =>
    min (ℓ i (star (v i) * v (i + 1)).im) (ℓ (i + 1) (star (v i) * v (i + 1)).im)
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i : Fin (n + 1) => ‖ℓ (i + 1) - ℓ i‖
  obtain ⟨i₂, hi₂⟩ := Finite.exists_max fun i : Fin (n + 1) => ‖ℓ i‖
  obtain ⟨i₃, hi₃⟩ := Finite.exists_max fun i : Fin (n + 1) => ‖v i‖
  obtain ⟨m₀, hm₀, hm⟩ := exists_pos_le_norm_lineMap v P hP h0
  set c : ℝ := min (ℓ i₀ (star (v i₀) * v (i₀ + 1)).im)
    (ℓ (i₀ + 1) (star (v i₀) * v (i₀ + 1)).im) with hc
  set Λ : ℝ := ‖ℓ (i₁ + 1) - ℓ i₁‖ with hΛ
  set L : ℝ := ‖ℓ i₂‖ with hL
  set M : ℝ := ‖v i₃‖ with hM
  set B : ℝ := 2 * ‖ℓ i₂‖ * ‖e‖ * ‖planeQuaternion‖ with hB
  set C : ℝ := 2 * M / m₀ with hC
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_le_norm_lineMap_sub_smul v P hP h0 hray C
  have hc0 : 0 < c := lt_min (hℓ0 i₀) (hℓ1 i₀)
  have hΛ0 : 0 ≤ Λ := norm_nonneg (ℓ (i₁ + 1) - ℓ i₁)
  have hL0 : 0 ≤ L := norm_nonneg (ℓ i₂)
  have hM0 : 0 ≤ M := norm_nonneg (v i₃)
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  set ε : ℝ := min (c / (2 * (M ^ 2 * B * (Λ + L) + 1)))
    (min (δ / (2 * (M * B * (1 + C) + 1))) (1 / (B + 1))) with hε
  have hX : 0 < 2 * (M ^ 2 * B * (Λ + L) + 1) := by positivity
  have hY : 0 < 2 * (M * B * (1 + C) + 1) := by positivity
  have hZ : 0 < B + 1 := by positivity
  have hε0 : 0 < ε := lt_min (div_pos hc0 hX) (lt_min (div_pos hδ0 hY) (div_pos one_pos hZ))
  have hεc : ε * (M ^ 2 * B * (Λ + L)) < c := by
    have h1 : ε * (2 * (M ^ 2 * B * (Λ + L) + 1)) ≤ c := (le_div_iff₀ hX).1 (min_le_left _ _)
    have h2 : 0 ≤ M ^ 2 * B * (Λ + L) := by positivity
    nlinarith
  have hεδ : ε * (M * B * (1 + C)) < δ := by
    have h1 : ε * (2 * (M * B * (1 + C) + 1)) ≤ δ :=
      (le_div_iff₀ hY).1 ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 0 ≤ M * B * (1 + C) := by positivity
    nlinarith
  have hεB : ε * B ≤ 1 := by
    have h1 : ε * (B + 1) ≤ 1 := (le_div_iff₀ hZ).1 ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have hCm : M * (1 + ε * B) ≤ C * m₀ := by
    rw [hC, div_mul_cancel₀ _ hm₀.ne']
    nlinarith
  have hdata : RayData v ℓ (fun i s w => slant planeQuaternion e (edgeFunctional ℓ i s) w)
      c Λ L B M :=
    { le_apply := fun i => (hi₀ i).trans (min_le_left _ _)
      le_apply_succ := fun i => (hi₀ i).trans (min_le_right _ _)
      norm_succ_sub_le := hi₁
      norm_functional_le := hi₂
      apply_coe := hℓcoe
      norm_vertex_le := hi₃
      re_eq_zero := fun i s w => by
        simp [slant, re_planeQuaternion, hre]
      apply_eq_zero := fun i s w => apply_slant _ _ _ _
      norm_le := fun i s hs w hw => by
        have h1 := norm_slant_le planeQuaternion e (edgeFunctional ℓ i s) w
        have h2 := norm_edgeFunctional_le ℓ hi₂ i hs
        calc ‖slant planeQuaternion e (edgeFunctional ℓ i s) w‖
            ≤ 2 * ‖edgeFunctional ℓ i s‖ * ‖e‖ * ‖planeQuaternion‖ * ‖w‖ := h1
          _ ≤ 2 * ‖ℓ i₂‖ * ‖e‖ * ‖planeQuaternion‖ * 1 := by gcongr
          _ = B := by rw [hB]; ring }
  have hslinj : ∀ (i : Fin (n + 1)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      Function.Injective (slant planeQuaternion e (edgeFunctional ℓ i s)) := fun i s hs =>
    slant_injective (eq_zero_of_planeQuaternion_eq_smul he2) (by
      have h1 : 0 ≤ 1 - s := by linarith [hs.2]
      have : 0 < edgeFunctional ℓ i s e := by
        simp only [edgeFunctional, add_apply, smul_apply, smul_eq_mul]
        rcases hs.1.lt_or_eq with h | h
        · nlinarith [hℓe i, hℓe (i + 1)]
        · rw [← h]; simpa using hℓe i
      exact this.ne')
  -- the chain of arcs in the space of maps of the disc
  let Pc : Fin (n + 1) × ℝ → C(closedBall (0 : ℂ) 1, ℍ) := fun p =>
    ⟨fun w => AffineMap.lineMap (v p.1) (v (p.1 + 1)) p.2 *
      (1 + ε • slant planeQuaternion e (edgeFunctional ℓ p.1 p.2) (w : ℂ)), by
      simp only [slant]
      fun_prop⟩
  have hPc : ∀ i s (w : closedBall (0 : ℂ) 1), Pc (i, s) w =
      AffineMap.lineMap (v i) (v (i + 1)) s *
        (1 + ε • slant planeQuaternion e (edgeFunctional ℓ i s) (w : ℂ)) :=
    fun i s w => rfl
  have hcont : ∀ i, ContinuousOn (fun s => Pc (i, s)) (Icc 0 1) := by
    intro i
    refine Continuous.continuousOn (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    have : (Function.uncurry fun (s : ℝ) (w : closedBall (0 : ℂ) 1) => Pc (i, s) w) =
        fun x : ℝ × closedBall (0 : ℂ) 1 => AffineMap.lineMap (v i) (v (i + 1)) x.1 *
          (1 + ε • slant planeQuaternion e (edgeFunctional ℓ i x.1) (x.2 : ℂ)) := rfl
    rw [this]
    simp only [slant_edgeFunctional, AffineMap.lineMap_apply_module']
    fun_prop
  have hglue : ∀ i, Pc (i, 1) = Pc (i + 1, 0) := by
    intro i
    ext1 w
    rw [hPc, hPc]
    simp [edgeFunctional]
  have hinjc : InjOn Pc (univ ×ˢ Ico (0 : ℝ) 1) := by
    rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, t⟩ ⟨-, ht⟩ h
    have h0' := DFunLike.congr_fun h ⟨0, by simp⟩
    rw [hPc, hPc] at h0'
    simp only [slant_zero, smul_zero, add_zero, mul_one] at h0'
    exact hinj (mk_mem_prod (mem_univ _) hs) (mk_mem_prod (mem_univ _) ht)
      (by rw [hP, hP]; exact h0')
  obtain ⟨γ, hγ, hγr⟩ := exists_circle_embedding_of_chain Pc hcont hglue hinjc
  have hγP : ∀ z, ∃ i s, s ∈ Ico (0 : ℝ) 1 ∧ γ z = Pc (i, s) := by
    intro z
    have : γ z ∈ Pc '' (univ ×ˢ Ico (0 : ℝ) 1) := by rw [← hγr]; exact mem_range_self z
    obtain ⟨⟨i, s⟩, ⟨-, hs⟩, h⟩ := this
    exact ⟨i, s, hs, h.symm⟩
  refine ⟨fun p => γ p.1 p.2, (hγ.continuous.comp continuous_fst).eval continuous_snd, ?_, ?_, ?_⟩
  · rintro ⟨z, w⟩
    obtain ⟨i, s, hs, hz⟩ := hγP z
    show γ z w ≠ 0
    rw [hz, hPc]
    refine mul_ne_zero ?_ ?_
    · intro h
      have := hm i s ⟨hs.1, hs.2.le⟩
      rw [h, norm_zero] at this
      linarith
    · intro h
      have := congrArg (fun x : ℍ => x.re) h
      simp [hdata.re_eq_zero] at this
  · rintro ⟨z, w⟩ ⟨z', w'⟩ r hr h
    obtain ⟨i, s, hs, hz⟩ := hγP z
    obtain ⟨j, t, ht, hz'⟩ := hγP z'
    have h' : Pc (i, s) w = r • Pc (j, t) w' := by rw [← hz, ← hz']; exact h
    rw [hPc, hPc] at h'
    obtain ⟨rfl, rfl, hQ⟩ := hdata.eq_and_eq hε0 hεc hm₀ hm hCm hδ hεδ hs ht
      (mem_closedBall_zero_iff.1 w.2) (mem_closedBall_zero_iff.1 w'.2) hr h'
    have hw : (w : ℂ) = w' := hslinj i s ⟨hs.1, hs.2.le⟩ hQ
    have hzz : z = z' := hγ.injective (hz.trans hz'.symm)
    exact Prod.ext hzz (Subtype.ext hw)
  · ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      have hw' : (w : ℂ) = 0 := hw
      obtain ⟨i, s, hs, hz⟩ := hγP z
      refine ⟨(i, s), mk_mem_prod (mem_univ _) hs, ?_⟩
      show P (i, s) = γ z w
      rw [hz, hPc, hw', slant_zero, smul_zero, add_zero, mul_one, hP]
    · rintro ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
      have : Pc (i, s) ∈ range γ := by
        rw [hγr]
        exact ⟨(i, s), mk_mem_prod (mem_univ _) hs, rfl⟩
      obtain ⟨z, hz⟩ := this
      refine ⟨(z, ⟨0, by simp⟩), rfl, ?_⟩
      show γ z ⟨0, _⟩ = P (i, s)
      rw [hz, hPc, slant_zero, smul_zero, add_zero, mul_one, hP]

/-- **A simple closed polygon on the boundary of the cube is the core circle of an embedded solid
torus in the round 3-sphere.**  Let `P (i, s) = (1 - s) • v i + s • v (i + 1)` be a closed
polygonal path in `ℝ⁴` that passes through no point twice and whose points have maximum norm `1`.
Then there is a continuous injective map of the solid torus `S¹ × D²` into the unit sphere of
Euclidean `4`-space that maps the core circle `S¹ × {0}` onto the radial projection of the path
to the sphere. -/
theorem exists_solidTorus_of_closedPolygon_sphere {n : ℕ} (v : Fin (n + 1) → Fin 4 → ℝ)
    (P : Fin (n + 1) × ℝ → Fin 4 → ℝ)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1))
    (hnorm : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ‖P p‖ = 1) :
    ∃ ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous ν ∧ Function.Injective ν ∧
        ν '' {p | (p.2 : ℂ) = 0} = roundNormalize '' (P '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  -- the quaternions as `ℝ⁴`
  let Φ : ℍ ≃L[ℝ] (Fin 4 → ℝ) :=
    Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin 4) ℝ)
  have hP' : ∀ i s, (Φ.symm ∘ P) (i, s) =
      AffineMap.lineMap (Φ.symm (v i)) (Φ.symm (v (i + 1))) s := by
    intro i s
    simp only [Function.comp_apply, hP, AffineMap.lineMap_apply_module, map_add, map_smul]
  have h0 : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, (Φ.symm ∘ P) p ≠ 0 := by
    intro p hp h
    have h1 : P p = 0 := by simpa using h
    have h2 := hnorm p hp
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  have hray : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      (Φ.symm ∘ P) p = r • (Φ.symm ∘ P) q → p = q := by
    intro p hp q hq r hr h
    have h1 : P p = r • P q := by
      have := congrArg Φ h
      simpa using this
    have h2 : r = 1 := by
      have := congrArg norm h1
      rw [norm_smul, hnorm p hp, hnorm q hq, Real.norm_of_nonneg hr.le, mul_one] at this
      exact this.symm
    rw [h2, one_smul] at h1
    exact hinj hp hq h1
  obtain ⟨X, hX, hX0, hXray, hXcore⟩ :=
    exists_rayTube_of_closedPolygon (fun i => Φ.symm (v i)) (Φ.symm ∘ P) hP' h0 hray
  have hΦ0 : ∀ p, Φ (X p) ≠ 0 := fun p h => hX0 p (by simpa using h)
  refine ⟨fun p => roundNormalize (Φ (X p)), ?_, ?_, ?_⟩
  · exact continuousOn_roundNormalize.comp_continuous (Φ.continuous.comp hX) hΦ0
  · intro p q h
    have h1 : cubeNormalize (Φ (X p)) = cubeNormalize (Φ (X q)) := by
      rw [← cubeNormalize_roundNormalize (hΦ0 p), ← cubeNormalize_roundNormalize (hΦ0 q)]
      exact congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        cubeNormalize (x : EuclideanSpace ℝ (Fin 4)).ofLp) h
    rw [cubeNormalize_eq, cubeNormalize_eq] at h1
    have hp0 : 0 < ‖Φ (X p)‖ := norm_pos_iff.2 (hΦ0 p)
    have hq0 : 0 < ‖Φ (X q)‖ := norm_pos_iff.2 (hΦ0 q)
    have h2 : Φ (X p) = (‖Φ (X p)‖ * ‖Φ (X q)‖⁻¹) • Φ (X q) := by
      rw [mul_smul, ← h1, smul_smul, mul_inv_cancel₀ hp0.ne', one_smul]
    have h3 : X p = (‖Φ (X p)‖ * ‖Φ (X q)‖⁻¹) • X q := by
      apply Φ.injective
      rw [map_smul]
      exact h2
    exact hXray p q _ (mul_pos hp0 (inv_pos.2 hq0)) h3
  · have h1 : (fun p => roundNormalize (Φ (X p))) '' {p | (p.2 : ℂ) = 0} =
        (fun y => roundNormalize (Φ y)) '' (X '' {p | (p.2 : ℂ) = 0}) := by
      rw [image_image]
    rw [h1, hXcore, image_image, image_image]
    refine image_congr fun p _ => ?_
    simp

end Knot
