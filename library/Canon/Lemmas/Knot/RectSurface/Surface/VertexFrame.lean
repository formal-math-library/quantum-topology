/-
The lines through the vertices of rectilinear spine data.
-/
import Canon.Lemmas.Knot.RectSurface.Rail
import Canon.Lemmas.Knot.RectSurface.VertexMoves
import Canon.Lemmas.Knot.RectSurface.Surface.Coord
import Canon.Lemmas.Knot.RectSurface.Surface.Marks

/-!
# The vertices of rectilinear spine data

The circle `k` passes the vertex between `k` and `k + 1` on a horizontal interval and the circle
`k + 1` on a vertical one.  There the velocities and the normal fields are multiples of the two
directions of the vertex, so the orientation of the surface read along either line is that of the
vertex.

* `Knot.SpineModel.IsRectilinear.exists_fst_frame`,
  `Knot.SpineModel.IsRectilinear.exists_snd_frame`: the data of the two circles at a vertex.
* `Knot.SpineModel.IsRectilinear.existsUnique_hasVertexV`,
  `Knot.SpineModel.IsRectilinear.existsUnique_hasVertexH`: the two intervals.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ}

theorem sqrtC_ofReal {x : ℝ} (hx : 0 < x) : sqrtC (x : ℂ) = (Real.sqrt x : ℝ) :=
  sqrtC_eq_of_mul_self (by simpa using Real.sqrt_pos.2 hx)
    (by rw [← ofReal_mul, Real.mul_self_sqrt hx.le])

/-- Over its segment the sheet is a power of `i` times a positive number. -/
theorem exists_sheet_ofReal (hr : IsRoots g a) (hk : k < 2 * g) {x : ℝ}
    (hx : x ∈ Icc (a k) (a (k + 1))) : ∃ s : ℝ, 0 < s ∧ sheet g a k x = I ^ k * s := by
  have hpos : ∀ j ∈ others g k, 0 < if j < k then x - a j else a j - x := by
    intro j hj
    have h := re_pos_of_mem_domain (mem_domain_of_re hr hk (x := (x : ℂ)) (by simpa using hx)) hj
    split_ifs at h ⊢ <;> simpa using h
  refine ⟨∏ j ∈ others g k, Real.sqrt (if j < k then x - a j else a j - x),
    Finset.prod_pos fun j hj => Real.sqrt_pos.2 (hpos j hj), ?_⟩
  rw [sheet, ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [← sqrtC_ofReal (hpos j hj)]
  split_ifs <;> push_cast <;> rfl

/-- The first derivative of the vertex coordinate along a circle through the vertex. -/
theorem hasDerivAt_vertexCoord_loop (hr : IsRoots g a) {j : ℕ} (hj : j < 2 * g) {θ : ℝ}
    (h0 : Real.sin θ = 0) : ∃ s : ℝ, 0 < s ∧
      HasDerivAt (fun ζ => vertexCoord k (loop g a j ζ))
        ((rad a j * Real.cos θ * s : ℝ) * (I ^ j * (-I) ^ k)) (θ : ℂ) := by
  have hmem := re_loopX_mem hr hj θ
  rw [loopX_ofReal, ofReal_re] at hmem
  obtain ⟨s, hs, he⟩ := exists_sheet_ofReal hr hj hmem
  refine ⟨s, hs, ?_⟩
  have hζ := ofReal_mem_loopDomain hr hj θ
  have h1 : HasDerivAt (fun ζ => (loop g a j ζ).2) (deriv (loop g a j) (θ : ℂ)).2 (θ : ℂ) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (θ : ℂ)
      ((contDiffAt_loop hζ).differentiableAt (by simp)).hasDerivAt
  have h2 := h1.mul_const ((-I) ^ k)
  rw [deriv_snd_loop_of_sin_eq_zero hζ (by rw [← ofReal_sin, h0, ofReal_zero]), loopX_ofReal,
    he, ← ofReal_cos] at h2
  refine h2.congr_deriv ?_
  push_cast
  ring

/-- The vertex map along a curve through the vertex in the vertex coordinate. -/
theorem fderiv_vertexMap_comp (p A B D : EuclideanSpace ℝ (Fin 3)) (k : ℕ) {f : ℂ → ℂ × ℂ}
    {v ζ : ℂ} (hv : HasDerivAt (fun z => vertexCoord k (f z)) v ζ)
    (h0 : vertexCoord k (f ζ) = 0) (z : ℂ) :
    fderiv ℝ (vertexMap p A B D k ∘ f) ζ z = (z * v).re • A + (z * v).im • B := by
  have hq : ∀ w : ℂ, w = 0 → HasFDerivAt
      (fun w : ℂ => p + w.re • A + w.im • B + (w.re ^ 2 - w.im ^ 2) • D) (tangentMap A B) w := by
    intro w hw
    subst hw
    have hre : HasFDerivAt (fun w : ℂ => w.re) reCLM (0 : ℂ) := reCLM.hasFDerivAt
    have him : HasFDerivAt (fun w : ℂ => w.im) imCLM (0 : ℂ) := imCLM.hasFDerivAt
    refine ((((hasFDerivAt_const p (0 : ℂ)).add (hre.smul_const A)).add (him.smul_const B)).add
      (((hre.pow 2).sub (him.pow 2)).smul_const D)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y => ?_
    simp [tangentMap]
  have hf := ((hasDerivAt_iff_hasFDerivAt.1 hv).restrictScalars ℝ)
  have hcomp := HasFDerivAt.comp (g := fun w : ℂ => p + w.re • A + w.im • B +
    (w.re ^ 2 - w.im ^ 2) • D) ζ (hq _ h0) hf
  rw [show vertexMap p A B D k ∘ f = (fun w : ℂ => p + w.re • A + w.im • B +
    (w.re ^ 2 - w.im ^ 2) • D) ∘ fun z => vertexCoord k (f z) from rfl, hcomp.fderiv]
  simp [tangentMap]

theorem loop_zero (g : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    loop g a (k + 1) ((0 : ℝ) : ℂ) = vertex a k := by
  have h : loopX a (k + 1) ((0 : ℝ) : ℂ) = ((a (k + 1) : ℝ) : ℂ) := by
    rw [loopX_ofReal, Real.cos_zero]
    congr 1
    simp only [mid, rad]
    ring
  refine Prod.ext h ?_
  simp [loop, vertex]

theorem vertexCoord_vertex (a : ℕ → ℝ) (k : ℕ) : vertexCoord k (vertex a k) = 0 := by
  simp [vertexCoord, vertex]

theorem vertexMap_vertex (p A B D : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    vertexMap p A B D k (vertex a k) = p := by
  simp [vertexMap, vertexCoord_vertex]

namespace IsRectilinear

theorem near_pi (hδ : 0 ≤ δ) (k : ℕ) : |(loopX a k (π : ℝ)).re - a (k + 1)| ≤ δ := by
  rw [loopX_ofReal, ofReal_re, Real.cos_pi]
  simp only [mid, rad]
  ring_nf
  simpa using hδ

theorem near_zero (hδ : 0 ≤ δ) (k : ℕ) :
    |(loopX a (k + 1) ((0 : ℝ) : ℂ)).re - a (k + 1)| ≤ δ := by
  rw [loopX_ofReal, ofReal_re, Real.cos_zero]
  simp only [mid, rad]
  ring_nf
  simpa using hδ

/-- At its vertex the circle `k` runs in the first direction and its normal in the second. -/
theorem exists_fst_frame (h : IsRectilinear g a δ d r) (hr : IsRoots g a) (hδ : 0 ≤ δ)
    (hk : k + 1 < 2 * g) :
    d.c k π = d.p k ∧ ∃ t : ℝ, t ≠ 0 ∧ deriv (d.c k) π = t • d.A k ∧ d.ν k π = t • d.B k := by
  have hk' : k < 2 * g := by omega
  obtain ⟨e, f⟩ := h.data.compat_fst k hk π (near_pi hδ k)
  refine ⟨by rw [← e, loop_pi, vertexMap_vertex], ?_⟩
  obtain ⟨s, hs, hv⟩ := hasDerivAt_vertexCoord_loop (k := k) hr hk' Real.sin_pi
  have hI : I ^ k * (-I) ^ k = 1 := by simp [← mul_pow]
  rw [hI, mul_one] at hv
  refine ⟨rad a k * Real.cos π * s, by
    rw [Real.cos_pi]; simp [(rad_pos hr hk').ne', hs.ne'], ?_, ?_⟩
  all_goals
    have hz := fderiv_vertexMap_comp (d.p k) (d.A k) (d.B k) (d.D k) k hv
      (by rw [loop_pi, vertexCoord_vertex])
  · have h1 := hz 1
    rw [f, tangentMap_apply] at h1
    simpa using h1
  · have h1 := hz I
    rw [f, tangentMap_apply] at h1
    simpa using h1

/-- At the vertex before it the circle `k + 1` runs in the second direction and its normal
against the first. -/
theorem exists_snd_frame (h : IsRectilinear g a δ d r) (hr : IsRoots g a) (hδ : 0 ≤ δ)
    (hk : k + 1 < 2 * g) :
    d.c (k + 1) 0 = d.p k ∧ ∃ t : ℝ, t ≠ 0 ∧ deriv (d.c (k + 1)) 0 = t • d.B k ∧
      d.ν (k + 1) 0 = -(t • d.A k) := by
  obtain ⟨e, f⟩ := h.data.compat_snd k hk 0 (near_zero hδ k)
  refine ⟨by rw [← e, loop_zero, vertexMap_vertex], ?_⟩
  obtain ⟨s, hs, hv⟩ := hasDerivAt_vertexCoord_loop (k := k) hr hk Real.sin_zero
  have hI : I ^ (k + 1) * (-I) ^ k = I := by
    rw [pow_succ', mul_assoc, ← mul_pow]
    simp
  rw [hI] at hv
  refine ⟨rad a (k + 1) * Real.cos 0 * s, by
    rw [Real.cos_zero]; simp [(rad_pos hr hk).ne', hs.ne'], ?_, ?_⟩
  all_goals
    have hz := fderiv_vertexMap_comp (d.p k) (d.A k) (d.B k) (d.D k) k hv
      (by rw [loop_zero, vertexCoord_vertex])
  · have h1 := hz 1
    rw [f, tangentMap_apply] at h1
    simpa using h1
  · have h1 := hz I
    rw [f, tangentMap_apply] at h1
    simpa using h1

end IsRectilinear

namespace Rail

variable {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

theorem IsRailOf.shift (h : r.IsRailOf c) (i n : ℤ) (q : ℤ) :
    r.τ (2 * (q + n * r.m) + i) = r.τ (2 * q + i) + n * (2 * π) := by
  rw [← h.period_int (2 * q + i) n]
  ring_nf

/-- A time inside an interval lies in one interval of a given kind modulo the period. -/
theorem IsRailOf.existsUnique_time (h : r.IsRailOf c) (i : ℤ) {t : ℝ} {q₀ : ℤ}
    (ht : t ∈ Ioo (r.τ (2 * q₀ + i)) (r.τ (2 * q₀ + (i + 1)))) :
    ∃! q : Fin r.m, ∃ n : ℤ, t + n * (2 * π) ∈
      Ioo (r.τ (2 * (q : ℤ) + i)) (r.τ (2 * (q : ℤ) + (i + 1))) := by
  have hm : (0 : ℤ) < r.m := by exact_mod_cast h.pos
  have hlt := Int.emod_lt_of_pos q₀ hm
  have hnn := Int.emod_nonneg q₀ hm.ne'
  refine ⟨⟨(q₀ % r.m).toNat, by omega⟩, ⟨-(q₀ / r.m), ?_⟩, fun q' ⟨n', hn'⟩ => ?_⟩
  · have e : ∀ j, r.τ (2 * (q₀ % r.m) + j) + (q₀ / r.m : ℤ) * (2 * π) = r.τ (2 * q₀ + j) :=
      fun j => by rw [← h.shift, Int.emod_add_ediv_mul q₀]
    simp only [Int.toNat_of_nonneg hnn, mem_Ioo, Int.cast_neg, neg_mul] at *
    constructor <;> linarith [e i, e (i + 1), ht.1, ht.2]
  · have e1 : r.τ (2 * (q₀ + n' * r.m) + i) < r.τ (2 * (q' : ℤ) + (i + 1)) := by
      rw [h.shift]
      linarith [ht.1, hn'.2]
    have e2 : r.τ (2 * (q' : ℤ) + i) < r.τ (2 * (q₀ + n' * r.m) + (i + 1)) := by
      rw [h.shift]
      linarith [ht.2, hn'.1]
    rw [h.strictMono.lt_iff_lt] at e1 e2
    have he : (q' : ℤ) = q₀ + n' * r.m := by omega
    apply Fin.ext
    rw [← Nat.cast_inj (R := ℤ), Int.toNat_of_nonneg hnn, show q₀ = q' + (-n') * r.m by
      rw [he]; ring, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]

theorem IsRailOf.Y_ne (h : r.IsRailOf c) (q : ℤ) : r.Y (q - 1) ≠ r.Y q := fun e => by
  obtain ⟨θ, hθ⟩ := exists_between (h.strictMono (lt_add_one (2 * q)))
  have := h.deriv_vertical q θ hθ
  rw [e, sub_self, zero_mul] at this
  exact lt_irrefl 0 this

theorem IsRailOf.X_ne (h : r.IsRailOf c) (q : ℤ) : r.X q ≠ r.X (q + 1) := fun e => by
  obtain ⟨θ, hθ⟩ := exists_between (h.strictMono (show 2 * q + 1 < 2 * q + 2 by omega))
  have := h.deriv_horizontal q θ hθ
  rw [e, sub_self, zero_mul] at this
  exact lt_irrefl 0 this

theorem IsRailOf.two_le (h : r.IsRailOf c) : 2 ≤ r.m := by
  have hne : r.m ≠ 1 := fun h1 => by
    have hp := h.periodic_Y (-1)
    rw [h1, Nat.cast_one, neg_add_cancel] at hp
    exact h.Y_ne 0 (by rw [zero_sub, hp])
  have := h.pos
  omega

end Rail

/-- The signs of three numbers with positive product. -/
theorem pos_iff_iff_of_mul_pos {x y z : ℝ} (h : 0 < x * y * z) :
    0 < x ↔ (0 < y ↔ 0 < z) := by
  rcases mul_pos_iff.1 h with ⟨hxy, hz⟩ | ⟨hxy, hz⟩
  · rcases mul_pos_iff.1 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp [hx, hy, hz, hx.not_gt, hy.not_gt]
  · rcases mul_neg_iff.1 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp [hx, hy, hx.not_gt, hy.not_gt, hz.not_gt]

/-- Two nowhere vanishing values of a continuous function on an interval have the same sign. -/
theorem pos_iff_pos_of_ne_zero {f : ℝ → ℝ} {x y : ℝ} (hf : Continuous f)
    (h : ∀ t ∈ uIcc x y, f t ≠ 0) : 0 < f x ↔ 0 < f y := by
  have hx := h x left_mem_uIcc
  have hy := h y right_mem_uIcc
  constructor <;> intro hp <;> by_contra hn
  · obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc hf.continuousOn
      (show (0 : ℝ) ∈ uIcc (f x) (f y) from mem_uIcc_of_ge (not_lt.1 hn) hp.le)
    exact h t ht h0
  · obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc hf.continuousOn
      (show (0 : ℝ) ∈ uIcc (f x) (f y) from mem_uIcc_of_le (not_lt.1 hn) hp.le)
    exact h t ht h0

namespace IsRectilinear

theorem existsUnique_hasVertexV (h : IsRectilinear g a δ d r) (hδ : 0 ≤ δ) (hk : k + 1 < 2 * g) :
    ∃! q : Fin (r (k + 1)).m, HasVertexV r (k + 1) q := by
  obtain ⟨q₀, hq₀⟩ := h.window_snd k hk 0 (near_zero hδ k)
  simpa [HasVertexV] using
    (h.rail (k + 1) hk).existsUnique_time 0 (t := 0) (q₀ := q₀) (by simpa using hq₀)

theorem existsUnique_hasVertexH (h : IsRectilinear g a δ d r) (hδ : 0 ≤ δ) (hk : k + 1 < 2 * g) :
    ∃! q : Fin (r k).m, HasVertexH g r k q := by
  obtain ⟨q₀, hq₀⟩ := h.window_fst k hk π (near_pi hδ k)
  simpa [HasVertexH, hk] using
    (h.rail k (by omega)).existsUnique_time 1 (t := π) (q₀ := q₀) (by simpa using hq₀)

theorem periodic_deriv (h : IsRectilinear g a δ d r) (k : ℕ) :
    Periodic (deriv (d.c k)) (2 * π) := fun x => by
  have e : (fun y => d.c k (y + 2 * π)) = d.c k := funext (h.data.periodic_c k)
  calc deriv (d.c k) (x + 2 * π) = deriv (fun y => d.c k (y + 2 * π)) x :=
        (deriv_comp_add_const (d.c k) (2 * π) x).symm
    _ = deriv (d.c k) x := by rw [e]

variable {q : ℤ}

/-- A vertical interval through a vertex runs over its line past it. -/
theorem vertex_vertical_side (h : IsRectilinear g a δ d r) (hr : IsRoots g a) (hδ : 0 ≤ δ)
    (hk : k + 1 < 2 * g) (hq : HasVertexV r (k + 1) q) :
    (r (k + 1)).X q = d.p k 0 ∧
      (0 < (r (k + 1)).Y q - (r (k + 1)).Y (q - 1) ∧
          (r (k + 1)).Y (q - 1) < d.p k 1 ∧ d.p k 1 < (r (k + 1)).Y q ∨
        (r (k + 1)).Y q - (r (k + 1)).Y (q - 1) < 0 ∧
          (r (k + 1)).Y q < d.p k 1 ∧ d.p k 1 < (r (k + 1)).Y (q - 1)) := by
  obtain ⟨-, n, hn⟩ := hq
  have hR := h.rail (k + 1) hk
  have hn' : (n : ℝ) * (2 * π) ∈ (r (k + 1)).vertI q := Ioo_subset_Icc_self hn
  have hcn : d.c (k + 1) (n * (2 * π)) = d.p k := by
    rw [← (h.exists_snd_frame hr hδ hk).1]
    simpa using (h.data.periodic_c (k + 1)).int_mul n 0
  have hmono := hR.strictMonoOn_vertI ((h.data.smooth_c (k + 1)).differentiable (by simp)) q
  have hle : (r (k + 1)).τ (2 * q) ≤ (r (k + 1)).τ (2 * q + 1) :=
    (hR.strictMono (lt_add_one _)).le
  have h1 := hmono (left_mem_Icc.2 hle) hn' hn.1
  have h2 := hmono hn' (right_mem_Icc.2 hle) hn.2
  simp only [(hR.start_vertI q).2, (hR.end_vertI q).2, hcn] at h1 h2
  refine ⟨by rw [← hR.vertical q _ hn', hcn], ?_⟩
  rcases lt_or_gt_of_ne (sub_ne_zero.2 (hR.Y_ne q).symm) with hneg | hpos
  · exact Or.inr ⟨hneg, by nlinarith, by nlinarith⟩
  · exact Or.inl ⟨hpos, by nlinarith, by nlinarith⟩

/-- A horizontal interval through a vertex runs over its line past it. -/
theorem vertex_horizontal_side (h : IsRectilinear g a δ d r) (hr : IsRoots g a) (hδ : 0 ≤ δ)
    (hk : k + 1 < 2 * g) (hq : HasVertexH g r k q) :
    (r k).Y q = d.p k 1 ∧
      (0 < (r k).X (q + 1) - (r k).X q ∧
          (r k).X q < d.p k 0 ∧ d.p k 0 < (r k).X (q + 1) ∨
        (r k).X (q + 1) - (r k).X q < 0 ∧
          (r k).X (q + 1) < d.p k 0 ∧ d.p k 0 < (r k).X q) := by
  obtain ⟨-, n, hn⟩ := hq
  have hk' : k < 2 * g := by omega
  have hR := h.rail k hk'
  have hn' : π + (n : ℝ) * (2 * π) ∈ (r k).horI q := Ioo_subset_Icc_self hn
  have hcn : d.c k (π + n * (2 * π)) = d.p k := by
    rw [← (h.exists_fst_frame hr hδ hk).1]; exact (h.data.periodic_c k).int_mul n π
  have hmono := hR.strictMonoOn_horI ((h.data.smooth_c k).differentiable (by simp)) q
  have hle : (r k).τ (2 * q + 1) ≤ (r k).τ (2 * q + 2) := (hR.strictMono (by omega)).le
  have h1 := hmono (left_mem_Icc.2 hle) hn' hn.1
  have h2 := hmono hn' (right_mem_Icc.2 hle) hn.2
  have hend : d.c k ((r k).τ (2 * q + 2)) 0 = (r k).X (q + 1) := by
    rw [show 2 * q + 2 = 2 * (q + 1) by ring]
    exact (hR.start_vertI (q + 1)).1
  simp only [(hR.end_vertI q).1, hend, hcn] at h1 h2
  refine ⟨by rw [← hR.horizontal q _ hn', hcn], ?_⟩
  rcases lt_or_gt_of_ne (sub_ne_zero.2 (hR.X_ne q).symm) with hneg | hpos
  · exact Or.inr ⟨hneg, by nlinarith, by nlinarith⟩
  · exact Or.inl ⟨hpos, by nlinarith, by nlinarith⟩

/-- A vertical interval through a vertex runs over its line past it, and the vertex gives the
side of the surface along it. -/
theorem vertex_vertical (h : IsRectilinear g a δ d r) (hf : IsSignFramed g d r)
    (hr : IsRoots g a) (hδ : 0 ≤ δ) (hk : k + 1 < 2 * g) (hq : HasVertexV r (k + 1) q) :
    (r (k + 1)).X q = d.p k 0 ∧
      (0 < (r (k + 1)).Y q - (r (k + 1)).Y (q - 1) ∧
          (r (k + 1)).Y (q - 1) < d.p k 1 ∧ d.p k 1 < (r (k + 1)).Y q ∨
        (r (k + 1)).Y q - (r (k + 1)).Y (q - 1) < 0 ∧
          (r (k + 1)).Y q < d.p k 1 ∧ d.p k 1 < (r (k + 1)).Y (q - 1)) ∧
      ∀ θ ∈ (r (k + 1)).vertI q,
        (0 < d.ν (k + 1) θ 0 ↔
          (0 < d.A k 0 * d.B k 1 ↔ (r (k + 1)).Y q - (r (k + 1)).Y (q - 1) < 0)) := by
  obtain ⟨hX, hside⟩ := h.vertex_vertical_side hr hδ hk hq
  obtain ⟨-, n, hn⟩ := hq
  obtain ⟨-, t, -, hd, hν⟩ := h.exists_snd_frame hr hδ hk
  have hn' : (n : ℝ) * (2 * π) ∈ (r (k + 1)).vertI q := Ioo_subset_Icc_self hn
  have hνn : d.ν (k + 1) (n * (2 * π)) = -(t • d.A k) := by
    rw [← hν]
    simpa using (h.data.periodic_ν (k + 1)).int_mul n 0
  have hdn : deriv (d.c (k + 1)) (n * (2 * π)) = t • d.B k := by
    rw [← hd]
    simpa using (h.periodic_deriv (k + 1)).int_mul n 0
  have hder := (h.rail (k + 1) hk).deriv_vertical q _ hn
  rw [hdn, PiLp.smul_apply, smul_eq_mul] at hder
  refine ⟨hX, hside, fun θ hθ => ?_⟩
  set Δ := (r (k + 1)).Y q - (r (k + 1)).Y (q - 1)
  have hcont : Continuous fun s => d.ν (k + 1) s 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (h.data.smooth_ν (k + 1)).continuous
  rw [pos_iff_pos_of_ne_zero hcont (x := θ) (y := n * (2 * π))
    fun s hs => hf.vertical _ hk q s (uIcc_subset_Icc hθ hn' hs), hνn]
  have hA := hf.vertical _ hk q _ hn'
  rw [hνn] at hA
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hA ⊢
  have hA0 : d.A k 0 ≠ 0 := fun e => by simp [e] at hA
  rw [← neg_pos (a := Δ)]
  refine pos_iff_iff_of_mul_pos ?_
  rw [show -(t * d.A k 0) * (d.A k 0 * d.B k 1) * -Δ = Δ * (t * d.B k 1) * (d.A k 0 * d.A k 0)
    by ring]
  exact mul_pos hder (mul_self_pos.2 hA0)

/-- A horizontal interval through a vertex runs over its line past it, and the vertex gives the
side of the surface along it. -/
theorem vertex_horizontal (h : IsRectilinear g a δ d r) (hf : IsSignFramed g d r)
    (hr : IsRoots g a) (hδ : 0 ≤ δ) (hk : k + 1 < 2 * g) (hq : HasVertexH g r k q) :
    (r k).Y q = d.p k 1 ∧
      (0 < (r k).X (q + 1) - (r k).X q ∧
          (r k).X q < d.p k 0 ∧ d.p k 0 < (r k).X (q + 1) ∨
        (r k).X (q + 1) - (r k).X q < 0 ∧
          (r k).X (q + 1) < d.p k 0 ∧ d.p k 0 < (r k).X q) ∧
      ∀ θ ∈ (r k).horI q,
        (0 < d.ν k θ 1 ↔
          (0 < d.A k 0 * d.B k 1 ↔ 0 < (r k).X (q + 1) - (r k).X q)) := by
  obtain ⟨hY, hside⟩ := h.vertex_horizontal_side hr hδ hk hq
  obtain ⟨-, n, hn⟩ := hq
  obtain ⟨-, t, -, hd, hν⟩ := h.exists_fst_frame hr hδ hk
  have hk' : k < 2 * g := by omega
  have hn' : π + (n : ℝ) * (2 * π) ∈ (r k).horI q := Ioo_subset_Icc_self hn
  have hνn : d.ν k (π + n * (2 * π)) = t • d.B k := by
    rw [← hν]; exact (h.data.periodic_ν k).int_mul n π
  have hdn : deriv (d.c k) (π + n * (2 * π)) = t • d.A k := by
    rw [← hd]; exact (h.periodic_deriv k).int_mul n π
  have hder := (h.rail k hk').deriv_horizontal q _ hn
  rw [hdn, PiLp.smul_apply, smul_eq_mul] at hder
  refine ⟨hY, hside, fun θ hθ => ?_⟩
  set Δ := (r k).X (q + 1) - (r k).X q
  have hcont : Continuous fun s => d.ν k s 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (h.data.smooth_ν k).continuous
  rw [pos_iff_pos_of_ne_zero hcont (x := θ) (y := π + n * (2 * π))
    fun s hs => hf.horizontal _ hk' q s (uIcc_subset_Icc hθ hn' hs), hνn]
  have hB := hf.horizontal _ hk' q _ hn'
  rw [hνn] at hB
  simp only [PiLp.smul_apply, smul_eq_mul] at hB ⊢
  refine pos_iff_iff_of_mul_pos ?_
  rw [show t * d.B k 1 * (d.A k 0 * d.B k 1) * Δ = Δ * (t * d.A k 0) * (d.B k 1 * d.B k 1)
    by ring]
  exact mul_pos hder (mul_self_pos.2 (right_ne_zero_of_mul hB))

end IsRectilinear

end Knot.SpineModel

end
