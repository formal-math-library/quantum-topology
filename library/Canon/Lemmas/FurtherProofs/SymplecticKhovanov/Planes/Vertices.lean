/-
The shifted submanifold near the vertices.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Shift

/-!
# The shifted submanifold near the vertices

After the shift the submanifold crosses the lines `x + y = 0` of the planes over the vertices only.
There it is a product with lines that are parallel to the axes.

## Main definitions

* `SymplecticKhovanov.axes S`: the product of the real axes of the planes in `S` and the imaginary
  axes of the others.

## Main results

* `SymplecticKhovanov.IsResolved.mem_shift_iff`: the shifted submanifold near a vertex.
* `SymplecticKhovanov.IsResolved.inter_shift`: the common points.
-/

open Set HeegaardFloer SeidelSmith
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {N : ℕ} {S : Fin N → Bool}

/-- The real axes of the planes in `S` and the imaginary axes of the others. -/
def axes (S : Fin N → Bool) : Submodule ℝ (Fin N → ℂ) where
  carrier := {w | ∀ k, if S k then (w k).im = 0 else (w k).re = 0}
  add_mem' {v w} hv hw k := by
    have h := hv k
    have h' := hw k
    split_ifs at h h' ⊢ <;> simp [h, h']
  zero_mem' k := by split_ifs <;> rfl
  smul_mem' c w hw k := by
    have h := hw k
    split_ifs at h ⊢ <;> simp [h]

/-- Near the diagonal the shift is a translation. -/
theorem diagonalShift_eq {r : ℝ} {ζ : ℂ} (h : |ζ.re - ζ.im| ≤ 5 / 2) :
    diagonalShift r ζ = ζ - r * (1 + Complex.I) := by
  rw [diagonalShift, Real.smoothTransition.one_of_one_le, mul_one]
  have h1 := (sq_le_sq' (by linarith [abs_nonneg (ζ.re - ζ.im)]) h)
  rw [sq_abs] at h1
  linarith

/-- The coordinates of a vertex. -/
theorem vertex_apply (S : Fin N → Bool) (k : Fin N) :
    vertex S k = corner 2 S k - (1 + Complex.I) := by
  rw [vertex, diagonalShift_eq, Complex.ofReal_one, one_mul]
  unfold corner
  split_ifs <;> norm_num

/-- The vertices lie on the lines `x + y = 0`. -/
theorem vertex_mem_antidiagonal (S : Fin N → Bool) : vertex S ∈ antidiagonal N := fun k => by
  rw [vertex_apply, corner]
  split_ifs <;> norm_num

/-- The coordinates of the vertices are not near the origins. -/
theorem half_lt_norm_vertex (S : Fin N → Bool) (k : Fin N) : 1 / 2 < ‖vertex S k‖ := by
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
  rw [vertex_apply, corner]
  split_ifs <;> norm_num

/-- A point near a vertex comes from a point near a corner. -/
theorem diagonalShift_add {S : Fin N → Bool} {k : Fin N} {w : ℂ} (h : ‖w‖ ≤ 1 / 4) :
    diagonalShift 1 (corner 2 S k + w) = vertex S k + w := by
  rw [vertex_apply, diagonalShift_eq, Complex.ofReal_one, one_mul]
  · ring
  · have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans h)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans h)
    unfold corner
    split_ifs <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> rw [abs_le] <;>
      constructor <;> linarith

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {L : (Fin N → Bool) → Set M} {V : Set (M × (Fin N → ℂ))} {L₀ : Set M}

namespace IsResolved

variable (hV : IsResolved (d := d) L V)
include hV

/-- Far out the submanifold is a product in all planes at once. -/
theorem smul_mem {p : M × (Fin N → ℂ)} (hp : p ∈ V) (h : ∀ k, 1 / 2 ≤ ‖p.2 k‖) {c : Fin N → ℝ}
    (hc : ∀ k, 1 / 2 ≤ ‖c k * p.2 k‖) : (p.1, fun k => c k * p.2 k) ∈ V := by
  classical
  have key : ∀ T : Finset (Fin N), (p.1, fun k => if k ∈ T then c k * p.2 k else p.2 k) ∈ V := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hp
    | insert k T hk ih =>
      have h1 := hV.update_mem _ ih k (by simpa [hk] using h k) (c k) (by simpa [hk] using hc k)
      have h2 : Function.update (fun l => if l ∈ T then c l * p.2 l else p.2 l) k
          (c k * if k ∈ T then c k * p.2 k else p.2 k) =
            fun l => if l ∈ insert k T then c l * p.2 l else p.2 l := by
        funext l
        by_cases hl : l = k
        · subst hl
          simp [hk]
        · simp [hl]
      exact h2 ▸ h1
  simpa using key Finset.univ

/-- **Near a vertex** the shifted submanifold is a product. -/
theorem mem_shift_iff {p : M × (Fin N → ℂ)} (hp : ∀ k, ‖p.2 k - vertex S k‖ ≤ 1 / 4) :
    p ∈ shiftPlanes 1 '' V ↔ p.1 ∈ L S ∧ p.2 - vertex S ∈ axes S := by
  have h1 : shiftPlanes 1 (p.1, corner 2 S + (p.2 - vertex S)) = p :=
    Prod.ext rfl (funext fun k => (diagonalShift_add (hp k)).trans (add_sub_cancel _ _))
  have h2 : p ∈ shiftPlanes 1 '' V ↔ (p.1, corner 2 S + (p.2 - vertex S)) ∈ V := by
    refine ⟨?_, fun h => ⟨_, h, h1⟩⟩
    rintro ⟨q, hq, h⟩
    rwa [← shiftPlanes_neg_shiftPlanes 1 (p.1, _), h1, ← h, shiftPlanes_neg_shiftPlanes]
  have hr : ∀ k, |(p.2 k - vertex S k).re| ≤ 1 / 4 := fun k =>
    (Complex.abs_re_le_norm _).trans (hp k)
  have hi : ∀ k, |(p.2 k - vertex S k).im| ≤ 1 / 4 := fun k =>
    (Complex.abs_im_le_norm _).trans (hp k)
  have h3 : ∀ k, 1 / 2 ≤ ‖(corner 2 S : Fin N → ℂ) k‖ := fun k => by
    unfold corner
    split_ifs <;> norm_num
  have h4 : ∀ k, 1 / 2 ≤ ‖(corner 2 S + (p.2 - vertex S)) k‖ := fun k => by
    have h := norm_sub_le_norm_add (corner 2 S k) ((p.2 - vertex S) k)
    have h' : ‖corner 2 S k‖ = 2 := by
      unfold corner
      split_ifs <;> norm_num
    have := hp k
    rw [h'] at h
    exact le_trans (by simp only [Pi.sub_apply]; linarith) h
  -- the factors
  let c (k : Fin N) : ℝ := 1 + ((p.2 k - vertex S k).re + (p.2 k - vertex S k).im) / 2
  have hc : ∀ k, c k ≠ 0 := fun k => by
    have h := abs_le.1 (hr k)
    have h' := abs_le.1 (hi k)
    have : 0 < c k := by
      simp only [c]
      linarith
    exact this.ne'
  have h5 : p.2 - vertex S ∈ axes S →
      corner 2 S + (p.2 - vertex S) = fun k => (c k : ℂ) * corner 2 S k := fun h => by
    funext k
    have h' := h k
    simp only [c, corner, Pi.add_apply, Pi.sub_apply] at h' ⊢
    split_ifs at h' ⊢ with hk
    · apply Complex.ext <;> simp at h' ⊢ <;> linarith
    · apply Complex.ext <;> simp at h' ⊢ <;> linarith
  rw [h2, ← hV.mem_corner_iff S p.1]
  constructor
  · intro h
    have h6 : p.2 - vertex S ∈ axes S := fun k => by
      have h7 := (hV.mem_cross _ h k).2 (h4 k)
      have h8 := abs_le.1 (hr k)
      have h9 := abs_le.1 (hi k)
      simp only [corner, Pi.add_apply, Pi.sub_apply, Complex.add_re, Complex.add_im] at h7 ⊢
      split_ifs at h7 ⊢ with hk
      · simp only [Complex.ofReal_re, Complex.ofReal_im, zero_add] at h7
        exact (mul_eq_zero.1 h7).resolve_left (by linarith)
      · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im] at h7
        have h10 := (mul_eq_zero.1 h7).resolve_right (by linarith)
        linarith
    have h10 : corner 2 S = fun k => ((c k)⁻¹ : ℝ) * (corner 2 S + (p.2 - vertex S)) k := by
      funext k
      rw [h5 h6, Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (hc k))]
    refine ⟨?_, h6⟩
    rw [h10]
    exact hV.smul_mem h h4 fun k => by
      rw [← congrFun h10 k]
      exact h3 k
  · rintro ⟨h, h6⟩
    rw [h5 h6]
    exact hV.smul_mem h h3 fun k => by
      rw [← congrFun (h5 h6) k]
      exact h4 k

/-- The points of the shifted submanifold over a vertex. -/
theorem mem_shift_vertex_iff {m : M} : (m, vertex S) ∈ shiftPlanes 1 '' V ↔ m ∈ L S := by
  rw [hV.mem_shift_iff (S := S) fun k => by rw [sub_self, norm_zero]; norm_num, sub_self]
  exact and_iff_left (zero_mem _)

/-- **The common points** of the lines and the shifted submanifold lie over the vertices. -/
theorem inter_shift : (L₀ ×ˢ antidiagonal N) ∩ shiftPlanes 1 '' V =
    {p | ∃ S, p.2 = vertex S ∧ p.1 ∈ L₀ ∩ L S} := by
  ext p
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    have h3 : ∀ k, p.2 k = 1 - Complex.I ∨ p.2 k = -1 + Complex.I := fun k => by
      obtain ⟨q, hq, rfl⟩ := h2
      exact eq_of_mem_cross (h1 k) ⟨q.2 k, hV.mem_cross q hq k, rfl⟩
    classical
    have h4 : p.2 = vertex (fun k => decide (p.2 k = 1 - Complex.I)) := by
      funext k
      rw [vertex_apply, corner]
      rcases h3 k with h | h
      · rw [decide_eq_true h, h, if_pos rfl]
        push_cast
        ring
      · have h' : p.2 k ≠ 1 - Complex.I := fun h' => by
          have := congrArg Complex.re (h.symm.trans h')
          norm_num at this
        rw [decide_eq_false h', h, if_neg Bool.false_ne_true]
        push_cast
        ring
    refine ⟨_, h4, h0, hV.mem_shift_vertex_iff.1 ?_⟩
    rwa [← h4]
  · rintro ⟨S, h, h0, h1⟩
    obtain ⟨m, ζ⟩ := p
    obtain rfl : ζ = vertex S := h
    exact ⟨⟨h0, vertex_mem_antidiagonal S⟩, hV.mem_shift_vertex_iff.2 h1⟩

end IsResolved

end SymplecticKhovanov
