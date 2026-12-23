/-
A PL homeomorphism of a triangle onto itself that is bent along a median.
-/
import Canon.Lemmas.FurtherTheory.PositiveCube.BentShear

/-!
# A bent homeomorphism of a triangle

The map moves each point horizontally by half the smaller of two barycentric heights.  It fixes
the boundary, is affine on the two sides of a median, and there multiplies determinants by a
positive number, though three points on both sides may change their turning.

## Main results

* `FurtherTheory.PositiveCube.bendEquiv`: the homeomorphism.
* `FurtherTheory.PositiveCube.rowsDet_bend`: determinants where it is affine.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace FurtherTheory.PositiveCube

/-- The points of the triangle. -/
theorem mem_triangle_space {x : Fin 2 → ℝ} :
    x ∈ triangle.space ↔ -10 ≤ x 0 ∧ -10 ≤ x 1 ∧ x 0 + x 1 ≤ 10 := by
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    have hC : Convex ℝ {x : Fin 2 → ℝ | -10 ≤ x 0 ∧ -10 ≤ x 1 ∧ x 0 + x 1 ≤ 10} :=
      fun a ha b hb u v hu hv huv => by
        obtain ⟨a0, a1, a2⟩ := ha
        obtain ⟨b0, b1, b2⟩ := hb
        simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    refine convexHull_min (fun v hv => ?_) hC hxs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hs.2 (Finset.mem_coe.1 hv))
    fin_cases i <;> simp [corners] <;> norm_num
  · rintro ⟨h0, h1, h2⟩
    refine triangle.convexHull_subset_space isOrderedFace_corners.2 ?_
    rw [sum_weights_smul x]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) (sum_weights x)
      fun i _ => subset_convexHull ℝ _ ?_
    · fin_cases i <;> simp [weights] <;> linarith
    · simp

/-- The map `(x, y) ↦ (x + min (10 - x - y) (x + 10) / 2, y)`. -/
def bend (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0 + (if 2 * p 0 + p 1 ≤ 0 then p 0 + 10 else 10 - p 0 - p 1) / 2, p 1]

/-- The inverse of `bend`. -/
def unbend (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![if 4 * q 0 + 3 * q 1 ≤ 20 then (2 * q 0 - 10) / 3 else 2 * q 0 - 10 + q 1, q 1]

theorem bend_of_nonpos {p : Fin 2 → ℝ} (h : 2 * p 0 + p 1 ≤ 0) :
    bend p = ![(3 * p 0 + 10) / 2, p 1] := by
  funext l
  fin_cases l <;> simp [bend, h]
  ring

theorem bend_of_nonneg {p : Fin 2 → ℝ} (h : 0 ≤ 2 * p 0 + p 1) :
    bend p = ![(p 0 + 10 - p 1) / 2, p 1] := by
  funext l
  fin_cases l
  · rcases h.lt_or_eq with h' | h'
    · simp [bend, not_le.2 h']
      ring
    · simp [bend, ← h']
      linarith
  · simp [bend]

theorem unbend_of_le {q : Fin 2 → ℝ} (h : 4 * q 0 + 3 * q 1 ≤ 20) :
    unbend q = ![(2 * q 0 - 10) / 3, q 1] := by
  funext l
  fin_cases l <;> simp [unbend, h]

theorem unbend_of_ge {q : Fin 2 → ℝ} (h : 20 ≤ 4 * q 0 + 3 * q 1) :
    unbend q = ![2 * q 0 - 10 + q 1, q 1] := by
  funext l
  fin_cases l
  · rcases h.lt_or_eq with h' | h'
    · simp [unbend, not_le.2 h']
    · simp [unbend, ← h']
      linarith
  · simp [unbend]

theorem bend_mem {p : Fin 2 → ℝ} (hp : p ∈ triangle.space) : bend p ∈ triangle.space := by
  obtain ⟨h0, h1, h2⟩ := mem_triangle_space.1 hp
  rw [mem_triangle_space]
  rcases le_total (2 * p 0 + p 1) 0 with h | h
  · rw [bend_of_nonpos h]; simp; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rw [bend_of_nonneg h]; simp; refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem unbend_mem {q : Fin 2 → ℝ} (hq : q ∈ triangle.space) : unbend q ∈ triangle.space := by
  obtain ⟨h0, h1, h2⟩ := mem_triangle_space.1 hq
  rw [mem_triangle_space]
  rcases le_total (4 * q 0 + 3 * q 1) 20 with h | h
  · rw [unbend_of_le h]; simp; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rw [unbend_of_ge h]; simp; refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem unbend_bend (p : Fin 2 → ℝ) : unbend (bend p) = p := by
  rcases le_total (2 * p 0 + p 1) 0 with h | h
  · rw [bend_of_nonpos h, unbend_of_le (by simp; linarith)]
    funext l; fin_cases l <;> simp; ring
  · rw [bend_of_nonneg h, unbend_of_ge (by simp; linarith)]
    funext l; fin_cases l <;> simp; ring

theorem bend_unbend (q : Fin 2 → ℝ) : bend (unbend q) = q := by
  rcases le_total (4 * q 0 + 3 * q 1) 20 with h | h
  · rw [unbend_of_le h, bend_of_nonpos (by simp; linarith)]
    funext l; fin_cases l <;> simp; ring
  · rw [unbend_of_ge h, bend_of_nonneg (by simp; linarith)]
    funext l; fin_cases l <;> simp; ring

/-- The affine map `(x, y) ↦ (a x + b y + c, y)`. -/
def horizontal (a b c : ℝ) : (Fin 2 → ℝ) →ᵃ[ℝ] Fin 2 → ℝ :=
  (LinearMap.pi ![a • LinearMap.proj 0 + b • LinearMap.proj 1, LinearMap.proj 1]).toAffineMap +
    AffineMap.const ℝ _ ![c, 0]

@[simp] theorem horizontal_apply (a b c : ℝ) (x : Fin 2 → ℝ) :
    horizontal a b c x = ![a * x 0 + b * x 1 + c, x 1] := by
  funext l
  fin_cases l <;> simp [horizontal]

/-- A map given by affine maps on the two sides of a line is PL on the triangle. -/
theorem isPLMap_two_sides {f : triangle.space → Fin 2 → ℝ} (ℓ : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ)
    (A B : (Fin 2 → ℝ) →ᵃ[ℝ] Fin 2 → ℝ) (hA : ∀ x : triangle.space, 0 ≤ ℓ x → f x = A x)
    (hB : ∀ x : triangle.space, ℓ x ≤ 0 → f x = B x) : triangle.IsPLMap f := by
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_inter_halfSpaces triangle finite_faces_triangle
    (P := ∅) (L := {ℓ}) finite_empty (finite_singleton _)
  refine ⟨finite_faces_triangle, T, hT, hsp.trans (by simp), fun σ hσ => ?_⟩
  rcases hsign σ hσ ℓ rfl with h | h
  · exact ⟨A, fun x hx => hA x (h x hx)⟩
  · exact ⟨B, fun x hx => hB x (h x hx)⟩

/-- The bent homeomorphism of the triangle. -/
def bendEquiv : PLEquiv triangle triangle where
  toFun x := ⟨bend x, bend_mem x.2⟩
  invFun x := ⟨unbend x, unbend_mem x.2⟩
  left_inv x := Subtype.ext (unbend_bend x)
  right_inv x := Subtype.ext (bend_unbend x)
  isPLMap_toFun := isPLMap_two_sides
    ((2 : ℝ) • (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj 1).toAffineMap
    (horizontal (1 / 2) (-(1 / 2)) 5) (horizontal (3 / 2) 0 5)
    (fun x h => by
      simp at h
      simp [bend_of_nonneg h]
      ring)
    fun x h => by
      simp at h
      simp [bend_of_nonpos h]
      ring
  isPLMap_invFun := isPLMap_two_sides
    (((4 : ℝ) • (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + (3 : ℝ) • LinearMap.proj 1).toAffineMap -
      AffineMap.const ℝ _ (20 : ℝ))
    (horizontal 2 1 (-10)) (horizontal (2 / 3) 0 (-(10 / 3)))
    (fun x h => by
      simp at h
      simp [unbend_of_ge h]
      ring)
    fun x h => by
      simp at h
      simp [unbend_of_le h]
      ring

/-- Where `bend` is affine on the convex hull of three points of the triangle it keeps the sign of
their determinant. -/
theorem rowsDet_bend {p : Fin 3 → Fin 2 → ℝ}
    (h : ∀ i j, bend ((1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p j) =
      (1 / 2 : ℝ) • bend (p i) + (1 / 2 : ℝ) • bend (p j)) :
    0 ≤ rowsDet p * rowsDet fun i => bend (p i) := by
  have hside : ∀ i j, ¬(2 * p i 0 + p i 1 < 0 ∧ 0 < 2 * p j 0 + p j 1) := fun i j ⟨hi, hj⟩ => by
    have e := congrFun (h i j) 0
    rw [bend_of_nonpos hi.le, bend_of_nonneg hj.le] at e
    rcases le_total (2 * ((1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p j) 0 +
      ((1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p j) 1) 0 with hm | hm
    · rw [bend_of_nonpos hm] at e
      simp at e hm
      linarith
    · rw [bend_of_nonneg hm] at e
      simp at e hm
      linarith
  by_cases hn : ∃ i, 2 * p i 0 + p i 1 < 0
  · obtain ⟨i, hi⟩ := hn
    have e : ∀ j, bend (p j) = ![(3 * p j 0 + 10) / 2, p j 1] := fun j =>
      bend_of_nonpos (not_lt.1 fun hj => hside i j ⟨hi, hj⟩)
    have hd : rowsDet (fun i => bend (p i)) = 3 / 2 * rowsDet p := by
      simp only [e, rowsDet_plane]
      simp
      ring
    rw [hd, mul_left_comm]
    exact mul_nonneg (by norm_num) (mul_self_nonneg _)
  · have e : ∀ j, bend (p j) = ![(p j 0 + 10 - p j 1) / 2, p j 1] := fun j =>
      bend_of_nonneg (not_lt.1 fun hj => hn ⟨j, hj⟩)
    have hd : rowsDet (fun i => bend (p i)) = 1 / 2 * rowsDet p := by
      simp only [e, rowsDet_plane]
      simp
      ring
    rw [hd, mul_left_comm]
    exact mul_nonneg (by norm_num) (mul_self_nonneg _)

/-- Three points of the triangle on the two sides of the median. -/
def bendProbe : Fin 3 → Fin 2 → ℝ :=
  ![![-6, -6], ![3, 3], ![0, 1 / 10]]

theorem bendProbe_mem (i : Fin 3) : bendProbe i ∈ triangle.space := by
  rw [mem_triangle_space]
  fin_cases i <;> simp [bendProbe] <;> norm_num

/-- The bend turns the three points round the other way. -/
theorem rowsDet_bendProbe :
    0 < rowsDet bendProbe ∧ rowsDet (fun i => bend (bendProbe i)) < 0 := by
  constructor <;> simp [rowsDet_plane, bend, bendProbe] <;> norm_num

end FurtherTheory.PositiveCube
