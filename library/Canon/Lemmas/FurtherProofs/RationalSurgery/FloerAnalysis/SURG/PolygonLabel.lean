/-
The label identity of a polygon with its multiplicities.
-/
import Canon.Lemmas.FloerAnalysis.HS.PolygonJump
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.CircleLabel

/-!
# Labels of generators and jumps of domains

Cut each curve of a family at an angle `θ₀`.  A lift of a map to the circle along the curve loses
there the turns of its degree, so it becomes a function on the curve, and the sum over a point of
the torus of the family depends only on that point: the label of the point.  Along the boundary of
a polygon the changes of the labels and the degrees times the jumps of the domain at the cuts add
up to zero.  For a disc this is the difference of Alexander gradings or of labels of `Spin^c`
classes; for a triangle it fixes the difference of the multiplicities at the two basepoints.

## Main definitions

* `FloerAnalysis.Surgery.cutLift`: a lift without the turns past the cut.
* `FloerAnalysis.Surgery.pointSum`: the sum of periodic functions at a point of a torus.

## Main results

* `FloerAnalysis.Surgery.sum_cutLift_add_jump_eq_zero`: the identity for polygons.
* `FloerAnalysis.Surgery.triangle_label_identity`: the identity for triangles.
-/

open Set Metric Topology HeegaardFloer Function
open scoped Real Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

/-- The lift `H` of a map of degree `n` less its turns past the angle `θ₀`. -/
def cutLift (H : ℝ → ℝ) (n : ℤ) (θ₀ θ : ℝ) : ℝ :=
  H θ - n * ⌊(θ - θ₀) / (2 * π)⌋ * (2 * π)

/-- Without its turns a lift is periodic. -/
theorem periodic_cutLift {H : ℝ → ℝ} {n : ℤ} (hn : ∀ θ, H (θ + 2 * π) = H θ + n * (2 * π))
    (θ₀ : ℝ) : Periodic (cutLift H n θ₀) (2 * π) := fun θ => by
  have e : (θ + 2 * π - θ₀) / (2 * π) = (θ - θ₀) / (2 * π) + 1 := by field_simp; ring
  rw [cutLift, cutLift, hn, e, Int.floor_add_one]
  push_cast
  ring

/-- An increase of a lift is that of the cut lift and the turns at the cut. -/
theorem sub_eq_cutLift_sub (H : ℝ → ℝ) (n : ℤ) (θ₀ s t : ℝ) :
    H t - H s = cutLift H n θ₀ t - cutLift H n θ₀ s + n * crossCount θ₀ s t * (2 * π) := by
  simp only [cutLift, crossCount]
  push_cast
  ring

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Periodic functions on disjoint simple curves have one sum at a point of their torus. -/
theorem sum_eq_of_mk_eq {c : Fin d → Circle → S} (hinj : ∀ k, Injective (c k))
    (hdis : Pairwise (Disjoint on fun k => range (c k))) {F : Fin d → ℝ → ℝ}
    (hF : ∀ k, Periodic (F k) (2 * π)) {s t : Fin d → ℝ}
    (h : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) =
      SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k)))) :
    ∑ k, F k (s k) = ∑ k, F k (t k) := by
  obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : c k (Circle.exp (t k)) = c (e k) (Circle.exp (s (e k))) := congrFun he k
  have hek : e k = k := by
    by_contra hne
    exact disjoint_left.1 (hdis (Ne.symm hne)) (mem_range_self _) ⟨_, hk.symm⟩
  rw [hek] at hk
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj k hk)
  rw [hm]
  exact ((hF k).int_mul m (s k)).symm

open scoped Classical in
/-- The sum at a point of the torus of `c` of functions of the angles. -/
def pointSum (c : Fin d → Circle → S) (F : Fin d → ℝ → ℝ) (x : SymmetricProductSpace S d) : ℝ :=
  if h : ∃ s : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x then
    ∑ k, F k (h.choose k)
  else 0

/-- The sum at a point is the sum at any of its angle tuples. -/
theorem pointSum_eq {c : Fin d → Circle → S} (hinj : ∀ k, Injective (c k))
    (hdis : Pairwise (Disjoint on fun k => range (c k))) {F : Fin d → ℝ → ℝ}
    (hF : ∀ k, Periodic (F k) (2 * π)) {x : SymmetricProductSpace S d} {s : Fin d → ℝ}
    (h : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x) :
    pointSum c F x = ∑ k, F k (s k) := by
  have hx : ∃ t : Fin d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = x :=
    ⟨s, h⟩
  rw [pointSum, dif_pos hx]
  exact sum_eq_of_mk_eq hinj hdis hF (hx.choose_spec.trans h.symm)

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **The identity for polygons.**  Along the edges the changes of the cut lifts and the degrees
times the jumps at the cuts add up to zero.  The cuts of curves of non-zero degree lie off the
families of the other edges. -/
theorem sum_cutLift_add_jump_eq_zero (f : C(S, Circle))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {m : ℕ} (hm : 2 ≤ m) {t : ℕ → ℝ}
    (hmono : ∀ i < m, t i ≤ t (i + 1)) (hend : t m = t 0 + 2 * π)
    {c : ℕ → Fin d → Circle → S} (hc : ∀ i < m, CurveFamily.IsCurveFamily (c i))
    {v : ℕ → Fin d → ℝ → ℝ} (hv : ∀ i < m, IsBoundaryLift (c i) u (t i) (t (i + 1)) (v i))
    {φ : S → ℤ} (hφ : ∀ w, (∀ i < m, ∀ k, w ∉ range (c i k)) → HasWindingAt w u (φ w))
    {H : ℕ → Fin d → ℝ → ℝ} (hH : ∀ i < m, ∀ k, IsCircleLift f (c i k) (H i k))
    (n : ℕ → Fin d → ℤ) (θ₀ : ℕ → Fin d → ℝ) (j : ℕ → Fin d → ℤ)
    (hoff : ∀ i < m, ∀ k, n i k ≠ 0 → ∀ i' < m, i' ≠ i → ∀ l,
      c i k (Circle.exp (θ₀ i k)) ∉ range (c i' l))
    (hj : ∀ i < m, ∀ k, n i k ≠ 0 → HasJump φ (c i k) (θ₀ i k) (j i k)) :
    ∑ i ∈ Finset.range m, ∑ k,
      (cutLift (H i k) (n i k) (θ₀ i k) (v i k (t (i + 1))) -
        cutLift (H i k) (n i k) (θ₀ i k) (v i k (t i)) + n i k * j i k * (2 * π)) = 0 := by
  rw [← sum_circleLift_increase_eq_zero f u hmono hend hv hH]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => ?_
  rw [sub_eq_cutLift_sub (H i k) (n i k) (θ₀ i k) (v i k (t i)) (v i k (t (i + 1)))]
  have hi := Finset.mem_range.1 hi
  by_cases h0 : n i k = 0
  · simp [h0]
  · rw [(hj i hi k h0).unique
      (hasJump_polygon hm hmono hend hc hv hφ hi k (θ₀ i k) (hoff i hi k h0))]

/-- **The identity for triangles.**  For a map that is `1` on the first family, the labels at the
vertices on the other two families and the degrees times the jumps at the cuts balance. -/
theorem triangle_label_identity {a b c : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c) {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u)
    {φ : S → ℤ} (hφ : ∀ w, w ∉ ⋃ k, range (a k) → w ∉ ⋃ k, range (b k) → w ∉ ⋃ k, range (c k) →
      HasWindingAt w u (φ w))
    {f : C(S, Circle)} (hfa : ∀ k z, f (a k z) = 1)
    {Hb Hc : Fin d → ℝ → ℝ} (hHb : ∀ k, IsCircleLift f (b k) (Hb k))
    (hHc : ∀ k, IsCircleLift f (c k) (Hc k)) {nb nc : Fin d → ℤ}
    (hnb : ∀ k θ, Hb k (θ + 2 * π) = Hb k θ + nb k * (2 * π))
    (hnc : ∀ k θ, Hc k (θ + 2 * π) = Hc k θ + nc k * (2 * π))
    (θb θc : Fin d → ℝ) (jb jc : Fin d → ℤ)
    (hboff : ∀ k, nb k ≠ 0 → ∀ l,
      b k (Circle.exp (θb k)) ∉ range (a l) ∧ b k (Circle.exp (θb k)) ∉ range (c l))
    (hcoff : ∀ k, nc k ≠ 0 → ∀ l,
      c k (Circle.exp (θc k)) ∉ range (a l) ∧ c k (Circle.exp (θc k)) ∉ range (b l))
    (hjb : ∀ k, nb k ≠ 0 → HasJump φ (b k) (θb k) (jb k))
    (hjc : ∀ k, nc k ≠ 0 → HasJump φ (c k) (θc k) (jc k)) :
    pointSum c (fun k => cutLift (Hc k) (nc k) (θc k)) y -
        pointSum c (fun k => cutLift (Hc k) (nc k) (θc k)) v +
      (pointSum b (fun k => cutLift (Hb k) (nb k) (θb k)) x -
        pointSum b (fun k => cutLift (Hb k) (nb k) (θb k)) y) +
      ∑ k, ((nc k * jc k : ℤ) + (nb k * jb k : ℤ) : ℝ) * (2 * π) = 0 := by
  classical
  obtain ⟨hvert, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle hu
  set C := Polygon.triangleFamilies a b c with hC
  have hfam : ∀ i < 3, CurveFamily.IsCurveFamily (C i) := by
    intro i hi
    match i, hi with
    | 0, _ => exact ha
    | 1, _ => exact hc
    | 2, _ => exact hb
  choose V hV using fun i (hi : i < 3) =>
    exists_isBoundaryLift (hfam i hi) (t₀ := Polygon.triangleTimes i)
      (t₁ := Polygon.triangleTimes (i + 1)) fun t ht => hedge i hi t ht
  set v' : ℕ → Fin d → ℝ → ℝ := fun i => if h : i < 3 then V i h else fun _ _ => 0 with hv'
  have hlift : ∀ i < 3, IsBoundaryLift (C i) u (Polygon.triangleTimes i)
      (Polygon.triangleTimes (i + 1)) (v' i) := fun i hi => by
    simp only [hv', dif_pos hi]
    exact hV i hi
  have hends : ∀ i < 3,
      SymmetricProductSpace.mk (fun k => C i k (Circle.exp (v' i k (Polygon.triangleTimes i)))) =
          Polygon.triangleVertices x y v i ∧
        SymmetricProductSpace.mk
            (fun k => C i k (Circle.exp (v' i k (Polygon.triangleTimes (i + 1))))) =
          Polygon.triangleVertices x y v (i + 1) := fun i hi =>
    ⟨((hlift i hi).2 _ (left_mem_Icc.2 (Polygon.triangleTimes_le i hi))).trans (hvert i hi.le),
      ((hlift i hi).2 _ (right_mem_Icc.2 (Polygon.triangleTimes_le i hi))).trans
        (hvert (i + 1) hi)⟩
  let H : ℕ → Fin d → ℝ → ℝ := fun i => match i with | 0 => 0 | 1 => Hc | _ => Hb
  let n : ℕ → Fin d → ℤ := fun i => match i with | 0 => 0 | 1 => nc | _ => nb
  let θ₀ : ℕ → Fin d → ℝ := fun i => match i with | 0 => 0 | 1 => θc | _ => θb
  let j : ℕ → Fin d → ℤ := fun i => match i with | 0 => 0 | 1 => jc | _ => jb
  have key := sum_cutLift_add_jump_eq_zero f (m := 3) (by omega) Polygon.triangleTimes_le
    Polygon.triangleTimes_three hfam hlift (φ := φ) (fun w hw => hφ w
      (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hw 0 (by omega) k hk)
      (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hw 2 (by omega) k hk)
      (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hw 1 (by omega) k hk))
    (H := H) (fun i hi k => by
      match i, hi with
      | 0, _ => exact isCircleLift_zero (hfa k)
      | 1, _ => exact hHc k
      | 2, _ => exact hHb k) n θ₀ j
    (fun i hi k hk i' hi' hne l => by
      match i, hi, hk, i', hi', hne with
      | 0, _, hk, _, _, _ => exact absurd rfl hk
      | 1, _, hk, 0, _, _ => exact (hcoff k hk l).1
      | 1, _, hk, 2, _, _ => exact (hcoff k hk l).2
      | 1, _, _, 1, _, hne => exact absurd rfl hne
      | 2, _, hk, 0, _, _ => exact (hboff k hk l).1
      | 2, _, hk, 1, _, _ => exact (hboff k hk l).2
      | 2, _, _, 2, _, hne => exact absurd rfl hne)
    (fun i hi k hk => by
      match i, hi, hk with
      | 0, _, hk => exact absurd rfl hk
      | 1, _, hk => exact hjc k hk
      | 2, _, hk => exact hjb k hk)
  have hFc : ∀ k, Periodic (cutLift (Hc k) (nc k) (θc k)) (2 * π) := fun k =>
    periodic_cutLift (hnc k) (θc k)
  have hFb : ∀ k, Periodic (cutLift (Hb k) (nb k) (θb k)) (2 * π) := fun k =>
    periodic_cutLift (hnb k) (θb k)
  have e1 : pointSum c (fun k => cutLift (Hc k) (nc k) (θc k)) y = _ :=
    pointSum_eq (s := fun k => v' 1 k (Polygon.triangleTimes 2)) hc.injective hc.disjoint hFc
      (hends 1 (by omega)).2
  have e2 : pointSum c (fun k => cutLift (Hc k) (nc k) (θc k)) v = _ :=
    pointSum_eq (s := fun k => v' 1 k (Polygon.triangleTimes 1)) hc.injective hc.disjoint hFc
      (hends 1 (by omega)).1
  have e3 : pointSum b (fun k => cutLift (Hb k) (nb k) (θb k)) x = _ :=
    pointSum_eq (s := fun k => v' 2 k (Polygon.triangleTimes 3)) hb.injective hb.disjoint hFb
      (hends 2 (by omega)).2
  have e4 : pointSum b (fun k => cutLift (Hb k) (nb k) (θb k)) y = _ :=
    pointSum_eq (s := fun k => v' 2 k (Polygon.triangleTimes 2)) hb.injective hb.disjoint hFb
      (hends 2 (by omega)).1
  rw [e1, e2, e3, e4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at key
  simp only [H, n, θ₀, j, cutLift, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.zero_apply,
    Int.cast_zero, zero_mul, sub_zero, Finset.sum_const_zero, Int.cast_mul, add_mul] at key ⊢
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
