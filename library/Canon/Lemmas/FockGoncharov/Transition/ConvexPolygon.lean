/-
A convex polygon in the plane whose vertices are those of a polygon of triangles.
-/
import Canon.Lemmas.FockGoncharov.Transition.CircleModel
import Canon.Lemmas.FockGoncharov.Transition.Polygon

/-!
# Convex polygons of triangles

Points in cyclic order at the vertices of a polygon of triangles make the triangles plane ones
with disjoint interiors: a plane point determines the point over the surface.

## Main definitions and statements

* `FockGoncharov.nodePoint`: the plane point of a point of a triangle of a polygon.
* `FockGoncharov.PolyNode.coverPoint_eq`: the plane point determines the point over the surface.
-/

open Surface

noncomputable section

namespace FockGoncharov

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3} {q₀ : F × Fin 3}
  {mate : F × Fin 3 → F × Fin 3} (hmate : ∀ q, T.IsMate q (mate q))

/-- The coordinates of a point of the triangle of a branch, counted from the side of entry. -/
def branchWeights (p : Branch m T q₀) (y : idealTriangle) (i : Fin 3) : ℝ :=
  (y : Fin 3 → ℝ) (p.side.2 + i)

theorem branchWeights_spec (p : Branch m T q₀) (y : idealTriangle) :
    (∀ i, 0 ≤ branchWeights p y i ∧ branchWeights p y i < 1) ∧
      branchWeights p y 0 + branchWeights p y 1 + branchWeights p y 2 = 1 := by
  refine ⟨fun i => ⟨idealTriangle_nonneg y.2 _, idealTriangle_lt_one y.2 _⟩, ?_⟩
  have := idealTriangle_sum y.2 p.side.2
  simpa [branchWeights] using this

/-- The plane point with the coordinates of a point of a triangle of a polygon. -/
def nodePoint (Q : ℕ → ℝ × ℝ) (w : Fin 3 → ℕ) (p : Branch m T q₀) (y : idealTriangle) : ℝ × ℝ :=
  ∑ i, branchWeights p y i • Q (w i)

theorem orient_nodePoint (Q : ℕ → ℝ × ℝ) (a b : ℕ) (w : Fin 3 → ℕ) (p : Branch m T q₀)
    (y : idealTriangle) : orient (Q a) (Q b) (nodePoint Q w p y) =
      branchWeights p y 0 * orient (Q a) (Q b) (Q (w 0)) +
        branchWeights p y 1 * orient (Q a) (Q b) (Q (w 1)) +
          branchWeights p y 2 * orient (Q a) (Q b) (Q (w 2)) := by
  rw [nodePoint, orient_sum _ _ (branchWeights_spec p y).2 fun i => Q (w i), Fin.sum_univ_three]

/-- All triples of points up to `N`, in their order, have the orientation `s`. -/
def IsConvexWindow (Q : ℕ → ℝ × ℝ) (s : ℝ) (N : ℕ) : Prop :=
  ∀ i j k, i < j → j < k → k ≤ N → 0 < s * orient (Q i) (Q j) (Q k)

/-- A point of the polygon behind a branch is on the inner side of the chord of the branch, and
on it only on the side of entry. -/
theorem HalfNode.separate {s : ℝ} : ∀ {n : ℕ} {Q : ℕ → ℝ × ℝ}, IsConvexWindow Q s (2 ^ n) →
    ∀ {p q : Branch m T q₀} {w : Fin 3 → ℕ}, HalfNode σ hmate n p q w → ∀ y : idealTriangle,
      s * orient (Q 0) (Q (2 ^ n)) (nodePoint Q w q y) ≤ 0 ∧
        (s * orient (Q 0) (Q (2 ^ n)) (nodePoint Q w q y) = 0 →
          q = p ∧ branchWeights q y 2 = 0 ∧ w 1 = 0 ∧ w 0 = 2 ^ n)
  | n + 1, Q, hQ, p, q, w, h, y => by
    obtain ⟨h12, h20, hN⟩ := HalfNode.bounds hmate h
    set N := 2 ^ (n + 1) with hNdef
    have hneg : ∀ j, 0 < j → j < N → s * orient (Q 0) (Q N) (Q j) < 0 := fun j h0 h1 => by
      have := hQ 0 j N h0 h1 le_rfl
      rw [orient_swap', mul_neg]
      linarith
    have hle : ∀ j, j ≤ N → s * orient (Q 0) (Q N) (Q j) ≤ 0 := fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rw [(orient_self _ _).1, mul_zero]
      rcases hj.eq_or_lt with rfl | h1
      · rw [(orient_self _ _).2.1, mul_zero]
      · exact (hneg j h0 h1).le
    obtain ⟨hu, hsum⟩ := branchWeights_spec q y
    set u := branchWeights q y
    have e : s * orient (Q 0) (Q N) (nodePoint Q w q y) =
        u 0 * (s * orient (Q 0) (Q N) (Q (w 0))) + u 1 * (s * orient (Q 0) (Q N) (Q (w 1))) +
          u 2 * (s * orient (Q 0) (Q N) (Q (w 2))) := by
      rw [orient_nodePoint]
      ring
    have a0 := mul_nonpos_of_nonneg_of_nonpos (hu 0).1 (hle _ (hN 0))
    have a1 := mul_nonpos_of_nonneg_of_nonpos (hu 1).1 (hle _ (hN 1))
    have b2 := hneg (w 2) (by omega) (lt_of_lt_of_le h20 (hN 0))
    have a2 := mul_nonpos_of_nonneg_of_nonpos (hu 2).1 b2.le
    refine ⟨by linarith, fun h0 => ?_⟩
    have u2 : u 2 = 0 := (mul_eq_zero.1 (show u 2 * (s * orient (Q 0) (Q N) (Q (w 2))) = 0 by linarith)).resolve_right b2.ne
    have u0 : u 0 ≠ 0 := fun e0 => by linarith [(hu 1).2]
    have u1 : u 1 ≠ 0 := fun e1 => by linarith [(hu 0).2]
    have z0 := (mul_eq_zero.1 (show u 0 * (s * orient (Q 0) (Q N) (Q (w 0))) = 0 by linarith)).resolve_left u0
    have z1 := (mul_eq_zero.1 (show u 1 * (s * orient (Q 0) (Q N) (Q (w 1))) = 0 by linarith)).resolve_left u1
    have w0 : w 0 = N := (hN 0).eq_or_lt.resolve_right fun hlt =>
      (hneg _ (by omega) hlt).ne z0
    have w1 : w 1 = 0 := by
      by_contra hne
      exact (hneg _ (Nat.pos_of_ne_zero hne) (by have := hN 0; omega)).ne z1
    refine ⟨?_, u2, w1, w0⟩
    have h2 : N = 2 ^ n + 2 ^ n := by rw [hNdef, pow_succ]; omega
    have := Nat.two_pow_pos n
    rcases h with ⟨rfl, -⟩ | h | ⟨v, h, rfl⟩
    · rfl
    · have := (HalfNode.bounds hmate h).2.2 0
      omega
    · simp only at w1
      omega

/-- Glued points of a branch and of the branch behind one of its sides. -/
theorem coverPoint_next_of_weights (p : Branch m T q₀) (b : Fin 3) {y y' : idealTriangle}
    (h : branchWeights p y (b + 2) = 0) (h' : branchWeights (p.next σ hmate b) y' 2 = 0)
    (h1 : branchWeights (p.next σ hmate b) y' 1 = branchWeights p y b) :
    coverPoint (p.next σ hmate b) y' = coverPoint p y := by
  simp only [branchWeights, Branch.next, ← add_assoc] at h h' h1
  have hy' := idealTriangle_sum y'.2 (mate (p.side.1, p.side.2 + b)).2
  have hy := idealTriangle_sum y.2 (p.side.2 + b)
  refine coverPoint_next hmate p b h h' ?_
  refine T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨p.side.2 + b, _,
    (hmate (p.side.1, p.side.2 + b)).1, (hmate (p.side.1, p.side.2 + b)).2, h, h', ?_, ?_⟩) <;> linarith

/-- The plane point determines the point over the surface, behind a branch. -/
theorem HalfNode.coverPoint_eq {s : ℝ} : ∀ {n : ℕ} {Q : ℕ → ℝ × ℝ},
    IsConvexWindow Q s (2 ^ n) → ∀ {p q q' : Branch m T q₀} {w w' : Fin 3 → ℕ},
      HalfNode σ hmate n p q w → HalfNode σ hmate n p q' w' → ∀ {y y' : idealTriangle},
        nodePoint Q w q y = nodePoint Q w' q' y' → coverPoint q y = coverPoint q' y'
  | n + 1, Q, hQ, p, q, q', w, w', h, h', y, y', e => by
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hv := Nat.two_pow_pos n
    have hQ1 : IsConvexWindow Q s (2 ^ n) := fun i j k a b c => hQ i j k a b (by omega)
    have hQ2 : IsConvexWindow (fun j => Q (j + 2 ^ n)) s (2 ^ n) := fun i j k a b c =>
      hQ _ _ _ (by omega) (by omega) (by omega)
    have hpos : 0 < s * orient (Q 0) (Q (2 ^ n)) (Q (2 ^ (n + 1))) :=
      hQ _ _ _ hv (by omega) le_rfl
    have hs0 : s ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
    have hor := (mul_ne_zero_iff.1 hpos.ne').2
    -- the root triangle against the first part
    have one : ∀ {r r' : Branch m T q₀} {v v' : Fin 3 → ℕ} {z z' : idealTriangle}, r = p →
        v = ![2 ^ (n + 1), 0, 2 ^ n] → HalfNode σ hmate n (p.next σ hmate 1) r' v' →
        nodePoint Q v r z = nodePoint Q v' r' z' → coverPoint r z = coverPoint r' z' := by
      intro r r' v v' z z' hr hv' hn he
      subst hr hv'
      obtain ⟨hle, heq⟩ := HalfNode.separate hmate hQ1 hn z'
      have e1 := orient_nodePoint Q 0 (2 ^ n) ![2 ^ (n + 1), 0, 2 ^ n] r z
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        (orient_self (Q 0) (Q (2 ^ n))).1, (orient_self (Q 0) (Q (2 ^ n))).2.1, mul_zero,
        add_zero] at e1
      rw [he] at e1
      have u0 : branchWeights r z 0 = 0 := by
        rw [e1] at hle
        nlinarith [(branchWeights_spec r z).1 0]
      obtain ⟨rfl, u2, w1, w0⟩ := heq (by rw [e1, u0]; ring)
      have e2 := congrArg (orient (Q (2 ^ (n + 1))) (Q 0)) he
      rw [orient_nodePoint, orient_nodePoint] at e2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, w0, w1, u0, u2,
        (orient_self (Q (2 ^ (n + 1))) (Q 0)).2.1, mul_zero, zero_mul, zero_add, add_zero] at e2
      rw [orient_rotate (Q 0) (Q (2 ^ n)) (Q (2 ^ (n + 1))) |>.symm.trans
        (orient_rotate (Q (2 ^ n)) (Q (2 ^ (n + 1))) (Q 0)).symm] at hor
      have u20 := mul_right_cancel₀ hor e2
      refine (coverPoint_next_of_weights hmate r 1 u0 u2 ?_).symm
      have := (branchWeights_spec r z).2
      have := (branchWeights_spec (r.next σ hmate 1) z').2
      linarith
    -- the root triangle against the second part
    have two : ∀ {r r' : Branch m T q₀} {v v' : Fin 3 → ℕ} {z z' : idealTriangle}, r = p →
        v = ![2 ^ (n + 1), 0, 2 ^ n] → HalfNode σ hmate n (p.next σ hmate 2) r' v' →
        nodePoint Q v r z = nodePoint Q (fun i => v' i + 2 ^ n) r' z' →
          coverPoint r z = coverPoint r' z' := by
      intro r r' v v' z z' hr hv' hn he
      subst hr hv'
      obtain ⟨hle, heq⟩ := HalfNode.separate hmate hQ2 hn z'
      have hnp : ∀ (v' : Fin 3 → ℕ) (r' : Branch m T q₀) (z' : idealTriangle),
          nodePoint (fun j => Q (j + 2 ^ n)) v' r' z' =
            nodePoint Q (fun i => v' i + 2 ^ n) r' z' := fun _ _ _ => rfl
      rw [hnp] at hle heq
      simp only [zero_add, ← h2] at hle heq
      have e1 := orient_nodePoint Q (2 ^ n) (2 ^ (n + 1)) ![2 ^ (n + 1), 0, 2 ^ n] r z
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        (orient_self (Q (2 ^ n)) (Q (2 ^ (n + 1)))).1,
        (orient_self (Q (2 ^ n)) (Q (2 ^ (n + 1)))).2.1, mul_zero, add_zero, zero_add] at e1
      rw [he, orient_rotate (Q 0) (Q (2 ^ n)) (Q (2 ^ (n + 1)))] at e1
      have u1 : branchWeights r z 1 = 0 := by
        rw [e1] at hle
        nlinarith [(branchWeights_spec r z).1 1]
      obtain ⟨rfl, u2, w1, w0⟩ := heq (by rw [e1, u1]; ring)
      have e2 := congrArg (orient (Q (2 ^ n)) (Q 0)) he
      rw [orient_nodePoint, orient_nodePoint] at e2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, w0, w1, u1, u2,
        ← h2, zero_add, (orient_self (Q (2 ^ n)) (Q 0)).1, mul_zero, zero_mul,
        add_zero] at e2
      have hor' : orient (Q (2 ^ n)) (Q 0) (Q (2 ^ (n + 1))) ≠ 0 := by
        rw [orient_swap]
        exact neg_ne_zero.2 hor
      have u00 := mul_right_cancel₀ hor' e2
      refine (coverPoint_next_of_weights hmate r 2 ?_ u2 ?_).symm
      · exact u1
      have := (branchWeights_spec r z).2
      have := (branchWeights_spec (r.next σ hmate 2) z').2
      linarith
    -- the first part against the second
    have cross : ∀ {r r' : Branch m T q₀} {v v' : Fin 3 → ℕ} {z z' : idealTriangle},
        HalfNode σ hmate n (p.next σ hmate 1) r v → HalfNode σ hmate n (p.next σ hmate 2) r' v' →
        nodePoint Q v r z ≠ nodePoint Q (fun i => v' i + 2 ^ n) r' z' := by
      intro r r' v v' z z' hn hn' he
      obtain ⟨hle, -⟩ := HalfNode.separate hmate hQ1 hn z
      obtain ⟨c12, c20, cN⟩ := HalfNode.bounds hmate hn'
      have e1 := orient_nodePoint Q 0 (2 ^ n) (fun i => v' i + 2 ^ n) r' z'
      rw [← he] at e1
      have pos : ∀ j, 0 < v' j → 0 < s * orient (Q 0) (Q (2 ^ n)) (Q (v' j + 2 ^ n)) :=
        fun j hj => hQ _ _ _ hv (by omega) (by have := cN j; omega)
      obtain ⟨hu, hsum⟩ := branchWeights_spec r' z'
      have p0 := pos 0 (by omega)
      have p2 := pos 2 (by omega)
      have p1 : 0 ≤ s * orient (Q 0) (Q (2 ^ n)) (Q (v' 1 + 2 ^ n)) := by
        rcases Nat.eq_zero_or_pos (v' 1) with h0 | h0
        · rw [h0, zero_add, (orient_self _ _).2.1, mul_zero]
        · exact (pos 1 h0).le
      rw [e1] at hle
      have a0 := mul_nonneg (hu 0).1 p0.le
      have a1 := mul_nonneg (hu 1).1 p1
      have a2 := mul_nonneg (hu 2).1 p2.le
      have z0 := (mul_eq_zero.1 (show branchWeights r' z' 0 *
          (s * orient (Q 0) (Q (2 ^ n)) (Q (v' 0 + 2 ^ n))) = 0 by linarith)).resolve_right
        p0.ne'
      have z2 := (mul_eq_zero.1 (show branchWeights r' z' 2 *
          (s * orient (Q 0) (Q (2 ^ n)) (Q (v' 2 + 2 ^ n))) = 0 by linarith)).resolve_right
        p2.ne'
      linarith [(hu 1).2]
    rcases h with ⟨hq, hw⟩ | h | ⟨v, h, hw⟩ <;> rcases h' with ⟨hq', hw'⟩ | h' | ⟨v', h', hw'⟩
    · subst hq hq' hw hw'
      refine congrArg (coverPoint q') (Subtype.ext ?_)
      have e0 := congrArg (orient (Q 0) (Q (2 ^ n))) e
      have e2 := congrArg (orient (Q (2 ^ (n + 1))) (Q 0)) e
      rw [orient_nodePoint, orient_nodePoint] at e0 e2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        (orient_self (Q 0) (Q (2 ^ n))).1, (orient_self (Q 0) (Q (2 ^ n))).2.1, mul_zero,
        add_zero] at e0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        (orient_self (Q (2 ^ (n + 1))) (Q 0)).1, (orient_self (Q (2 ^ (n + 1))) (Q 0)).2.1,
        mul_zero, zero_add, orient_rotate (Q 0) (Q (2 ^ n)) (Q (2 ^ (n + 1))) |>.symm.trans
        (orient_rotate (Q (2 ^ n)) (Q (2 ^ (n + 1))) (Q 0)).symm |> Eq.symm] at e2
      have r0 := mul_right_cancel₀ hor e0
      have r2 := mul_right_cancel₀ hor e2
      have r1 : branchWeights q' y 1 = branchWeights q' y' 1 := by
        have := (branchWeights_spec q' y).2
        have := (branchWeights_spec q' y').2
        linarith
      simp only [branchWeights, add_zero] at r0 r1 r2
      exact fin3_ext_cyclic q'.side.2 r0 r1 r2
    · exact one hq hw h' e
    · subst hw'
      exact two hq hw h' e
    · exact (one hq' hw' h e.symm).symm
    · exact HalfNode.coverPoint_eq hQ1 h h' e
    · subst hw'
      exact absurd e (cross h h')
    · subst hw
      exact (two hq' hw' h e.symm).symm
    · subst hw
      exact absurd e.symm (cross h' h)
    · subst hw hw'
      exact HalfNode.coverPoint_eq hQ2 h h' e

/-- **The plane point determines the point over the surface.** -/
theorem PolyNode.coverPoint_eq {s : ℝ} {n : ℕ} {Q : ℕ → ℝ × ℝ}
    (hQ : ∀ i j k, i < j → j < k → k ≤ 2 ^ (n + 1) → k < i + 2 ^ (n + 1) →
      0 < s * orient (Q i) (Q j) (Q k))
    (hper : Q (2 ^ (n + 1)) = Q 0) {q q' : Branch m T q₀} {w w' : Fin 3 → ℕ}
    (h : PolyNode σ hmate n q w) (h' : PolyNode σ hmate n q' w') {y y' : idealTriangle}
    (e : nodePoint Q w q y = nodePoint Q w' q' y') : coverPoint q y = coverPoint q' y' := by
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
  have hv := Nat.two_pow_pos n
  have hQ1 : IsConvexWindow Q s (2 ^ n) := fun i j k a b c => hQ i j k a b (by omega) (by omega)
  have hQ2 : IsConvexWindow (fun j => Q (j + 2 ^ n)) s (2 ^ n) := fun i j k a b c =>
    hQ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have cross : ∀ {r r' : Branch m T q₀} {v v' : Fin 3 → ℕ} {z z' : idealTriangle},
      HalfNode σ hmate n (rootBranch m T q₀) r v →
      HalfNode σ hmate n ((rootBranch m T q₀).next σ hmate 0) r' v' →
      nodePoint Q v r z = nodePoint Q (fun i => v' i + 2 ^ n) r' z' →
        coverPoint r z = coverPoint r' z' := by
    intro r r' v v' z z' hn hn' he
    obtain ⟨hle, heq⟩ := HalfNode.separate hmate hQ1 hn z
    obtain ⟨hle', heq'⟩ := HalfNode.separate hmate hQ2 hn' z'
    have hnp : nodePoint (fun j => Q (j + 2 ^ n)) v' r' z' =
        nodePoint Q (fun i => v' i + 2 ^ n) r' z' := rfl
    simp only [zero_add, ← h2, hper, hnp, ← he, orient_swap (Q 0) (Q (2 ^ n)), mul_neg,
      neg_nonpos] at hle' heq'
    have hzero := le_antisymm hle hle'
    obtain ⟨e1, u2, w1, w0⟩ := heq hzero
    obtain ⟨e1', u2', w1', w0'⟩ := heq' (by linarith)
    subst e1 e1'
    obtain ⟨b12, b20, -⟩ := HalfNode.bounds hmate hn
    have hj := hQ 0 (v 2) (2 ^ n) (by omega) (by omega) (by omega) (by omega)
    have hor : orient (Q 0) (Q (v 2)) (Q (2 ^ n)) ≠ 0 := (mul_ne_zero_iff.1 hj.ne').2
    have e0 := congrArg (orient (Q 0) (Q (v 2))) he
    rw [orient_nodePoint, orient_nodePoint] at e0
    simp only [w0, w1, w0', w1', ← h2, hper, zero_add, u2, u2', (orient_self _ _).1, mul_zero,
      zero_mul, add_zero] at e0
    have u10 := mul_right_cancel₀ hor e0
    exact (coverPoint_next_of_weights hmate _ 0 u2 u2' u10.symm).symm
  rcases h with h | ⟨v, h, rfl⟩ <;> rcases h' with h' | ⟨v', h', rfl⟩
  · exact HalfNode.coverPoint_eq hmate hQ1 h h' e
  · exact cross h h' e
  · exact (cross h' h e.symm).symm
  · exact HalfNode.coverPoint_eq hmate hQ2 h h' e

/-- The plane point of a point of a polygon with vertices on the circle lies inside it. -/
theorem sq_add_sq_nodePoint_lt {Q : ℕ → ℝ × ℝ} {w : Fin 3 → ℕ}
    (hQ : ∀ i, (Q (w i)).1 ^ 2 + (Q (w i)).2 ^ 2 = 1)
    (hne : orient (Q (w 0)) (Q (w 1)) (Q (w 2)) ≠ 0) (p : Branch m T q₀) (y : idealTriangle) :
    (nodePoint Q w p y).1 ^ 2 + (nodePoint Q w p y).2 ^ 2 < 1 := by
  obtain ⟨hu, hsum⟩ := branchWeights_spec p y
  set u := branchWeights p y with hu'
  set A := Q (w 0)
  set B := Q (w 1)
  set C := Q (w 2)
  have hsq : ∀ {X Y : ℝ × ℝ}, X ≠ Y → 0 < (X.1 - Y.1) ^ 2 + (X.2 - Y.2) ^ 2 := fun h =>
    sq_add_sq_pos (v := _ - _) (sub_ne_zero.2 h)
  have hAB : A ≠ B := fun e => hne (by rw [e]; exact (orient_self _ _).2.2)
  have hAC : A ≠ C := fun e => hne (by rw [e]; exact (orient_self _ _).1)
  have hBC : B ≠ C := fun e => hne (by rw [e]; exact (orient_self _ _).2.1)
  have key : 1 - ((nodePoint Q w p y).1 ^ 2 + (nodePoint Q w p y).2 ^ 2) =
      u 0 * u 1 * ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) +
        u 0 * u 2 * ((A.1 - C.1) ^ 2 + (A.2 - C.2) ^ 2) +
        u 1 * u 2 * ((B.1 - C.1) ^ 2 + (B.2 - C.2) ^ 2) := by
    simp only [nodePoint, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, ← hu']
    have hA := hQ 0
    have hB := hQ 1
    have hC := hQ 2
    linear_combination (-1 - (u 0 + u 1 + u 2)) * hsum -
      (u 0 * (u 0 + u 1 + u 2)) * hA - (u 1 * (u 0 + u 1 + u 2)) * hB -
      (u 2 * (u 0 + u 1 + u 2)) * hC
  have h01 := mul_nonneg (mul_nonneg (hu 0).1 (hu 1).1) (hsq hAB).le
  have h02 := mul_nonneg (mul_nonneg (hu 0).1 (hu 2).1) (hsq hAC).le
  have h12 := mul_nonneg (mul_nonneg (hu 1).1 (hu 2).1) (hsq hBC).le
  rcases (hu 0).1.eq_or_lt with h0 | h0
  · have h1 : 0 < u 1 := by linarith [(hu 2).2]
    have h2 : 0 < u 2 := by linarith [(hu 1).2]
    nlinarith [mul_pos (mul_pos h1 h2) (hsq hBC)]
  · rcases (hu 1).1.eq_or_lt with h1 | h1
    · have h2 : 0 < u 2 := by linarith [(hu 0).2]
      nlinarith [mul_pos (mul_pos h0 h2) (hsq hAC)]
    · nlinarith [mul_pos (mul_pos h0 h1) (hsq hAB)]

end FockGoncharov
