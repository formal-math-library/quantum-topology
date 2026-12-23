/-
The shadow of a tight polygon can be drawn as a diagram of segments.
-/
import Canon.Lemmas.FloerLinks.Picture.Approximation
import Canon.Lemmas.FloerLinks.Picture.Drawing

/-!
# Tight polygons are drawable

The shadow of a tight polygon has exactly the double points of the shadow of the curves, each
inside two edges.  The quadrilateral of two crossing edges is small, so an edge through it starts
or ends near the double point, and as it moves on in the direction of one of the two crossing edges
it leaves the quadrilateral at the common end.

## Main definitions and results

* `FloerLinks.Picture.toPlane`: the plane as pairs of reals.
* `FloerLinks.Picture.angleOf`: the parameter of a position on the polygons.
* `FloerLinks.Picture.IsTight.isDrawable`: tight polygons are drawable.
-/

open Set

open Diagram (SameParam vertProj polygonPoint polygonShadow polygonTurn polygonLoop polygonAngle)

noncomputable section

namespace FloerLinks.Picture

/-- The plane as pairs of reals. -/
def toPlane : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0, x 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A point of the plane is determined by its pair of coordinates. -/
theorem toPlane_injective : Function.Injective toPlane := fun x y h => by
  ext a
  fin_cases a
  · exact (Prod.ext_iff.1 h).1
  · exact (Prod.ext_iff.1 h).2

variable {k N : ℕ}

/-- The parameter of a position on polygons with `N + 1` edges each. -/
def angleOf (p : (Σ _j : Fin k, Fin (N + 1)) × ℝ) : ℝ := polygonAngle N ((p.1.2 : ℕ) + p.2)

/-- The parameter of a position, from that of the start of its edge. -/
theorem angleOf_eq (e : Σ _j : Fin k, Fin (N + 1)) (s : ℝ) :
    angleOf (e, s) = polygonAngle N (e.2 : ℕ) + step N * s := by
  simp only [angleOf, polygonAngle, step]
  ring

/-- The position on the next edge, in terms of the edge before it. -/
theorem exists_angleOf_next (e : Σ _j : Fin k, Fin (N + 1)) (s : ℝ) :
    ∃ z : ℤ, angleOf (nextEdge (m := fun _ => N) e, s) =
      angleOf (e, 1 + s) + z * (2 * Real.pi) := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (((e.2 + 1 : Fin (N + 1)) : ℕ) : ℤ) =
      ((e.2 : ℕ) : ℤ) + 1 + q * ((N : ℤ) + 1) := by
    rcases eq_or_ne e.2 (Fin.last N) with h | h
    · exact ⟨-1, by simp [h]⟩
    · exact ⟨0, by rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h)]; push_cast; ring⟩
  refine ⟨q, ?_⟩
  have hq' : (((e.2 + 1 : Fin (N + 1)) : ℕ) : ℝ) =
      ((e.2 : ℕ) : ℝ) + 1 + (q : ℝ) * ((N : ℝ) + 1) := by
    exact_mod_cast hq
  unfold angleOf nextEdge
  rw [← Diagram.polygonAngle_add_int_mul]
  congr 1
  show (((e.2 + 1 : Fin (N + 1)) : ℕ) : ℝ) + s = _
  linarith

/-- Two positions with the same parameter up to periods are equal. -/
theorem eq_of_sameParam {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (h : SameParam p.1.1 q.1.1 (angleOf p) (angleOf q)) : p = q := by
  have h' := (Diagram.sameParam_polygonAngle_iff (m := fun _ : Fin k => N)
    (s := (p.1.2 : ℕ) + p.2) (t := (q.1.2 : ℕ) + q.2)).1 h
  have e1 := Diagram.polygonPosition_polygonPlace (m := fun _ : Fin k => N) (p := p) hp
  have e2 := Diagram.polygonPosition_polygonPlace (m := fun _ : Fin k => N) (p := q) hq
  exact e1.symm.trans (h'.trans e2)

/-- Between the two ends of an edge lie only positions of this edge. -/
theorem eq_of_mem_edge {e f : Σ _j : Fin k, Fin (N + 1)} {σ s : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : SameParam e.1 f.1 (angleOf (e, s)) (angleOf (f, σ))) :
    f = e ∧ σ ∈ Ioo (0 : ℝ) 1 := by
  rcases hσ.2.lt_or_eq with hlt | rfl
  · have he := eq_of_sameParam (p := (e, s)) (q := (f, σ)) ⟨hs.1.le, hs.2⟩ ⟨hσ.1, hlt⟩ h
    simp only [Prod.mk.injEq] at he
    exact ⟨he.1.symm, he.2 ▸ hs⟩
  · obtain ⟨z, hz⟩ := exists_angleOf_next f 0
    rw [add_zero] at hz
    obtain ⟨e1, l, hl⟩ := h
    have he := eq_of_sameParam (p := (e, s)) (q := (nextEdge (m := fun _ => N) f, 0))
      ⟨hs.1.le, hs.2⟩ ⟨le_rfl, one_pos⟩ ⟨e1, l - z, by push_cast; linarith⟩
    exact absurd (congrArg Prod.snd he) hs.1.ne'

variable {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
  {v : Fin k → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)} {m M δ ε ρ c : ℝ}

/-- A position is the point of the polygon at its parameter. -/
theorem polygonPoint_eq_polygonLoop (e : Σ _j : Fin k, Fin (N + 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    polygonPoint (m := fun _ => N) v (e, s) = polygonLoop (v e.1) (angleOf (e, s)) := by
  have he : Diagram.polygonEdgeAt N ((e.2 : ℕ) : ℝ) = e.2 := by
    simpa using Diagram.polygonEdgeAt_natCast_add e.2 (s := 0) ⟨le_rfl, one_pos⟩
  rw [angleOf, Diagram.polygonLoop_polygonAngle,
    Diagram.polygonRun_of_floor_le (v e.1) ((e.2 : ℕ) : ℝ) (by simpa using hs.1)
      (by simpa using hs.2), he, Int.floor_natCast]
  simp only [polygonPoint, Knot.polygonPath, Int.cast_natCast, add_sub_cancel_left]

/-- The shadow of a position in terms of the shadows of the polygons. -/
theorem polygonShadow_polygonPoint (e : Σ _j : Fin k, Fin (N + 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    polygonShadow (polygonPoint (m := fun _ => N) v (e, s)) =
      toPlane (polygonShadows v e.1 (angleOf (e, s))) := by
  rw [polygonPoint_eq_polygonLoop e hs]
  rfl

/-- The start of the shadow of an edge. -/
theorem shadowStart_eq (e : Σ _j : Fin k, Fin (N + 1)) :
    shadowStart (m := fun _ => N) v e = toPlane (polygonShadows v e.1 (angleOf (e, 0))) := by
  rw [← polygonShadow_polygonPoint e ⟨le_rfl, zero_le_one⟩, shadow_polygonPoint,
    AffineMap.lineMap_apply_zero]

/-- The end of the shadow of an edge. -/
theorem shadowStart_next_eq (e : Σ _j : Fin k, Fin (N + 1)) :
    shadowStart (m := fun _ => N) v (nextEdge e) = toPlane (polygonShadows v e.1 (angleOf (e, 1)))
        := by
  rw [← polygonShadow_polygonPoint e ⟨zero_le_one, le_rfl⟩, shadow_polygonPoint,
    AffineMap.lineMap_apply_one]

/-- The vector of the shadow of an edge. -/
def edgeVector (v : Fin k → Fin (N + 1) → EuclideanSpace ℝ (Fin 3))
    (e : Σ _j : Fin k, Fin (N + 1)) : EuclideanSpace ℝ (Fin 2) :=
  polygonShadows v e.1 (angleOf (e, 1)) -
    polygonShadows v e.1 (angleOf (e, 0))

/-- The shadow moves along the edge by multiples of its vector. -/
theorem shadow_angleOf (e : Σ _j : Fin k, Fin (N + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    polygonShadows v e.1 (angleOf (e, s)) = polygonShadows v e.1 (angleOf (e, 0)) + s • edgeVector
        v e := by
  apply toPlane_injective
  rw [← polygonShadow_polygonPoint e hs, shadow_polygonPoint, map_add, map_smul, edgeVector,
    map_sub, ← shadowStart_eq, ← shadowStart_next_eq, AffineMap.lineMap_apply_module',
    add_comm]

namespace IsTight

variable (T : IsTight γ v m M δ ε ρ c)

include T

/-- An overlap of two positions is a double point of the shadows of the curves. -/
theorem isDoublePair_of_overlap {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ}
    (h : IsOverlap (m := fun _ => N) v p q) :
    IsDoublePair (shadowCurves γ) p.1.1 q.1.1 (angleOf p) (angleOf q) := by
  obtain ⟨hp, hq, hne, heq⟩ := h
  refine T.isDoublePair_of_eq (toPlane_injective ?_) fun hs => hne (eq_of_sameParam hp hq hs)
  exact (polygonShadow_polygonPoint p.1 ⟨hp.1, hp.2.le⟩).symm.trans
    (heq.trans (polygonShadow_polygonPoint q.1 ⟨hq.1, hq.2.le⟩))

/-- An overlap is inside an edge. -/
theorem pos_of_overlap {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ}
    (h : IsOverlap (m := fun _ => N) v p q) : 0 < p.2 := by
  refine lt_of_le_of_ne h.1.1 fun e => ?_
  refine T.free _ _ _ _ (T.isDoublePair_of_overlap h) (p.1.2 : ℕ) ?_
  simp only [angleOf, ← e, add_zero, Int.cast_natCast]

/-- The ends of an edge with a double point lie within a step of it. -/
theorem abs_end_sub_le (e : Σ _j : Fin k, Fin (N + 1)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : |angleOf (e, t) - angleOf (e, s)| ≤ ρ := by
  rw [angleOf_eq, angleOf_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (step_pos N)]
  refine le_trans ?_ T.step_le
  exact mul_le_of_le_one_right (step_pos N).le
    (abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)

/-- The vector of an edge is close to a step in the direction of the curve on it. -/
theorem edgeVector_near (e : Σ _j : Fin k, Fin (N + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖edgeVector v e - step N • deriv (shadowCurves γ e.1) (angleOf (e, s))‖ ≤ ε * step N := by
  have h := (T.fine e.1).secant (angleOf (e, s)) (angleOf (e, 0)) (angleOf (e, 1))
    (T.abs_end_sub_le e hs ⟨le_rfl, zero_le_one⟩) (T.abs_end_sub_le e hs ⟨zero_le_one, le_rfl⟩)
  have he : angleOf (e, 1) - angleOf (e, 0) = step N := by
    rw [angleOf_eq, angleOf_eq]
    ring
  rwa [he, abs_of_pos (step_pos N)] at h

/-- The vectors of two crossing edges are uniformly independent. -/
theorem frame_edges {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ}
    (h : IsOverlap (m := fun _ => N) v p q) (σ τ : ℝ) :
    (m - ε) * step N * (|σ| + |τ|) ≤ ‖σ • edgeVector v p.1 + τ • edgeVector v q.1‖ := by
  have hd := T.isDoublePair_of_overlap h
  have h1 := T.bounds.frame _ _ _ _ hd (σ * step N) (τ * step N)
  rw [mul_smul, mul_smul, abs_mul, abs_mul, abs_of_pos (step_pos N)] at h1
  have hp := T.edgeVector_near p.1 ⟨h.1.1, h.1.2.le⟩
  have hq := T.edgeVector_near q.1 ⟨h.2.1.1, h.2.1.2.le⟩
  set A := step N • deriv (shadowCurves γ p.1.1) (angleOf p)
  set B := step N • deriv (shadowCurves γ q.1.1) (angleOf q)
  have h2 : ‖(σ • A + τ • B) - (σ • edgeVector v p.1 + τ • edgeVector v q.1)‖ ≤
      (|σ| + |τ|) * (ε * step N) := by
    rw [show (σ • A + τ • B) - (σ • edgeVector v p.1 + τ • edgeVector v q.1) =
      σ • (A - edgeVector v p.1) + τ • (B - edgeVector v q.1) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev A, norm_sub_rev B,
      add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
  linarith [norm_le_insert' (σ • A + τ • B) (σ • edgeVector v p.1 + τ • edgeVector v q.1)]

/-- Crossing edges have different directions. -/
theorem turn_ne_zero {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ}
    (h : IsOverlap (m := fun _ => N) v p q) : polygonTurn (m := fun _ => N) v p.1 q.1 ≠ 0 := by
  intro ht
  have hpos : 0 < (m - ε) * step N :=
    mul_pos (by linarith [T.eps_le, T.eps_pos]) (step_pos N)
  have key : ∀ σ τ : ℝ, σ • edgeVector v p.1 + τ • edgeVector v q.1 = 0 → σ = 0 ∧ τ = 0 := by
    intro σ τ hz
    have h1 := T.frame_edges h σ τ
    rw [hz, norm_zero] at h1
    have h2 : |σ| + |τ| ≤ 0 := nonpos_of_mul_nonpos_right h1 hpos
    constructor <;> exact abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg σ, abs_nonneg τ])
      (abs_nonneg _))
  have ec : ∀ e : Σ _j : Fin k, Fin (N + 1), toPlane (edgeVector v e) =
      shadowStart (m := fun _ => N) v (nextEdge e) - shadowStart (m := fun _ => N) v e := fun e =>
    by rw [edgeVector, map_sub, ← shadowStart_eq, ← shadowStart_next_eq]
  set a := edgeVector v p.1
  set b := edgeVector v q.1
  have hdet : a 0 * b 1 - a 1 * b 0 = 0 := by
    have ea := ec p.1
    have eb := ec q.1
    simp only [shadowStart, nextEdge, polygonShadow, Prod.mk_sub_mk] at ea eb
    obtain ⟨ea0, ea1⟩ := Prod.ext_iff.1 ea
    obtain ⟨eb0, eb1⟩ := Prod.ext_iff.1 eb
    change a 0 = _ at ea0
    change a 1 = _ at ea1
    change b 0 = _ at eb0
    change b 1 = _ at eb1
    rw [ea0, ea1, eb0, eb1]
    exact ht
  have hv : ∀ c : Fin 2, b c • a + (-a c) • b = 0 := by
    intro c
    ext x
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    fin_cases c <;> fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have ha : a = 0 := by
    ext c
    simpa using (key _ _ (hv c)).2
  have h1 := (key 1 0 (by rw [zero_smul, add_zero, ha, smul_zero])).1
  exact one_ne_zero h1

/-- The ends of crossing edges are near the double point. -/
theorem norm_end_sub_le {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ}
    (h : IsOverlap (m := fun _ => N) v p q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖polygonShadows v p.1.1 (angleOf (p.1, t)) - shadowCurves γ p.1.1 (angleOf p)‖ ≤ (M + ε) *
        step N := by
  have hd := T.isDoublePair_of_overlap h
  have h1 := (T.fine p.1.1).secant (angleOf p) (angleOf p) (angleOf (p.1, t))
    (by simpa using (step_pos N).le.trans T.step_le)
    (T.abs_end_sub_le p.1 ⟨h.1.1, h.1.2.le⟩ ht)
  rw [T.shadow_eq_of_double hd] at h1
  set u := angleOf (p.1, t) - angleOf p
  set w := polygonShadows v p.1.1 (angleOf (p.1, t)) - shadowCurves γ p.1.1 (angleOf p)
  have h2 : ‖u • deriv (shadowCurves γ p.1.1) (angleOf p)‖ ≤ |u| * M := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (T.bounds.speed _ _).2 (abs_nonneg _)
  have h3 : |u| ≤ step N := by
    show |angleOf (p.1, t) - angleOf (p.1, p.2)| ≤ step N
    rw [angleOf_eq, angleOf_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_pos (step_pos N)]
    exact mul_le_of_le_one_right (step_pos N).le
      (abs_le.2 ⟨by linarith [h.1.2, ht.1], by linarith [h.1.1, ht.2]⟩)
  have h4 := norm_le_insert' w (u • deriv (shadowCurves γ p.1.1) (angleOf p))
  nlinarith [mul_le_mul_of_nonneg_right h3 (add_nonneg T.speed_nonneg T.eps_pos.le)]

/-- The quadrilateral of two crossing edges is near the double point. -/
theorem crossingHull_subset_ball {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ}
    (h : IsOverlap (m := fun _ => N) v p q) :
    crossingHull (m := fun _ => N) v p.1 q.1 ⊆
      toPlane '' Metric.closedBall (shadowCurves γ p.1.1 (angleOf p)) ((M + ε) * step N) := by
  refine convexHull_min ?_ ((convex_closedBall _ _).linear_image toPlane)
  have hd := T.isDoublePair_of_overlap h
  have hend : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      toPlane (polygonShadows v p.1.1 (angleOf (p.1, t))) ∈ toPlane ''
          Metric.closedBall (shadowCurves γ p.1.1 (angleOf p)) ((M + ε) * step N) ∧
      toPlane (polygonShadows v q.1.1 (angleOf (q.1, t))) ∈ toPlane ''
          Metric.closedBall (shadowCurves γ p.1.1 (angleOf p)) ((M + ε) * step N) := fun ht =>
    ⟨mem_image_of_mem _ (mem_closedBall_iff_norm.2 (T.norm_end_sub_le h ht)),
      mem_image_of_mem _ (mem_closedBall_iff_norm.2 (by
        rw [show shadowCurves γ p.1.1 (angleOf p) = shadowCurves γ q.1.1 (angleOf q) from hd.1]
        exact T.norm_end_sub_le h.symm ht))⟩
  rintro x (rfl | rfl | rfl | rfl)
  · rw [shadowStart_eq]; exact (hend ⟨le_rfl, zero_le_one⟩).1
  · rw [shadowStart_next_eq]; exact (hend ⟨zero_le_one, le_rfl⟩).1
  · rw [shadowStart_eq]; exact (hend ⟨le_rfl, zero_le_one⟩).2
  · rw [shadowStart_next_eq]; exact (hend ⟨zero_le_one, le_rfl⟩).2

/-- The quadrilateral of two crossing edges does not go beyond the ends of the first in its
direction. -/
theorem crossingHull_subset_strip {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ}
    (h : IsOverlap (m := fun _ => N) v p q) :
    crossingHull (m := fun _ => N) v p.1 q.1 ⊆ {x | ∃ α β : ℝ, -p.2 ≤ α ∧ α ≤ 1 - p.2 ∧
      x = toPlane (shadowCurves γ p.1.1 (angleOf p) + α • edgeVector v p.1 +
        β • edgeVector v q.1)} := by
  have hd := T.isDoublePair_of_overlap h
  set X := shadowCurves γ p.1.1 (angleOf p) with hX
  have hp : polygonShadows v p.1.1 (angleOf (p.1, 0)) = X - p.2 • edgeVector v p.1 := by
    rw [hX, ← T.shadow_eq_of_double hd, shadow_angleOf p.1 ⟨h.1.1, h.1.2.le⟩]
    abel
  have hq : polygonShadows v q.1.1 (angleOf (q.1, 0)) = X - q.2 • edgeVector v q.1 := by
    rw [hX, hd.1, ← T.shadow_eq_of_double hd.symm, shadow_angleOf q.1 ⟨h.2.1.1, h.2.1.2.le⟩]
    abel
  refine convexHull_min ?_ ?_
  · rintro x (rfl | rfl | rfl | rfl)
    · refine ⟨-p.2, 0, le_rfl, by linarith, ?_⟩
      rw [shadowStart_eq, hp, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
    · refine ⟨1 - p.2, 0, by linarith, le_rfl, ?_⟩
      rw [shadowStart_next_eq, shadow_angleOf p.1 ⟨zero_le_one, le_rfl⟩, hp]
      congr 1
      module
    · refine ⟨0, -q.2, by linarith [h.1.1], by linarith [h.1.2], ?_⟩
      rw [shadowStart_eq, hq, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
    · refine ⟨0, 1 - q.2, by linarith [h.1.1], by linarith [h.1.2], ?_⟩
      rw [shadowStart_next_eq, shadow_angleOf q.1 ⟨zero_le_one, le_rfl⟩, hq]
      congr 1
      module
  · rintro x ⟨α, β, h1, h2, rfl⟩ y ⟨α', β', h1', h2', rfl⟩ a b ha hb hab
    refine ⟨a * α + b * α', a * β + b * β', ?_, ?_, ?_⟩
    · calc -p.2 = a * -p.2 + b * -p.2 := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h1' hb)
    · calc a * α + b * α' ≤ a * (1 - p.2) + b * (1 - p.2) :=
            add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h2' hb)
        _ = 1 - p.2 := by rw [← add_mul, hab, one_mul]
    · rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      obtain rfl : b = 1 - a := by linarith
      module

/-- An edge that comes to the quadrilateral of two crossing edges along the first of them meets
it in a common end. -/
theorem end_of_near {p q : (Σ _j : Fin k, Fin (N + 1)) × ℝ}
    (h : IsOverlap (m := fun _ => N) v p q) {f : Σ _j : Fin k, Fin (N + 1)} {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hf : f ≠ p.1) (hcomp : f.1 = p.1.1) {z : ℤ}
    (hnear : |angleOf (f, σ) + z * (2 * Real.pi) - angleOf p| < ρ)
    (hmem : toPlane (polygonShadows v f.1 (angleOf (f, σ))) ∈ crossingHull (m := fun _ => N) v p.1
        q.1) :
    (σ = 0 ∨ σ = 1) ∧
        (polygonShadows v f.1 (angleOf (f, σ)) = polygonShadows v p.1.1 (angleOf (p.1, 0)) ∨
      polygonShadows v f.1 (angleOf (f, σ)) = polygonShadows v p.1.1 (angleOf (p.1, 1))) := by
  obtain ⟨α, β, hα0, hα1, hy⟩ := T.crossingHull_subset_strip h hmem
  have hy' := toPlane_injective hy
  set φ := angleOf (f, σ) + z * (2 * Real.pi) with hφ
  have hd := T.isDoublePair_of_overlap h
  set X := shadowCurves γ p.1.1 (angleOf p) with hX
  have hQφ : polygonShadows v p.1.1 φ = X + α • edgeVector v p.1 + β • edgeVector v q.1 := by
    rw [hφ, (periodic_shadow p.1.1).int_mul z _, ← hcomp]
    rw [hcomp] at hy' ⊢
    exact hy'
  -- the position on the scale of the edge
  set μ := (φ - angleOf (p.1, 0)) / step N with hμ
  have hφμ : φ = angleOf (p.1, μ) := by
    rw [angleOf_eq, hμ, angleOf_eq, mul_div_cancel₀ _ (step_pos N).ne']
    ring
  have hout : μ ≤ 0 ∨ 1 ≤ μ := by
    by_contra hcon
    push Not at hcon
    exact hf (eq_of_mem_edge hσ hcon ⟨hcomp.symm, z, by rw [← hφμ, hφ]; ring⟩).1
  have hQend : ∀ t ∈ Icc (0 : ℝ) 1,
      polygonShadows v p.1.1 (angleOf (p.1, t)) = X + (t - p.2) • edgeVector v p.1 := by
    intro t ht
    rw [hX, ← T.shadow_eq_of_double hd, shadow_angleOf p.1 ht,
      shadow_angleOf p.1 ⟨h.1.1, h.1.2.le⟩, sub_smul]
    abel
  -- moving on from an end along the edge leaves the strip
  have key : ∀ t ∈ Icc (0 : ℝ) 1, |μ - t| ≤ |μ - p.2 - α| → μ = t := by
    intro t ht habs
    have h1 := (T.fine p.1.1).secant (angleOf p) (angleOf (p.1, t)) φ
      (T.abs_end_sub_le p.1 ⟨h.1.1, h.1.2.le⟩ ht) hnear.le
    have e1 : φ - angleOf (p.1, t) = step N * (μ - t) := by
      rw [hφμ, angleOf_eq, angleOf_eq]
      ring
    rw [hQφ, hQend t ht, e1, abs_mul, abs_of_pos (step_pos N)] at h1
    have h2 := T.edgeVector_near p.1 ⟨h.1.1, h.1.2.le⟩
    set E := edgeVector v p.1 with hE
    set F := edgeVector v q.1 with hF
    set A := deriv (shadowCurves γ p.1.1) (angleOf p)
    have e2 : (α - (μ - p.2)) • E + β • F =
        (X + α • E + β • F - (X + (t - p.2) • E) - (step N * (μ - t)) • A) -
          (μ - t) • (E - step N • A) := by module
    have h3 : ‖(α - (μ - p.2)) • E + β • F‖ ≤ 2 * ε * step N * |μ - t| := by
      rw [e2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h2' : ‖E - step N • A‖ ≤ ε * step N := h2
      nlinarith [mul_le_mul_of_nonneg_left h2' (abs_nonneg (μ - t))]
    have h4 := (T.frame_edges h (α - (μ - p.2)) β).trans h3
    rw [abs_sub_comm α] at h4
    by_contra hne
    have hpos : 0 < |μ - t| := abs_pos.2 (sub_ne_zero.2 hne)
    have hgap : 0 < (m - 3 * ε) * step N :=
      mul_pos (by linarith [T.eps_le, T.eps_pos]) (step_pos N)
    nlinarith [mul_le_mul_of_nonneg_left habs
      (mul_nonneg (by linarith [T.eps_le, T.eps_pos] : 0 ≤ m - ε) (step_pos N).le),
      mul_nonneg (mul_nonneg (by linarith [T.eps_le, T.eps_pos] : 0 ≤ m - ε) (step_pos N).le)
        (abs_nonneg β), mul_pos hgap hpos]
  have hμ' : μ = 0 ∨ μ = 1 := by
    rcases hout with hμ0 | hμ1
    · exact Or.inl (key 0 ⟨le_rfl, zero_le_one⟩ (by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith))
    · exact Or.inr (key 1 ⟨zero_le_one, le_rfl⟩ (by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith))
  refine ⟨?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hμI : μ ∈ Icc (0 : ℝ) 1 := by rcases hμ' with e | e <;> simp [e]
    obtain ⟨-, hm⟩ := eq_of_mem_edge hμI
      ⟨lt_of_le_of_ne hσ.1 (Ne.symm hcon.1), lt_of_le_of_ne hσ.2 hcon.2⟩
      (e := f) (f := p.1) ⟨hcomp, -z, by rw [← hφμ, hφ]; push_cast; ring⟩
    rcases hμ' with e | e <;> simp [e] at hm
  · have e : polygonShadows v f.1 (angleOf (f, σ)) = polygonShadows v p.1.1 φ := by
      rw [hφ, (periodic_shadow p.1.1).int_mul z _, hcomp]
    rw [e, hφμ]
    rcases hμ' with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Tight polygons are drawable.** -/
theorem isDrawable : IsDrawable (m := fun _ : Fin k => N) v := by
  have hstep := T.step_lt
  have hc2 : 4 * ((M + ε) * step N) < c := by
    nlinarith [T.gap_small, T.eps_pos, T.speed_nonneg, step_pos N]
  have hnn := mul_nonneg (add_nonneg T.speed_nonneg T.eps_pos.le) (step_pos N).le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq heq
    by_contra hne
    have h : IsOverlap (m := fun _ => N) v p q := ⟨hp.2, hq.2, hne, congrArg _ heq⟩
    have hd := T.isDoublePair_of_overlap h
    refine hne (eq_of_sameParam hp.2 hq.2 (T.inj _ _ _ _ ?_))
    rw [← T.exact_of_double _ _ _ _ hd, ← T.exact_of_double _ _ _ _ hd.symm,
      ← polygonPoint_eq_polygonLoop p.1 ⟨hp.2.1, hp.2.2.le⟩,
      ← polygonPoint_eq_polygonLoop q.1 ⟨hq.2.1, hq.2.2.le⟩]
    exact heq
  · intro p hp q hq hne heq
    have h : IsOverlap (m := fun _ => N) v p q := ⟨hp.2, hq.2, hne, heq⟩
    exact ⟨T.pos_of_overlap h, T.turn_ne_zero h⟩
  · intro p q p' q' h h' he
    have hd := T.isDoublePair_of_overlap h
    have hd' := T.isDoublePair_of_overlap h'
    have hs : angleOf p = angleOf p' := by
      refine T.bounds.gap _ _ _ _ _ _ _ _ hd hd' ?_
      have : |angleOf (p.1, p.2) - angleOf (p.1, p'.2)| ≤ step N := by
        rw [angleOf_eq, angleOf_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
          abs_of_pos (step_pos N)]
        exact mul_le_of_le_one_right (step_pos N).le
          (abs_le.2 ⟨by linarith [h.1.1, h'.1.2], by linarith [h.1.2, h'.1.1]⟩)
      rw [show p' = (p.1, p'.2) from Prod.ext he.symm rfl]
      linarith [step_pos N]
    have hp : p = p' := eq_of_sameParam h.1 h'.1 ⟨by rw [he], 0, by simp [hs]⟩
    subst hp
    exact ⟨rfl, eq_of_sameParam h.2.1 h'.2.1 (T.gen.partner_unique hd hd')⟩
  · intro p q p' q' h h' he
    have hd := T.isDoublePair_of_overlap h
    obtain ⟨z, hz⟩ := exists_angleOf_next p.1 p'.2
    rw [← he] at hz
    have hd' := (T.isDoublePair_of_overlap h').add_periods T.gen (-z) 0
    have hp' : angleOf p' + ((-z : ℤ) : ℝ) * (2 * Real.pi) = angleOf (p.1, 1 + p'.2) := by
      rw [show angleOf p' = angleOf (p'.1, p'.2) from rfl, hz]
      push_cast
      ring
    rw [hp'] at hd'
    have heq := T.bounds.gap _ _ _ _ _ _ _ _ hd hd' (by
      rw [show angleOf p = angleOf (p.1, p.2) from rfl, angleOf_eq, angleOf_eq, abs_sub_comm,
        abs_lt]
      constructor <;> nlinarith [h.1.1, h.1.2, h'.1.1, h'.1.2, step_pos N])
    rw [show angleOf p = angleOf (p.1, p.2) from rfl, angleOf_eq, angleOf_eq, add_right_inj,
      mul_right_inj' (step_pos N).ne'] at heq
    linarith [h.1.2, h'.1.1]
  · intro p q h f hfp hfq x hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [segment_eq_image_lineMap] at hx2
    obtain ⟨σ, hσ, rfl⟩ := hx2
    rw [← shadow_polygonPoint, polygonShadow_polygonPoint f hσ] at hx1 ⊢
    obtain ⟨y, hy, hye⟩ := T.crossingHull_subset_ball h hx1
    obtain rfl := toPlane_injective hye
    rw [mem_closedBall_iff_norm, norm_sub_rev] at hy
    have hd := T.isDoublePair_of_overlap h
    have hlt : ‖shadowCurves γ p.1.1 (angleOf p) - shadowCurves γ f.1 (angleOf (f, σ))‖ < c := by
      have h2 := T.norm_sub_le_two_mul p.1.1 f.1 (angleOf p) (angleOf (f, σ))
      rw [T.shadow_eq_of_double hd] at h2
      linarith
    have hρδ : ρ ≤ δ := by linarith [T.rho_le, step_pos N, T.step_le]
    rw [shadowStart_eq p.1, shadowStart_next_eq p.1, shadowStart_eq q.1, shadowStart_next_eq q.1,
      shadowStart_eq f, shadowStart_next_eq f]
    rcases hd.near T.gen T.bounds hρδ T.close_imp hlt with ⟨e, z, hz⟩ | ⟨e, z, hz⟩
    · obtain ⟨hσ', hQ⟩ := T.end_of_near h hσ hfp e hz hx1
      refine ⟨?_, ?_⟩
      · rcases hQ with hQ | hQ <;> simp [hQ]
      · rcases hσ' with rfl | rfl <;> simp
    · obtain ⟨hσ', hQ⟩ := T.end_of_near h.symm hσ hfq e hz (by
        refine convexHull_mono (fun w hw => ?_) hx1
        simp only [mem_insert_iff, mem_singleton_iff] at hw ⊢
        tauto)
      refine ⟨?_, ?_⟩
      · rcases hQ with hQ | hQ <;> simp [hQ]
      · rcases hσ' with rfl | rfl <;> simp
  · intro p q p' q' h h' hne hne'
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := T.crossingHull_subset_ball h hx
    obtain ⟨y', hy', hye⟩ := T.crossingHull_subset_ball h' hx'
    obtain rfl := toPlane_injective hye
    rw [mem_closedBall_iff_norm] at hy hy'
    have hd := T.isDoublePair_of_overlap h
    have hlt : ‖shadowCurves γ p.1.1 (angleOf p) - shadowCurves γ p'.1.1 (angleOf p')‖ < c := by
      have := norm_sub_le_norm_sub_add_norm_sub (shadowCurves γ p.1.1 (angleOf p)) y'
        (shadowCurves γ p'.1.1 (angleOf p'))
      rw [norm_sub_rev (shadowCurves γ p.1.1 (angleOf p)) y'] at this
      linarith
    have hρδ : ρ ≤ δ := by linarith [T.rho_le, step_pos N, T.step_le]
    have hd' := T.isDoublePair_of_overlap h'
    rcases hd.near T.gen T.bounds hρδ T.close_imp hlt with ⟨e, z, hz⟩ | ⟨e, z, hz⟩
    · have := T.bounds.gap _ _ _ _ _ _ _ _ (hd'.add_periods T.gen z 0) hd (hz.trans_le hρδ)
      exact hne (congrArg Prod.fst
        (eq_of_sameParam h'.1 h.1 ⟨e, -z, by push_cast; linarith⟩))
    · have := T.bounds.gap _ _ _ _ _ _ _ _ (hd'.add_periods T.gen z 0) hd.symm (hz.trans_le hρδ)
      exact hne' (congrArg Prod.fst
        (eq_of_sameParam h'.1 h.2.1 ⟨e, -z, by push_cast; linarith⟩))

end IsTight

end FloerLinks.Picture
