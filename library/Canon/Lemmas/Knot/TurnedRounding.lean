/-
A rounding of a polygon turned inside the unit cylinder.
-/
import Canon.Lemmas.Diagram.PolygonMarking
import Canon.Lemmas.Khovanov.Mutation.TurnedPair
import Canon.Lemmas.Knot.CylinderTurnMutation

/-!
# Turning a rounded polygon inside the unit cylinder

The time of a closed polygon is cut into windows, one about each vertex and of half a unit to
either side.  If the vertices of a second polygon are, in another order, those of the first, the
inner ones turned, and the order keeps neighbours, then every rounding of the first polygon gives
one of the second: on the window of a vertex it is the window of the old vertex, turned if the
vertex is inner.  If no window crosses the wall the two smooth knots differ by a cylinder turn.

## Main definitions and results

* `Diagram.TurnsTo a v w inn π`: the second polygon is the first with the inner vertices turned.
* `Diagram.HasSides inn L`: the windows of `L` are inside or outside the cylinder.
* `Diagram.TurnsTo.exists_isRounding`: the turned rounding.
-/

open Set Filter Knot Knot.Link
open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

variable {m : ℕ}

/-- The half turn for the inner side, the identity for the outer one. -/
def sideMap (a : Fin 3) (b : Bool) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  if b then axisTurn a else ContinuousLinearEquiv.refl ℝ _

/-- The turn of a side keeps the distance from the vertical axis. -/
theorem norm_vertProj_sideMap (a : Fin 3) (b : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖vertProj (sideMap a b x)‖ = ‖vertProj x‖ := by
  cases b
  · rfl
  · exact norm_vertProj_axisTurn a x

/-- The turn of a side carries the fibres of the projection to fibres. -/
theorem vertProj_sideMap_inj (a : Fin 3) (b : Bool) {x y : EuclideanSpace ℝ (Fin 3)}
    (h : vertProj (sideMap a b x) = vertProj (sideMap a b y)) : vertProj x = vertProj y := by
  have hp : ∀ p : EuclideanSpace ℝ (Fin 3), vertProj p 0 = p 0 ∧ vertProj p 1 = p 1 := fun p => by
    simp [vertProj]
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h
  simp only [hp] at h0 h1
  cases b
  · exact h
  · simp only [sideMap, if_true, axisTurn_apply] at h0 h1
    ext j
    fin_cases j <;> simp only [vertProj]
    · fin_cases a <;> simp_all
    · fin_cases a <;> simp_all

/-- The vertices of `w` are those of `v` in the order `π`, the inner ones turned, and the order
keeps the neighbours of every vertex and the places where the side changes. -/
structure TurnsTo (a : Fin 3) (v w : Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (inn : Fin (m + 1) → Bool) (π : Fin (m + 1) ≃ Fin (m + 1)) : Prop where
  /-- The vertex. -/
  at_vertex : ∀ j, w j = sideMap a (inn (π j)) (v (π j))
  /-- The next vertex. -/
  at_next : ∀ j, w (j + 1) = sideMap a (inn (π j)) (v (π j + 1))
  /-- The vertex before. -/
  at_prev : ∀ j, w (j - 1) = sideMap a (inn (π j)) (v (π j - 1))
  /-- A change of side before the next vertex is kept. -/
  flip_next : ∀ j, inn (π j + 1) ≠ inn (π j) → inn (π (j + 1)) ≠ inn (π j)
  /-- A change of side after the vertex before is kept. -/
  flip_prev : ∀ j, inn (π j - 1) ≠ inn (π j) → inn (π (j - 1)) ≠ inn (π j)

/-- The half unit of time about an inner vertex is inside the cylinder, that about an outer one
outside, and the wall is met only in the middle of an edge that changes the side. -/
def HasSides (inn : Fin (m + 1) → Bool)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∀ (z : ℤ) (s : ℝ), |s| ≤ 1 / 2 →
    (inn (polygonEdgeAt m (z : ℝ)) = true →
      ‖vertProj (L 0 (polygonAngle m (z + s)))‖ ≤ 1) ∧
    (inn (polygonEdgeAt m (z : ℝ)) = false →
      1 ≤ ‖vertProj (L 0 (polygonAngle m (z + s)))‖) ∧
    (‖vertProj (L 0 (polygonAngle m (z + s)))‖ = 1 →
      (s = 1 / 2 ∧ inn (polygonEdgeAt m (z : ℝ) + 1) ≠ inn (polygonEdgeAt m (z : ℝ))) ∨
      (s = -(1 / 2) ∧ inn (polygonEdgeAt m (z : ℝ) - 1) ≠ inn (polygonEdgeAt m (z : ℝ))))

/-- The index of a vertex as a whole time gives the vertex back. -/
theorem polygonEdgeAt_val (k : Fin (m + 1)) :
    polygonEdgeAt m (((k : ℕ) : ℤ) : ℝ) = k := by
  have := polygonEdgeAt_natCast_add k (s := 0) ⟨le_rfl, one_pos⟩
  rwa [add_zero, ← Int.cast_natCast] at this

/-- The path around a polygon in the unit of time after a vertex. -/
theorem polygonRun_forward (v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) (z : ℤ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    polygonRun v (z + s) = AffineMap.lineMap (v (polygonEdgeAt m (z : ℝ)))
      (v (polygonEdgeAt m (z : ℝ) + 1)) s := by
  rw [polygonRun_of_floor_le v (z : ℝ) (x := z + s) (by rw [Int.floor_intCast]; linarith [hs.1])
    (by rw [Int.floor_intCast]; linarith [hs.2]), Int.floor_intCast, add_sub_cancel_left]

/-- The path around a polygon in the unit of time before a vertex. -/
theorem polygonRun_backward (v : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) (z : ℤ) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 0) :
    polygonRun v (z + s) = AffineMap.lineMap (v (polygonEdgeAt m (z : ℝ) - 1))
      (v (polygonEdgeAt m (z : ℝ))) (1 + s) := by
  have h := polygonRun_forward v (z - 1) (s := 1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [Int.cast_sub, Int.cast_one, polygonEdgeAt_sub_one] at h
  rw [show ((z : ℝ) - 1) + (1 + s) = z + s by ring, sub_add_cancel] at h
  exact h

/-- A position at distance between `r` and `1 - r` from a whole number is on a straight part. -/
theorem fract_mem_of_abs (z : ℤ) {r s : ℝ} (hr : 0 < r) (h : |s| ∈ Icc r (1 - r)) :
    Int.fract ((z : ℝ) + s) ∈ Icc r (1 - r) := by
  rw [Int.fract_intCast_add]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs] at h
    rwa [Int.fract_eq_self.2 ⟨hs, by linarith [h.2]⟩]
  · rw [abs_of_nonpos hs] at h
    have : Int.fract s = s + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [h.2], by linarith [h.1], ⟨-1, by push_cast; ring⟩⟩
    rw [this]
    constructor <;> linarith [h.1, h.2]

/-- The angle of a sum of times. -/
theorem polygonAngle_add (n : ℕ) (s t : ℝ) :
    polygonAngle n (s + t) = polygonAngle n s + polygonAngle n t := by
  unfold polygonAngle
  ring

/-- The vertex at a whole time. -/
theorem polygonEdgeAt_intCast_succ (z : ℤ) :
    polygonEdgeAt m ((z + 1 : ℤ) : ℝ) = polygonEdgeAt m (z : ℝ) + 1 := by
  rw [Int.cast_add, Int.cast_one, polygonEdgeAt_add_one]

/-- The vertex at the whole time before. -/
theorem polygonEdgeAt_intCast_pred (z : ℤ) :
    polygonEdgeAt m ((z - 1 : ℤ) : ℝ) = polygonEdgeAt m (z : ℝ) - 1 := by
  rw [Int.cast_sub, Int.cast_one, polygonEdgeAt_sub_one]

/-- The time of an angle. -/
def angleTime (m : ℕ) (θ : ℝ) : ℝ := θ * ((m : ℝ) + 1) / (2 * Real.pi)

/-- The angle of the time of an angle. -/
theorem polygonAngle_angleTime (θ : ℝ) : polygonAngle m (angleTime m θ) = θ :=
  polygonAngle_mul_div m θ

/-- The time of the angle of a time. -/
theorem angleTime_polygonAngle (t : ℝ) : angleTime m (polygonAngle m t) = t :=
  polygonAngle_mul_div' m t

/-- A time is within half a unit of its nearest whole time. -/
theorem abs_sub_floor_add_half (t : ℝ) : |t - ⌊t + 1 / 2⌋| ≤ 1 / 2 := by
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

section Curve

variable (a : Fin 3) (inn : Fin (m + 1) → Bool) (π : Fin (m + 1) ≃ Fin (m + 1))
  (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- The side of the window about a whole time of the second polygon. -/
def windowSide (z : ℤ) : Bool := inn (π (polygonEdgeAt m (z : ℝ)))

/-- The shift of angle from the window about a whole time of the second polygon to its window on
the first. -/
def windowShift (z : ℤ) : ℝ :=
  polygonAngle m (((π (polygonEdgeAt m (z : ℝ)) : ℕ) : ℤ) : ℝ) - polygonAngle m z

/-- The piece of the turned curve on the window about a whole time. -/
def windowPiece (z : ℤ) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sideMap a (windowSide inn π z) (L 0 (θ + windowShift π z))

/-- The turned curve: on the window about a whole time it is the piece of this time. -/
def turnedCurve (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  windowPiece a inn π L ⌊angleTime m θ + 1 / 2⌋ θ

variable {a inn π L}

/-- A piece is the turned window of the first curve. -/
theorem windowPiece_polygonAngle (z : ℤ) (s : ℝ) :
    windowPiece a inn π L z (polygonAngle m (z + s)) = sideMap a (windowSide inn π z)
      (L 0 (polygonAngle m ((((π (polygonEdgeAt m (z : ℝ)) : ℕ) : ℤ) : ℝ) + s))) := by
  simp only [windowPiece, windowShift, polygonAngle_add]
  congr 2
  ring

/-- A piece is smooth. -/
theorem contDiff_windowPiece (z : ℤ) : ContDiff ℝ ∞ (windowPiece a inn π L z) :=
  (sideMap a _).contDiff.comp ((L.contDiff 0).comp (contDiff_id.add contDiff_const))

/-- The velocity of a piece. -/
theorem deriv_windowPiece (z : ℤ) (θ : ℝ) : deriv (windowPiece a inn π L z) θ =
    sideMap a (windowSide inn π z) (deriv (L 0) (θ + windowShift π z)) :=
  (((sideMap a (windowSide inn π z)).hasFDerivAt).comp_hasDerivAt θ
    ((((L.contDiff 0).differentiable (by simp)) _).hasDerivAt.comp_add_const θ
      (windowShift π z))).deriv

variable {v w : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hT : TurnsTo a v w inn π)
  (hL : IsRounding (fun _ : Fin 1 => v) L r)

include hT hL

/-- On the straight parts every piece is the second polygon. -/
theorem windowPiece_straight {z : ℤ} {s : ℝ} (hs : |s| ∈ Icc r (1 - r)) :
    windowPiece a inn π L z (polygonAngle m (z + s)) = polygonRun w (z + s) := by
  rw [windowPiece_polygonAngle, hL.apply_eq 0 _ (fract_mem_of_abs _ hL.pos hs),
    polygonLoop_polygonAngle]
  have hr := hL.pos
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨h, by linarith [hs.2]⟩
    rw [polygonRun_forward v _ hs1, polygonRun_forward w _ hs1, polygonEdgeAt_val, hT.at_next,
      hT.at_vertex (polygonEdgeAt m (z : ℝ))]
    simp [AffineMap.lineMap_apply_module, windowSide]
  · rw [abs_of_nonpos h] at hs
    have hs1 : s ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hs.2], h⟩
    rw [polygonRun_backward v _ hs1, polygonRun_backward w _ hs1, polygonEdgeAt_val, hT.at_prev,
      hT.at_vertex (polygonEdgeAt m (z : ℝ))]
    simp [AffineMap.lineMap_apply_module, windowSide]

/-- The turned curve is the piece of every whole time nearby. -/
theorem turnedCurve_eq {z : ℤ} {θ : ℝ} (hz : |angleTime m θ - z| < 1 - r) :
    turnedCurve a inn π L θ = windowPiece a inn π L z θ := by
  unfold turnedCurve
  set y := ⌊angleTime m θ + 1 / 2⌋
  by_cases he : y = z
  · rw [he]
  have h1 : (1 : ℝ) ≤ |(y : ℝ) - z| := by
    have : (1 : ℤ) ≤ |y - z| := Int.one_le_abs (sub_ne_zero.2 he)
    exact_mod_cast this
  have h2 : |angleTime m θ - y| ≤ 1 / 2 := abs_sub_floor_add_half _
  have h3 : |(y : ℝ) - z| ≤ |angleTime m θ - z| + |angleTime m θ - y| := by
    rw [abs_sub_comm (angleTime m θ) (y : ℝ), add_comm]
    exact abs_sub_le _ _ _
  have hr := hL.lt
  have p1 := windowPiece_straight hT hL (z := z) (s := angleTime m θ - z) ⟨by linarith, hz.le⟩
  have p2 := windowPiece_straight hT hL (z := y) (s := angleTime m θ - y)
    ⟨by linarith, by linarith⟩
  rw [add_sub_cancel, polygonAngle_angleTime] at p1 p2
  exact p2.trans p1.symm

/-- Near such a time the turned curve is the piece. -/
theorem turnedCurve_eventuallyEq {z : ℤ} {θ : ℝ} (hz : |angleTime m θ - z| < 1 - r) :
    turnedCurve a inn π L =ᶠ[𝓝 θ] windowPiece a inn π L z := by
  have hc : Continuous fun x => |angleTime m x - (z : ℝ)| := by
    unfold angleTime
    fun_prop
  exact eventually_of_mem ((isOpen_lt hc continuous_const).mem_nhds hz)
    fun x hx => turnedCurve_eq hT hL hx

omit hT in
/-- The nearest whole time is near. -/
theorem abs_sub_floor_lt (t : ℝ) : |t - ⌊t + 1 / 2⌋| < 1 - r :=
  lt_of_le_of_lt (abs_sub_floor_add_half t) (by linarith [hL.lt])

/-- The turned curve is smooth. -/
theorem contDiff_turnedCurve : ContDiff ℝ ∞ (turnedCurve a inn π L) :=
  contDiff_iff_contDiffAt.2 fun θ => (contDiff_windowPiece _).contDiffAt.congr_of_eventuallyEq
    (turnedCurve_eventuallyEq hT hL (abs_sub_floor_lt hL (angleTime m θ)))

/-- The velocity of the turned curve. -/
theorem deriv_turnedCurve {z : ℤ} {θ : ℝ} (hz : |angleTime m θ - z| < 1 - r) :
    deriv (turnedCurve a inn π L) θ =
      sideMap a (windowSide inn π z) (deriv (L 0) (θ + windowShift π z)) := by
  rw [(turnedCurve_eventuallyEq hT hL hz).deriv_eq, deriv_windowPiece]

/-- On the straight parts the turned curve is the second polygon. -/
theorem turnedCurve_straight {t : ℝ} (ht : Int.fract t ∈ Icc r (1 - r)) :
    turnedCurve a inn π L (polygonAngle m t) = polygonRun w t := by
  obtain ⟨z, hz, hs⟩ : ∃ z : ℤ, |t - z| < 1 - r ∧ |t - z| ∈ Icc r (1 - r) := by
    have hf := Int.self_sub_floor t
    by_cases h : Int.fract t ≤ 1 / 2
    · refine ⟨⌊t⌋, ?_, ?_⟩ <;> rw [hf, abs_of_nonneg (Int.fract_nonneg t)]
      · linarith [hL.lt]
      · exact ht
    · have e : |t - ((⌊t⌋ + 1 : ℤ) : ℝ)| = 1 - Int.fract t := by
        rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith [Int.fract_lt_one t])]
        linarith
      refine ⟨⌊t⌋ + 1, ?_, ?_⟩ <;> rw [e]
      · linarith [hL.lt]
      · constructor <;> linarith [ht.1, ht.2]
  have h := windowPiece_straight hT hL (z := z) hs
  rw [add_sub_cancel] at h
  rw [turnedCurve_eq hT hL (z := z) (by rwa [angleTime_polygonAngle]), h]

omit hT hL in
/-- The turned curve is periodic. -/
theorem periodic_turnedCurve : Function.Periodic (turnedCurve a inn π L) (2 * Real.pi) := by
  intro θ
  have ht : angleTime m (θ + 2 * Real.pi) + 1 / 2 =
      angleTime m θ + 1 / 2 + (((m : ℤ) + 1 : ℤ) : ℝ) := by
    unfold angleTime
    push_cast
    field_simp
    ring
  set z := ⌊angleTime m θ + 1 / 2⌋
  have hb : polygonEdgeAt m ((z + ((m : ℤ) + 1) : ℤ) : ℝ) = polygonEdgeAt m (z : ℝ) := by
    push_cast
    exact polygonEdgeAt_add_period m _
  have hangle := polygonAngle_add_int_mul m (z : ℝ) 1
  unfold turnedCurve
  rw [ht, Int.floor_add_intCast]
  simp only [windowPiece, windowSide, windowShift]
  rw [hb]
  push_cast at hangle ⊢
  rw [one_mul, one_mul] at hangle
  rw [hangle]
  congr 2
  ring

variable (hS : HasSides inn L)

include hS

/-- The windows of the turned curve lie on their sides. -/
theorem side_turnedCurve (z : ℤ) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    (windowSide inn π z = true →
      ‖vertProj (turnedCurve a inn π L (polygonAngle m (z + s)))‖ ≤ 1) ∧
    (windowSide inn π z = false →
      1 ≤ ‖vertProj (turnedCurve a inn π L (polygonAngle m (z + s)))‖) ∧
    (‖vertProj (turnedCurve a inn π L (polygonAngle m (z + s)))‖ = 1 →
      (s = 1 / 2 ∧ windowSide inn π (z + 1) ≠ windowSide inn π z) ∨
      (s = -(1 / 2) ∧ windowSide inn π (z - 1) ≠ windowSide inn π z)) := by
  rw [turnedCurve_eq hT hL (z := z) (by rw [angleTime_polygonAngle, add_sub_cancel_left]
                                        linarith [hL.lt]),
    windowPiece_polygonAngle, norm_vertProj_sideMap]
  obtain ⟨h1, h2, h3⟩ := hS _ s hs
  rw [polygonEdgeAt_val] at h1 h2 h3
  refine ⟨h1, h2, fun h => (h3 h).imp (And.imp_right fun hne => ?_) (And.imp_right fun hne => ?_)⟩
  · rw [windowSide, windowSide, polygonEdgeAt_intCast_succ]
    exact hT.flip_next _ hne
  · rw [windowSide, windowSide, polygonEdgeAt_intCast_pred]
    exact hT.flip_prev _ hne

/-- Two times with the same shadow on the turned curve are on straight parts. -/
theorem fract_turnedCurve {s t : ℝ}
    (h : vertProj (turnedCurve a inn π L (polygonAngle m s)) =
      vertProj (turnedCurve a inn π L (polygonAngle m t)))
    (hne : ¬ SameParam (0 : Fin 1) 0 (polygonAngle m s) (polygonAngle m t)) :
    Int.fract s ∈ Ioo (2 * r) (1 - 2 * r) := by
  have hr := hL.pos
  have hr8 := hL.lt
  by_contra hcon
  obtain ⟨z, hz⟩ : ∃ z : ℤ, |s - z| ≤ 2 * r := by
    have hfl := Int.floor_add_fract s
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
    rcases hcon with h1 | h1
    · refine ⟨⌊s⌋, ?_⟩
      rw [abs_of_nonneg (by linarith [Int.fract_nonneg s])]
      linarith
    · refine ⟨⌊s⌋ + 1, ?_⟩
      push_cast
      rw [abs_of_nonpos (by linarith [Int.fract_lt_one s])]
      linarith
  set z' := ⌊t + 1 / 2⌋
  have hz' : |t - z'| ≤ 1 / 2 := abs_sub_floor_add_half t
  obtain ⟨a1, a2, a3⟩ := side_turnedCurve hT hL hS z (s := s - z) (by linarith)
  obtain ⟨b1, b2, -⟩ := side_turnedCurve hT hL hS z' hz'
  rw [add_sub_cancel] at a1 a2 a3 b1 b2
  have hne1 : ‖vertProj (turnedCurve a inn π L (polygonAngle m s))‖ ≠ 1 := fun he => by
    obtain ⟨e, -⟩ | ⟨e, -⟩ := a3 he <;> rw [abs_le] at hz <;> linarith [hz.1, hz.2]
  have hsd : windowSide inn π z = windowSide inn π z' := by
    by_contra hsd
    rw [← h] at b1 b2
    rcases Bool.eq_false_or_eq_true (windowSide inn π z) with hA | hA <;>
      rcases Bool.eq_false_or_eq_true (windowSide inn π z') with hB | hB
    · exact hsd (hA.trans hB.symm)
    · exact hne1 (le_antisymm (a1 hA) (b2 hB))
    · exact hne1 (le_antisymm (b1 hB) (a2 hA))
    · exact hsd (hA.trans hB.symm)
  have e1 := windowPiece_polygonAngle (a := a) (inn := inn) (π := π) (L := L) z (s - z)
  have e2 := windowPiece_polygonAngle (a := a) (inn := inn) (π := π) (L := L) z' (t - z')
  rw [add_sub_cancel] at e1 e2
  rw [turnedCurve_eq hT hL (z := z) (by rw [angleTime_polygonAngle]; linarith),
    turnedCurve_eq hT hL (z := z') (by rw [angleTime_polygonAngle]; linarith), e1, e2, hsd] at h
  have h' := vertProj_sideMap_inj a _ h
  set o : ℤ := ((π (polygonEdgeAt m (z : ℝ)) : ℕ) : ℤ) with ho
  set o' : ℤ := ((π (polygonEdgeAt m (z' : ℝ)) : ℕ) : ℤ) with ho'
  by_cases hsp : SameParam (0 : Fin 1) 0 (polygonAngle m ((o : ℝ) + (s - z)))
      (polygonAngle m ((o' : ℝ) + (t - z')))
  · obtain ⟨-, k, hk⟩ := (polygonPosition_eq_iff (m := fun _ : Fin 1 => m)).1
      ((sameParam_polygonAngle_iff (m := fun _ : Fin 1 => m)).1 hsp)
    obtain ⟨q, hqe⟩ : ∃ q : ℤ, q = o' - o + k * ((m : ℤ) + 1) := ⟨_, rfl⟩
    have hq : (s - z) - (t - z') = (q : ℝ) := by
      rw [hqe]
      push_cast
      linarith
    have hq0 : q = 0 := by
      have : |(q : ℝ)| < 1 := by
        rw [← hq]
        exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    have hbar : π (polygonEdgeAt m (z : ℝ)) = π (polygonEdgeAt m (z' : ℝ)) := by
      rw [← polygonEdgeAt_val (π (polygonEdgeAt m (z : ℝ))),
        ← polygonEdgeAt_val (π (polygonEdgeAt m (z' : ℝ))), ← ho, ← ho']
      refine polygonEdgeAt_eq_iff.2 ⟨-k, ?_⟩
      rw [Int.floor_intCast, Int.floor_intCast]
      linarith
    obtain ⟨k', hk'⟩ := polygonEdgeAt_eq_iff.1 (π.injective hbar)
    rw [Int.floor_intCast, Int.floor_intCast] at hk'
    refine hne ((sameParam_polygonAngle_iff (m := fun _ : Fin 1 => m)).2
      ((polygonPosition_eq_iff (m := fun _ : Fin 1 => m)).2 ⟨rfl, -k', ?_⟩))
    rw [hq0, Int.cast_zero] at hq
    have hk'' : (z' : ℝ) = z + k' * ((m : ℝ) + 1) := by exact_mod_cast hk'
    push_cast
    linarith
  · have h4 := hL.fract_mem 0 0 _ _ h' hsp
    rw [Int.fract_intCast_add] at h4
    obtain ⟨hl, hu⟩ := abs_le.1 hz
    rcases lt_trichotomy (s - z) 0 with hp | hp | hp
    · have : Int.fract (s - z) = s - z + 1 := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
      rw [this] at h4
      linarith [h4.2]
    · rw [hp, Int.fract_zero] at h4
      linarith [h4.1]
    · rw [Int.fract_eq_self.2 ⟨hp.le, by linarith⟩] at h4
      linarith [h4.1]

omit hT hL in
/-- A point of the first curve on a side is in a window of this side. -/
theorem exists_window (θ : ℝ) (b : Bool) (hb1 : b = true → ‖vertProj (L 0 θ)‖ ≤ 1)
    (hb2 : b = false → 1 ≤ ‖vertProj (L 0 θ)‖) :
    ∃ z : ℤ, |angleTime m θ - z| ≤ 1 / 2 ∧ inn (polygonEdgeAt m (z : ℝ)) = b := by
  set y := ⌊angleTime m θ + 1 / 2⌋
  have hy : |angleTime m θ - y| ≤ 1 / 2 := abs_sub_floor_add_half _
  by_cases hb : inn (polygonEdgeAt m (y : ℝ)) = b
  · exact ⟨y, hy, hb⟩
  obtain ⟨h1, h2, h3⟩ := hS y _ hy
  rw [add_sub_cancel, polygonAngle_angleTime] at h1 h2 h3
  have hn : inn (polygonEdgeAt m (y : ℝ)) = !b := Bool.eq_not_of_ne hb
  have he : ‖vertProj (L 0 θ)‖ = 1 := by
    cases b
    · exact le_antisymm (h1 hn) (hb2 rfl)
    · exact le_antisymm (hb1 rfl) (h2 hn)
  obtain ⟨e, hf⟩ | ⟨e, hf⟩ := h3 he
  · refine ⟨y + 1, ?_, ?_⟩
    · rw [Int.cast_add, Int.cast_one, abs_le]
      constructor <;> linarith
    · rw [polygonEdgeAt_intCast_succ]
      rw [hn] at hf
      simpa using Bool.eq_not_of_ne hf
  · refine ⟨y - 1, ?_, ?_⟩
    · rw [Int.cast_sub, Int.cast_one, abs_le]
      constructor <;> linarith
    · rw [polygonEdgeAt_intCast_pred]
      rw [hn] at hf
      simpa using Bool.eq_not_of_ne hf

/-- A point of the turned curve on a side is in a window of this side. -/
theorem exists_window_turnedCurve (θ : ℝ) (b : Bool)
    (hb1 : b = true → ‖vertProj (turnedCurve a inn π L θ)‖ ≤ 1)
    (hb2 : b = false → 1 ≤ ‖vertProj (turnedCurve a inn π L θ)‖) :
    ∃ z : ℤ, |angleTime m θ - z| ≤ 1 / 2 ∧ windowSide inn π z = b := by
  set y := ⌊angleTime m θ + 1 / 2⌋
  have hy : |angleTime m θ - y| ≤ 1 / 2 := abs_sub_floor_add_half _
  by_cases hb : windowSide inn π y = b
  · exact ⟨y, hy, hb⟩
  obtain ⟨h1, h2, h3⟩ := side_turnedCurve hT hL hS y hy
  rw [add_sub_cancel, polygonAngle_angleTime] at h1 h2 h3
  have hn : windowSide inn π y = !b := Bool.eq_not_of_ne hb
  have he : ‖vertProj (turnedCurve a inn π L θ)‖ = 1 := by
    cases b
    · exact le_antisymm (h1 hn) (hb2 rfl)
    · exact le_antisymm (hb1 rfl) (h2 hn)
  obtain ⟨e, hf⟩ | ⟨e, hf⟩ := h3 he
  · refine ⟨y + 1, ?_, ?_⟩
    · rw [Int.cast_add, Int.cast_one, abs_le]
      constructor <;> linarith
    · rw [hn] at hf
      simpa using Bool.eq_not_of_ne hf
  · refine ⟨y - 1, ?_, ?_⟩
    · rw [Int.cast_sub, Int.cast_one, abs_le]
      constructor <;> linarith
    · rw [hn] at hf
      simpa using Bool.eq_not_of_ne hf

/-- A point of the first curve on a side is, turned for this side, on the turned curve. -/
theorem exists_turnedCurve_eq (θ : ℝ) (b : Bool) (hb1 : b = true → ‖vertProj (L 0 θ)‖ ≤ 1)
    (hb2 : b = false → 1 ≤ ‖vertProj (L 0 θ)‖) :
    ∃ x, turnedCurve a inn π L x = sideMap a b (L 0 θ) := by
  obtain ⟨z, hz, hb⟩ := exists_window hS θ b hb1 hb2
  set y : ℤ := ((π.symm (polygonEdgeAt m (z : ℝ)) : ℕ) : ℤ) with hy
  have hπy : π (polygonEdgeAt m (y : ℝ)) = polygonEdgeAt m (z : ℝ) := by
    rw [hy, polygonEdgeAt_val, Equiv.apply_symm_apply]
  set o : ℤ := ((π (polygonEdgeAt m (y : ℝ)) : ℕ) : ℤ) with ho
  obtain ⟨k, hk⟩ := polygonEdgeAt_eq_iff.1
    (show polygonEdgeAt m (z : ℝ) = polygonEdgeAt m (o : ℝ) by
      rw [ho, polygonEdgeAt_val, hπy])
  rw [Int.floor_intCast, Int.floor_intCast] at hk
  refine ⟨polygonAngle m (y + (angleTime m θ - z)), ?_⟩
  rw [turnedCurve_eq hT hL (z := y) (by rw [angleTime_polygonAngle, add_sub_cancel_left]
                                        linarith [hL.lt]),
    windowPiece_polygonAngle, ← ho, show windowSide inn π y = b by rw [windowSide, hπy, hb],
    show (o : ℝ) + (angleTime m θ - z) = angleTime m θ + k * ((m : ℝ) + 1) by
      rw [show (o : ℝ) = z + k * ((m : ℝ) + 1) by exact_mod_cast hk]
      ring,
    polygonAngle_add_int_mul, polygonAngle_angleTime]
  exact congrArg (sideMap a b) ((L.periodic 0).int_mul k θ)

end Curve

/-- **The turned rounding.**  A rounding of a polygon with windows on the two sides of the wall
gives a rounding of the turned polygon, which differs from it by the turn inside the cylinder. -/
theorem TurnsTo.exists_isRounding {a : Fin 3} {v w : Fin (m + 1) → EuclideanSpace ℝ (Fin 3)}
    {inn : Fin (m + 1) → Bool} {π : Fin (m + 1) ≃ Fin (m + 1)} (hT : TurnsTo a v w inn π)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℝ}
    (hL : IsRounding (fun _ : Fin 1 => v) L r) (hS : HasSides inn L)
    (hw : InjOn (polygonPoint fun _ : Fin 1 => w) (univ ×ˢ Ico (0 : ℝ) 1))
    (hwall : ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ x, |‖vertProj x‖ - 1| ≤ δ →
      (x ∈ L.carrier ↔ ∃ k, x = ‖vertProj x‖ • wallPoint k)) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsRounding (fun _ : Fin 1 => w) L' r ∧ L.IsCylinderTurn L' a := by
  set γ := turnedCurve a inn π L with hγ
  have hinj : ∀ x y, γ x = γ y → ∃ z : ℤ, x - y = z * (2 * Real.pi) := by
    intro x y h
    by_contra hne
    have hns : ¬ SameParam (0 : Fin 1) 0 (polygonAngle m (angleTime m x))
        (polygonAngle m (angleTime m y)) := by
      rw [polygonAngle_angleTime, polygonAngle_angleTime]
      exact fun hs => hne hs.2
    have hv : vertProj (γ (polygonAngle m (angleTime m x))) =
        vertProj (γ (polygonAngle m (angleTime m y))) := by
      rw [polygonAngle_angleTime, polygonAngle_angleTime, h]
    have h1 := fract_turnedCurve hT hL hS hv hns
    have h2 := fract_turnedCurve hT hL hS hv.symm fun hs => hns hs.symm
    have hr := hL.pos
    have e1 := turnedCurve_straight hT hL (t := angleTime m x)
      ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have e2 := turnedCurve_straight hT hL (t := angleTime m y)
      ⟨by linarith [h2.1], by linarith [h2.2]⟩
    rw [polygonAngle_angleTime, ← hγ] at e1 e2
    rw [e1, e2, polygonRun_eq_polygonPoint (fun _ : Fin 1 => w) 0,
      polygonRun_eq_polygonPoint (fun _ : Fin 1 => w) 0] at h
    exact hns ((sameParam_polygonAngle_iff (m := fun _ : Fin 1 => m)).2
      (hw (polygonPosition_mem _ _) (polygonPosition_mem _ _) h))
  have hdne : ∀ θ, vertProj (deriv γ θ) ≠ 0 := by
    intro θ h0
    rw [hγ, deriv_turnedCurve hT hL (abs_sub_floor_lt hL (angleTime m θ))] at h0
    exact hL.vertProj_deriv_ne 0 _ ((vertProj_sideMap_inj a _ (y := 0)
      (h0.trans (by simp [← vertProjL_apply]))).trans (by simp [← vertProjL_apply]))
  let L' := Knot.Link.ofContDiff (fun _ : Fin 1 => γ) (fun _ => contDiff_turnedCurve hT hL)
    (fun _ => periodic_turnedCurve) (fun _ t h0 => hdne t (by rw [h0]; simp [← vertProjL_apply]))
    fun i j s t h => ⟨Subsingleton.elim _ _, hinj s t h⟩
  have hrep : ∀ (θ : ℝ) (b : Bool), (b = true → ‖vertProj (γ θ)‖ ≤ 1) →
      (b = false → 1 ≤ ‖vertProj (γ θ)‖) →
      ∃ i t, γ θ = sideMap a b (L i t) ∧ deriv γ θ = sideMap a b (deriv (L i) t) := by
    intro θ b h1 h2
    obtain ⟨z, hz, hb⟩ := exists_window_turnedCurve hT hL hS θ b h1 h2
    have hz' : |angleTime m θ - z| < 1 - r := lt_of_le_of_lt hz (by linarith [hL.lt])
    subst hb
    exact ⟨0, θ + windowShift π z, turnedCurve_eq hT hL hz', deriv_turnedCurve hT hL hz'⟩
  refine ⟨L', ⟨hL.pos, hL.lt, fun j t ht => ?_, fun _ θ => hdne θ, fun i j s t h hne => ?_⟩,
    hwall, fun j s hs => hrep s true (fun _ => hs) (by simp),
    fun j s hs => hrep s false (by simp) (fun _ => hs), fun i t ht => ?_, fun i t ht => ?_⟩
  · rw [polygonLoop_polygonAngle]
    exact turnedCurve_straight hT hL ht
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hne
    exact fract_turnedCurve hT hL hS h hne
  · rw [Subsingleton.elim i 0] at ht ⊢
    obtain ⟨x, hx⟩ := exists_turnedCurve_eq hT hL hS t true (fun _ => ht) (by simp)
    exact mem_iUnion.2 ⟨0, x, hx⟩
  · rw [Subsingleton.elim i 0] at ht ⊢
    obtain ⟨x, hx⟩ := exists_turnedCurve_eq hT hL hS t false (by simp) (fun _ => ht)
    exact mem_iUnion.2 ⟨0, x, hx⟩

end Diagram
