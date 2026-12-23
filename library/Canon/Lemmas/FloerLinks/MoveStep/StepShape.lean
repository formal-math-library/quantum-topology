/-
The drawings at the rim differ in the disc as the sides of the move do.
-/
import Canon.Lemmas.FloerLinks.MoveStep.ArcPlaces

/-!
# The shape of a step

The crossings of the drawings in the disc correspond to the crossings on the arcs, on the same
arcs, in the same order along them and with the same sign.  So the two drawings differ in the
disc as the two sides of the move.

## Main definitions

* `FloerLinks.MoveStep.CrossesAt`: a crossing of the drawing at a crossing on the arcs.

## Main results

* `FloerLinks.MoveStep.IsRimPolygon.isStepShape`.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold ContDiff

open Diagram (SameParam PlaneDiagram planeDet polygonAngle polygonPoint)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem inArc_of_mem)
open FloerLinks.Picture (polygonShadows shadowCurves IsTight IsOverlap IsDrawable angleOf
  toPlane step nextEdge edgeVector)
open FloerLinks.Picture.IsDrawable (edgeAt crossingAt)

namespace FloerLinks.MoveStep

/-- Two vectors near two uniformly independent ones are oriented as these. -/
theorem planeDet_pos_iff_of_near {A B u w : EuclideanSpace ℝ (Fin 2)} {k e : ℝ}
    (hfr : ∀ σ τ : ℝ, k * (|σ| + |τ|) ≤ ‖σ • A + τ • B‖) (hu : ‖u - A‖ ≤ e) (hw : ‖w - B‖ ≤ e)
    (he : e < k) : 0 < planeDet u w ↔ 0 < planeDet A B := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans hu
  set P : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => A + t • (u - A)
  set Q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => B + t • (w - B)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, planeDet (P t) (Q t) ≠ 0 := by
    intro t ht h0
    have key : ∀ σ τ : ℝ, σ • P t + τ • Q t = 0 → σ = 0 ∧ τ = 0 := by
      intro σ τ hz
      have h1 := hfr σ τ
      have h2 : σ • A + τ • B = -(t • (σ • (u - A) + τ • (w - B))) := by
        linear_combination (norm := module) hz
      have h3 : ‖σ • (u - A) + τ • (w - B)‖ ≤ (|σ| + |τ|) * e := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
      rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
      have h4 : t * ‖σ • (u - A) + τ • (w - B)‖ ≤ 1 * ((|σ| + |τ|) * e) :=
        mul_le_mul ht.2 h3 (norm_nonneg _) zero_le_one
      have h5 : |σ| + |τ| ≤ 0 := by nlinarith [abs_nonneg σ, abs_nonneg τ]
      constructor <;> exact abs_nonpos_iff.1 (by linarith [abs_nonneg σ, abs_nonneg τ])
    have hv : ∀ i : Fin 2, Q t i • P t + (-P t i) • Q t = 0 := by
      intro i
      ext l
      simp only [planeDet] at h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    have hP : P t = 0 := by
      ext l
      simpa using (key _ _ (hv l)).2
    exact one_ne_zero (key 1 0 (by rw [hP, smul_zero, zero_smul, add_zero])).1
  have hc : ContinuousOn (fun t => planeDet (P t) (Q t)) (Icc 0 1) := by
    simp only [planeDet, P, Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have e0 : P 0 = A ∧ Q 0 = B := by simp [P, Q]
  have e1 : P 1 = u ∧ Q 1 = w := by simp [P, Q]
  have h0 := hne 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hne 1 ⟨zero_le_one, le_rfl⟩
  rw [e0.1, e0.2] at h0
  rw [e1.1, e1.2] at h1
  constructor <;> intro hp <;> by_contra hn
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (zero_le_one) hc (show (0 : ℝ) ∈ Icc _ _ by
      rw [e0.1, e0.2, e1.1, e1.2]; exact ⟨not_lt.1 hn, hp.le⟩)
    exact hne t ht ht0
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one) hc (show (0 : ℝ) ∈ Icc _ _ by
      rw [e0.1, e0.2, e1.1, e1.2]; exact ⟨not_lt.1 hn, hp.le⟩)
    exact hne t ht ht0

variable {n a N : ℕ}

/-- The crossing `x` of the drawing is that of the crossing `y` on the arcs: its edges are placed on
the arcs of `y` and meet at the parameters of `y`. -/
def CrossesAt {v : Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)} (I : Fin a → Fin n)
    (lo hi : Fin a → ℝ) (hv : IsDrawable (m := fun _ : Fin n => N) v)
    (x : Fin hv.drawing.numCrossings) (y : (Fin a × ℝ) × Fin a × ℝ) : Prop :=
  ∃ (z z' : ℤ) (s s' : ℝ),
    IsOverlap (m := fun _ => N) v (edgeAt (fun _ : Fin n => N) (hv.drawing.overEdge x), s)
      (edgeAt (fun _ : Fin n => N) (hv.drawing.underEdge x), s') ∧
    LiesAt I lo hi (edgeAt (fun _ : Fin n => N) (hv.drawing.overEdge x)) y.1.1 z ∧
    y.1.2 = polygonAngle N z + step N * s ∧
    LiesAt I lo hi (edgeAt (fun _ : Fin n => N) (hv.drawing.underEdge x)) y.2.1 z' ∧
    y.2.2 = polygonAngle N z' + step N * s'

variable {D : Fin 2 → PlaneDiagram n}
  {L : Fin 2 → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}
  {v : Fin 2 → Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)}
  {e : Fin 2} {hv : IsDrawable (m := fun _ : Fin n => N) (v e)}
  {x x' : Fin hv.drawing.numCrossings} {y y' : (Fin a × ℝ) × Fin a × ℝ}

namespace IsRimPolygon

variable (h : IsRimPolygon D L c r I lo hi v) (hA : IsMoveArcs D c r I lo hi)
  (hP : ∀ e, (D e).IsProjectionOf (L e))

include h

include hP in
/-- A crossing in the disc is at a crossing on the arcs. -/
theorem exists_crossesAt (hx : IsArcEdge I lo hi (edgeAt (fun _ : Fin n => N)
    (hv.drawing.overEdge x))) : ∃ y ∈ arcCrossings (D e) I lo hi, CrossesAt I lo hi hv x y := by
  obtain ⟨m, M, δ, ε, ρ, d, T⟩ := h.tight e
  obtain ⟨s, s', hov, hz⟩ := hv.crossing_spec x
  set X := edgeAt (fun _ : Fin n => N) (hv.drawing.overEdge x)
  set X' := edgeAt (fun _ : Fin n => N) (hv.drawing.underEdge x)
  obtain ⟨q, z, hq⟩ := h.exists_liesAt hx
  obtain ⟨q', z', hq'⟩ := h.exists_liesAt ((h.isArcEdge_overlap_iff hov).2.1 hx)
  obtain ⟨w, hw⟩ := exists_angleOf_edgeFrom (N := N) (I q) z s
  obtain ⟨w', hw'⟩ := exists_angleOf_edgeFrom (N := N) (I q') z' s'
  rw [← hq.2.2] at hw
  rw [← hq'.2.2] at hw'
  have hX : X.1 = I q := congrArg Sigma.fst hq.2.2
  have hX' : X'.1 = I q' := congrArg Sigma.fst hq'.2.2
  have hd : Picture.IsDoublePair (shadowCurves fun l => L e l) X.1 X'.1 (angleOf (X, s))
      (angleOf (X', s')) := T.isDoublePair_of_overlap hov
  have hd' := hd.add_periods T.gen (-w) (-w')
  rw [show angleOf (X, s) + ((-w : ℤ) : ℝ) * (2 * Real.pi) = polygonAngle N z + step N * s by
      rw [hw]; push_cast; ring,
    show angleOf (X', s') + ((-w' : ℤ) : ℝ) * (2 * Real.pi) = polygonAngle N z' + step N * s' by
      rw [hw']; push_cast; ring, hX, hX'] at hd'
  refine ⟨((q, polygonAngle N z + step N * s), q', polygonAngle N z' + step N * s'),
    ⟨?_, ?_, ?_, hd'.2, ?_⟩, z, z', s, s', hov, hq, rfl, hq', rfl⟩
  · have := h.succ_le hq
    constructor <;> nlinarith [hq.1, Picture.step_pos N, hov.1.1, hov.1.2]
  · have := h.succ_le hq'
    constructor <;> nlinarith [hq'.1, Picture.step_pos N, hov.2.1.1, hov.2.1.2]
  · exact ((hP e).1 _ _).trans (hd'.1.trans ((hP e).1 _ _).symm)
  · refine ((hP e).2 _ _ _ _ (((hP e).1 _ _).trans (hd'.1.trans ((hP e).1 _ _).symm)) hd'.2).2 ?_
    rw [Picture.polygonPoint_eq_polygonLoop _ ⟨hov.1.1, hov.1.2.le⟩,
      Picture.polygonPoint_eq_polygonLoop _ ⟨hov.2.1.1, hov.2.1.2.le⟩,
      T.exact_of_double _ _ _ _ hd, T.exact_of_double _ _ _ _ hd.symm] at hz
    show L e (I q') (polygonAngle N z' + step N * s') 2 <
      L e (I q) (polygonAngle N z + step N * s) 2
    rw [← ((L e).periodic (I q)).int_mul w, ← ((L e).periodic (I q')).int_mul w', ← hw, ← hw',
      ← hX, ← hX']
    exact hz

include hP in
/-- A crossing on the arcs is that of a crossing of the drawing. -/
theorem exists_crossing_of_mem (hy : y ∈ arcCrossings (D e) I lo hi) :
    ∃ x, CrossesAt I lo hi hv x y := by
  classical
  obtain ⟨m, M, δ, ε, ρ, d, T⟩ := h.tight e
  obtain ⟨⟨q, θ⟩, q', θ'⟩ := y
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy
  have hd : Picture.IsDoublePair (shadowCurves fun l => L e l) (I q) (I q') θ θ' :=
    ⟨((hP e).1 _ _).symm.trans (h3.trans ((hP e).1 _ _)), h4⟩
  have place : ∀ q θ, θ ∈ Icc (lo q) (hi q) → (∀ w : ℤ, θ ≠ polygonAngle N w) →
      ∃ z s, s ∈ Ico (0 : ℝ) 1 ∧ LiesAt I lo hi (edgeFrom N (I q) z) q z ∧
        θ = polygonAngle N z + step N * s := by
    intro q θ hθ hfree
    obtain ⟨z, hz0, hz1⟩ := Picture.exists_node N θ
    rw [show (z : ℝ) + 1 = ((z + 1 : ℤ) : ℝ) by push_cast; rfl, polygonAngle_succ] at hz1
    obtain ⟨⟨zα, hα⟩, -⟩ := h.node q
    have hs := Picture.step_pos N
    refine ⟨z, (θ - polygonAngle N z) / step N, ⟨div_nonneg (by linarith) hs.le,
      (div_lt_one hs).2 (by linarith)⟩, ⟨?_, ?_, rfl⟩, by field_simp; ring⟩
    · by_contra hlt
      have := step_le_of_lt (z := z) (z' := zα) (by rw [hα]; exact not_le.1 hlt)
      rw [hα] at this
      linarith [hθ.1]
    · exact (lt_of_le_of_ne hz0 fun e => hfree z e.symm).trans_le hθ.2
  obtain ⟨z, s, hs, hq, rfl⟩ := place q θ h1 fun w => T.free _ _ _ _ hd w
  obtain ⟨z', s', hs', hq', rfl⟩ := place q' θ' h2 fun w => T.free _ _ _ _ hd.symm w
  set X := edgeFrom N (I q) z
  set X' := edgeFrom N (I q') z'
  obtain ⟨w, hw⟩ := exists_angleOf_edgeFrom (N := N) (I q) z s
  obtain ⟨w', hw'⟩ := exists_angleOf_edgeFrom (N := N) (I q') z' s'
  have hdX : Picture.IsDoublePair (shadowCurves fun l => L e l) X.1 X'.1 (angleOf (X, s))
      (angleOf (X', s')) := by
    rw [hw, hw']
    exact hd.add_periods T.gen w w'
  have hov : IsOverlap (m := fun _ => N) (v e) (X, s) (X', s') := by
    refine ⟨hs, hs', fun he => hdX.2 ?_, ?_⟩
    · simp only [Prod.mk.injEq] at he
      rw [he.1, he.2]
      exact ⟨rfl, 0, by simp⟩
    · rw [Picture.polygonShadow_polygonPoint _ ⟨hs.1, hs.2.le⟩,
        Picture.polygonShadow_polygonPoint _ ⟨hs'.1, hs'.2.le⟩, T.shadow_eq_of_double hdX,
        T.shadow_eq_of_double hdX.symm, hdX.1]
  have hz : polygonPoint (m := fun _ => N) (v e) (X', s') 2 <
      polygonPoint (m := fun _ => N) (v e) (X, s) 2 := by
    rw [Picture.polygonPoint_eq_polygonLoop _ ⟨hs.1, hs.2.le⟩,
      Picture.polygonPoint_eq_polygonLoop _ ⟨hs'.1, hs'.2.le⟩, T.exact_of_double _ _ _ _ hdX,
      T.exact_of_double _ _ _ _ hdX.symm]
    have := ((hP e).2 _ _ _ _ h3 h4).1 h5
    rw [hw, hw']
    show L e (I q') (_ + (w' : ℝ) * _) 2 < L e (I q) (_ + (w : ℝ) * _) 2
    rwa [((L e).periodic (I q)).int_mul w, ((L e).periodic (I q')).int_mul w']
  obtain ⟨x, hx⟩ := (crossingAt (v e)).surjective ⟨(X, X'), s, s', hov, hz⟩
  have ho : edgeAt (fun _ : Fin n => N) (hv.drawing.overEdge x) = X :=
    ((edgeAt _).apply_symm_apply _).trans (congrArg (fun p => p.1.1) hx)
  have hu : edgeAt (fun _ : Fin n => N) (hv.drawing.underEdge x) = X' :=
    ((edgeAt _).apply_symm_apply _).trans (congrArg (fun p => p.1.2) hx)
  refine ⟨x, z, z', s, s', ?_, ?_, rfl, ?_, rfl⟩
  · rw [ho, hu]; exact hov
  · rw [ho]; exact hq
  · rw [hu]; exact hq'

include hA

/-- A crossing is at one crossing on the arcs at most. -/
theorem crossesAt_right_unique (hy : CrossesAt I lo hi hv x y) (hy' : CrossesAt I lo hi hv x y') :
    y = y' := by
  obtain ⟨z, z', s, s', hov, hq, e1, hq', e2⟩ := hy
  obtain ⟨k, k', t, t', gov, gq, f1, gq', f2⟩ := hy'
  obtain ⟨a1, a2⟩ := hv.partner _ _ _ _ hov gov rfl
  obtain ⟨b1, rfl⟩ := h.liesAt_unique hA hq gq
  obtain ⟨b2, rfl⟩ := h.liesAt_unique hA hq' gq'
  have c1 : s = t := congrArg Prod.snd a1
  have c2 : s' = t' := congrArg Prod.snd a2
  exact Prod.ext (Prod.ext b1 (by rw [e1, f1, c1])) (Prod.ext b2 (by rw [e2, f2, c2]))

omit h hA in
/-- Positions in two edges from different nodes of one arc come in the order of the nodes. -/
theorem node_le_iff_lt {z k : ℤ} {s t : ℝ} (hne : z ≠ k) (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    z ≤ k ↔ polygonAngle N z + step N * s < polygonAngle N k + step N * t := by
  have hs' := Picture.step_pos N
  constructor
  · intro hle
    have := step_le_of_lt ((Diagram.polygonAngle_strictMono N)
      (show (z : ℝ) < k by exact_mod_cast lt_of_le_of_ne hle hne))
    nlinarith [hs.2, ht.1]
  · intro hlt
    by_contra hle
    have := step_le_of_lt ((Diagram.polygonAngle_strictMono N)
      (show (k : ℝ) < z by exact_mod_cast not_le.1 hle))
    nlinarith [hs.1, ht.2]

omit h hA in
/-- One crossing of the drawing at most is at a crossing on the arcs. -/
theorem crossesAt_left_unique (hy : CrossesAt I lo hi hv x y) (hy' : CrossesAt I lo hi hv x' y) :
    x = x' := by
  obtain ⟨z, _, s, _, hov, hq, e1, _, _⟩ := hy
  obtain ⟨k, _, t, _, gov, gq, f1, _, _⟩ := hy'
  obtain rfl : z = k := by
    by_contra hne
    have h1 := (node_le_iff_lt (N := N) (s := s) (t := t) hne hov.1 gov.1).not
    have h2 := (node_le_iff_lt (N := N) (s := t) (t := s) (Ne.symm hne) gov.1 hov.1).not
    rw [← e1, ← f1] at h1 h2
    simp only [lt_irrefl, not_false_iff, iff_true, not_le] at h1 h2
    exact absurd h1 (not_lt.2 h2.le)
  exact Sum.inl_injective (hv.drawing.crossing_injective (a₁ := .inl x) (a₂ := .inl x')
    ((edgeAt (fun _ : Fin n => N)).injective (hq.2.2.trans gq.2.2.symm)))

omit hA in
/-- The sign of a crossing in the disc is that of the crossing on the arcs. -/
theorem det_pos_iff (hP : ∀ e, (D e).IsProjectionOf (L e)) (hy : CrossesAt I lo hi hv x y) :
    0 < det2 (hv.drawing.head (hv.drawing.overEdge x) - hv.drawing.tail (hv.drawing.overEdge x))
        (hv.drawing.head (hv.drawing.underEdge x) - hv.drawing.tail (hv.drawing.underEdge x)) ↔
      0 < planeDet (deriv (D e (I y.1.1)) y.1.2) (deriv (D e (I y.2.1)) y.2.2) := by
  obtain ⟨z, z', s, s', hov, hq, e1, hq', e2⟩ := hy
  obtain ⟨m, M, δ, ε, ρ, d, T⟩ := h.tight e
  set X := edgeAt (fun _ : Fin n => N) (hv.drawing.overEdge x) with hXdef
  set X' := edgeAt (fun _ : Fin n => N) (hv.drawing.underEdge x) with hX'def
  have hvec : ∀ Z : Σ _j : Fin n, Fin (N + 1),
      Picture.shadowStart (m := fun _ => N) (v e) (nextEdge Z) -
        Picture.shadowStart (m := fun _ => N) (v e) Z = toPlane (edgeVector (v e) Z) := fun Z => by
    rw [edgeVector, map_sub, ← Picture.shadowStart_eq, ← Picture.shadowStart_next_eq]
  show 0 < det2 (Picture.shadowStart (m := fun _ => N) (v e) (nextEdge X) -
      Picture.shadowStart (m := fun _ => N) (v e) X)
    (Picture.shadowStart (m := fun _ => N) (v e) (nextEdge X') -
      Picture.shadowStart (m := fun _ => N) (v e) X') ↔ _
  rw [hvec, hvec, show ∀ p q, det2 (toPlane p) (toPlane q) = planeDet p q from fun _ _ => rfl]
  have hder : ∀ {Z : Σ _j : Fin n, Fin (N + 1)} {p : Fin a} {k : ℤ} {t : ℝ},
      LiesAt I lo hi Z p k →
      deriv (shadowCurves (fun l => L e l) Z.1) (angleOf (Z, t)) =
        deriv (D e (I p)) (polygonAngle N k + step N * t) := fun {Z p k t} hZ => by
    obtain ⟨w, hw⟩ := exists_angleOf_edgeFrom (N := N) (I p) k t
    rw [hZ.2.2, hw, show shadowCurves (fun l => L e l) (edgeFrom N (I p) k).1 = D e (I p) from
      funext fun u => ((hP e).1 _ u).symm]
    exact (Picture.periodic_deriv ((D e).periodic (I p))).int_mul w _
  rw [e1, e2, ← hder hq (t := s), ← hder hq' (t := s')]
  have hs := Picture.step_pos N
  refine (planeDet_pos_iff_of_near (A := step N • deriv (shadowCurves (fun l => L e l) X.1)
    (angleOf (X, s))) (B := step N • deriv (shadowCurves (fun l => L e l) X'.1) (angleOf (X', s')))
    (k := m * step N) (fun σ τ => ?_) (T.edgeVector_near X ⟨hov.1.1, hov.1.2.le⟩)
    (T.edgeVector_near X' ⟨hov.2.1.1, hov.2.1.2.le⟩)
    (mul_lt_mul_of_pos_right (by linarith [T.eps_le, T.eps_pos]) hs)).trans ?_
  · have h1 := T.bounds.frame _ _ _ _ (T.isDoublePair_of_overlap hov) (σ * step N) (τ * step N)
    rw [mul_smul, mul_smul, abs_mul, abs_mul, abs_of_pos hs] at h1
    linarith
  · simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    rw [show ∀ x p q r u : ℝ, x * p * (x * q) - x * r * (x * u) = x * x * (p * q - r * u) from
      fun _ _ _ _ _ => by ring]
    exact mul_pos_iff_of_pos_left (mul_pos hs hs)

/-! ### The numbered drawings -/

omit hP in
/-- The drawing touches the rim only at the ends of the arcs. -/
theorem touchesRimAtEnds_drawing (hv : IsDrawable (m := fun _ : Fin n => N) (v e)) :
    TouchesRimAtEnds hv.drawing (roundDisc (toPlane c) r) := by
  intro f hf
  obtain ⟨q, z, hz⟩ := h.exists_liesAt ((h.inDisc_drawing_iff hA.pair.pos hv f).1 hf)
  have hin : ∀ s, lo q < polygonAngle N z + step N * s → polygonAngle N z + step N * s < hi q →
      toPlane (polygonShadows (v e) (edgeAt (fun _ : Fin n => N) f).1
        (angleOf (edgeAt (fun _ : Fin n => N) f, s))) ∈ interior (roundDisc (toPlane c) r) := by
    intro s h1 h2
    obtain ⟨w, hw⟩ := exists_angleOf_edgeFrom (N := N) (I q) z s
    refine (h.shadow_mem_iff hA.pair.pos e _ _).2.2 ⟨q, ?_⟩
    rw [hz.2.2, hw]
    exact ⟨rfl, -w, by push_cast; linarith, by push_cast; linarith⟩
  constructor
  · rcases eq_or_ne (polygonAngle N z) (lo q) with he | hne
    · obtain ⟨g, hg⟩ := (edgeAt (fun _ : Fin n => N)).surjective (edgeFrom N (I q) (z - 1))
      have hgf : hv.drawing.tail f = hv.drawing.head g := (tail_eq_head_iff hv _ _).2 <| by
        rw [hz.2.2, hg, nextEdge_edgeFrom, sub_add_cancel]
      exact Or.inr ⟨g, ((h.isEntry_iff hv hA hz).2 he).2 g hgf.symm, hgf.symm⟩
    · refine Or.inl ?_
      show Picture.shadowStart (m := fun _ => N) (v e) _ ∈ _
      rw [Picture.shadowStart_eq]
      refine hin 0 ?_ ?_ <;> rw [mul_zero, add_zero]
      exacts [lt_of_le_of_ne hz.1 (Ne.symm hne), hz.2.1]
  · rcases eq_or_ne (polygonAngle N (z + 1 : ℤ)) (hi q) with he | hne
    · obtain ⟨g, hg⟩ := (edgeAt (fun _ : Fin n => N)).surjective (edgeFrom N (I q) (z + 1))
      have hgf : hv.drawing.tail g = hv.drawing.head f := (tail_eq_head_iff hv _ _).2 <| by
        rw [hz.2.2, hg, nextEdge_edgeFrom]
      exact Or.inr ⟨g, ((h.isExit_iff hv hA hz).2 he).2 g hgf, hgf⟩
    · refine Or.inl ?_
      show Picture.shadowStart (m := fun _ => N) (v e) (nextEdge _) ∈ _
      rw [Picture.shadowStart_next_eq]
      refine hin 1 ?_ ?_ <;> rw [mul_one]
      exacts [hz.1.trans_lt (lt_add_of_pos_right _ (Picture.step_pos N)),
        lt_of_le_of_ne (h.succ_le hz) (polygonAngle_succ N z ▸ hne)]

/-- The two ends of an arc are the outer ends of a first and of a last segment. -/
theorem exists_ends (hv : IsDrawable (m := fun _ : Fin n => N) (v e)) (q : Fin a) :
    ∃ f f', MovePlacement.IsEntry hv.drawing (roundDisc (toPlane c) r) f ∧
      MovePlacement.IsExit hv.drawing (roundDisc (toPlane c) r) f' ∧
      MovePlacement.Precedes hv.drawing (roundDisc (toPlane c) r) f f' ∧
      hv.drawing.tail f = toPlane (polygonShadows (v 0) (I q) (lo q)) ∧
      hv.drawing.head f' = toPlane (polygonShadows (v 0) (I q) (hi q)) ∧
      ∃ z, LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z ∧ polygonAngle N z = lo q := by
  obtain ⟨f, z, hz, he⟩ := h.exists_first hA q
  obtain ⟨f', z', hz', he'⟩ := h.exists_last hA q
  have hzz : z ≤ z' := by
    by_contra hlt
    have hmo : polygonAngle N (z' + 1 : ℤ) ≤ polygonAngle N z :=
      (Diagram.polygonAngle_strictMono N).monotone (by exact_mod_cast (by omega : z' + 1 ≤ z))
    linarith [hA.pair.lt q]
  have hag0 : ∀ θ, ¬ InArcs I lo hi (I q) θ →
      polygonShadows (v e) (I q) θ = polygonShadows (v 0) (I q) θ := by
    intro θ hθ
    fin_cases e
    exacts [rfl, (h.agree _ θ hθ).symm]
  refine ⟨f, f', (h.isEntry_iff hv hA hz).2 he, (h.isExit_iff hv hA hz').2 he',
    (h.precedes_iff hv hA hz hz').2 ⟨rfl, hzz⟩, ?_, ?_, z, hz, he⟩
  · obtain ⟨w, hw⟩ := exists_angleOf_edgeFrom (N := N) (I q) z 0
    show Picture.shadowStart (m := fun _ => N) (v e) _ = _
    rw [Picture.shadowStart_eq, hz.2.2, hw, mul_zero, add_zero, he]
    refine congrArg toPlane (((Picture.IsTight.periodic_shadow (I q)).int_mul w _).trans
      (hag0 _ fun ⟨q', hq'⟩ => ?_))
    obtain rfl := hA.pair.disjoint q' q _ _ hq'.onArc (onArc_of_mem ⟨le_rfl, (hA.pair.lt q).le⟩)
    exact PlaneDiagram.not_inArc_left (hA.pair.short q') hq'
  · obtain ⟨w, hw⟩ := exists_angleOf_edgeFrom (N := N) (I q) z' 1
    show Picture.shadowStart (m := fun _ => N) (v e) (nextEdge _) = _
    rw [Picture.shadowStart_next_eq, hz'.2.2, hw, mul_one, ← polygonAngle_succ, he']
    refine congrArg toPlane (((Picture.IsTight.periodic_shadow (I q)).int_mul w _).trans
      (hag0 _ fun ⟨q', hq'⟩ => ?_))
    obtain rfl := hA.pair.disjoint q' q _ _ hq'.onArc (onArc_of_mem ⟨(hA.pair.lt q).le, le_rfl⟩)
    exact PlaneDiagram.not_inArc_right (hA.pair.short q') hq'

/-- An entry is the first segment of its arc. -/
theorem node_of_isEntry {hv : IsDrawable (m := fun _ : Fin n => N) (v e)}
    {f : Fin hv.drawing.numEdges}
    (hf : MovePlacement.IsEntry hv.drawing (roundDisc (toPlane c) r) f) :
    ∃ q z, LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z ∧ polygonAngle N z = lo q := by
  obtain ⟨q, z, hz⟩ := h.exists_liesAt ((h.inDisc_drawing_iff hA.pair.pos hv f).1 hf.1)
  exact ⟨q, z, hz, (h.isEntry_iff hv hA hz).1 hf⟩

omit h hA in
/-- Segments placed at one node are the same. -/
theorem eq_of_liesAt {f f' : Fin hv.drawing.numEdges} {q : Fin a} {z k : ℤ}
    (hf : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z)
    (hf' : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f') q k)
    (he : polygonAngle N z = polygonAngle N k) : f = f' := by
  obtain rfl : z = k := by exact_mod_cast (Diagram.polygonAngle_strictMono N).injective he
  exact (edgeAt _).injective (hf.2.2.trans hf'.2.2.symm)

/-- The arcs of the drawing join the ends of the arcs. -/
theorem joins_iff (hv : IsDrawable (m := fun _ : Fin n => N) (v e)) (p p' : ℝ × ℝ) :
    MovePlacement.Joins hv.drawing (roundDisc (toPlane c) r) p p' ↔
      ∃ q, toPlane (polygonShadows (v 0) (I q) (lo q)) = p ∧
        toPlane (polygonShadows (v 0) (I q) (hi q)) = p' := by
  constructor
  · rintro ⟨f, f', hf, hf', hp, rfl, rfl⟩
    obtain ⟨q, z, hz, he⟩ := h.node_of_isEntry hA hf
    obtain ⟨g, g', -, hg', hgg, htail, hhead, z₀, hz₀, he₀⟩ := h.exists_ends hA hv q
    obtain rfl := eq_of_liesAt hz hz₀ (he.trans he₀.symm)
    refine ⟨q, htail.symm, ?_⟩
    obtain ⟨z', hz', hzf⟩ := h.exists_le_of_precedes hv hA hz hp
    obtain ⟨k, hk, hkl⟩ := h.exists_le_of_precedes hv hA hz hgg
    have e1 := (h.isExit_iff hv hA hzf).1 hf'
    rw [← (h.isExit_iff hv hA hkl).1 hg', polygonAngle_succ, polygonAngle_succ,
      add_left_inj] at e1
    rw [eq_of_liesAt hzf hkl e1]
    exact hhead.symm
  · rintro ⟨q, rfl, rfl⟩
    obtain ⟨f, f', h1, h2, h3, h4, h5, -⟩ := h.exists_ends hA hv q
    exact ⟨f, f', h1, h2, h3, h4, h5⟩

/-- Segments on one arc of the two drawings start together. -/
theorem startsTogether {hv : ∀ e, IsDrawable (m := fun _ : Fin n => N) (v e)}
    {f : Fin (hv 0).drawing.numEdges} {f' : Fin (hv 1).drawing.numEdges} {q : Fin a} {z z' : ℤ}
    (hz : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q z)
    (hz' : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f') q z') :
    MovePlacement.StartsTogether (hv 0).drawing (hv 1).drawing (roundDisc (toPlane c) r) f f' := by
  obtain ⟨x₀, -, h1, -, -, t0, -, k₀, hk₀, he₀⟩ := h.exists_ends hA (hv 0) q
  obtain ⟨x₁, -, h1', -, -, t1, -, k₁, hk₁, he₁⟩ := h.exists_ends hA (hv 1) q
  have hfirst : ∀ {e} {hv : IsDrawable (m := fun _ : Fin n => N) (v e)}
      {g g' : Fin hv.drawing.numEdges} {k k' : ℤ},
      LiesAt I lo hi (edgeAt (fun _ : Fin n => N) g) q k → polygonAngle N k = lo q →
      LiesAt I lo hi (edgeAt (fun _ : Fin n => N) g') q k' →
      MovePlacement.Precedes hv.drawing (roundDisc (toPlane c) r) g g' := by
    intro e hv g g' k k' hk he hk'
    refine (h.precedes_iff hv hA hk hk').2 ⟨rfl, ?_⟩
    have := (Diagram.polygonAngle_strictMono N).le_iff_le.1 (he.trans_le hk'.1)
    exact_mod_cast this
  exact ⟨x₀, x₁, h1, h1', t0.trans t1.symm, hfirst hk₀ he₀ hz, hfirst hk₁ he₁ hz'⟩

include hP

/-- The numbered crossings in the disc are as many as those on the arcs, and are at them. -/
theorem crossings_inside {hv : IsDrawable (m := fun _ : Fin n => N) (v e)}
    {σ : Equiv.Perm (Fin hv.drawing.numCrossings)} {m : ℕ} (hle : m ≤ hv.drawing.numCrossings)
    (hm : ∀ x, m ≤ (σ x : ℕ) ↔
      IsArcEdge I lo hi (edgeAt (fun _ : Fin n => N) (hv.drawing.overEdge x))) :
    hv.drawing.numCrossings = m + (arcCrossings (D e) I lo hi).ncard ∧
      (∀ j : Fin hv.drawing.numCrossings, m ≤ (j : ℕ) →
        ∃ y ∈ arcCrossings (D e) I lo hi, CrossesAt I lo hi hv (σ.symm j) y) ∧
      ∀ y ∈ arcCrossings (D e) I lo hi, ∃ j : Fin hv.drawing.numCrossings,
        m ≤ (j : ℕ) ∧ CrossesAt I lo hi hv (σ.symm j) y := by
  have hin : ∀ j : Fin hv.drawing.numCrossings, m ≤ (j : ℕ) →
      ∃ y ∈ arcCrossings (D e) I lo hi, CrossesAt I lo hi hv (σ.symm j) y := fun j hj =>
    h.exists_crossesAt hP ((hm _).1 (by rwa [Equiv.apply_symm_apply]))
  have hget : ∀ y ∈ arcCrossings (D e) I lo hi, ∃ j : Fin hv.drawing.numCrossings,
      m ≤ (j : ℕ) ∧ CrossesAt I lo hi hv (σ.symm j) y := fun y hy => by
    obtain ⟨x, hx⟩ := h.exists_crossing_of_mem hP (hv := hv) hy
    obtain ⟨z, _, _, _, _, hq, _⟩ := id hx
    exact ⟨σ x, (hm x).2 (h.isArcEdge_of_liesAt hq), by rwa [Equiv.symm_apply_apply]⟩
  refine ⟨?_, hin, hget⟩
  have h1 : ({j | m ≤ (j : ℕ)} : Set (Fin hv.drawing.numCrossings)).ncard =
      hv.drawing.numCrossings - m := by
    rw [← Nat.card_fin (hv.drawing.numCrossings - m), ← Nat.card_coe_set_eq]
    refine Nat.card_congr ⟨fun j => ⟨(j.1 : ℕ) - m, by
        have h0 : m ≤ (j.1 : ℕ) := j.2
        have := j.1.2
        omega⟩,
      fun i => ⟨⟨m + i, by omega⟩, Nat.le_add_right m i⟩, fun j => ?_, fun i => ?_⟩
    · exact Subtype.ext (Fin.ext (by
        have h0 : m ≤ (j.1 : ℕ) := j.2
        simp
        omega))
    · exact Fin.ext (by simp)
  choose g hg hgc using hin
  have h2 : ({j | m ≤ (j : ℕ)} : Set (Fin hv.drawing.numCrossings)).ncard =
      (arcCrossings (D e) I lo hi).ncard := by
    refine Set.ncard_congr (fun j hj => g j hj) (fun j hj => hg j hj)
      (fun j k hj hk he => ?_) fun y hy => ?_
    · exact σ.symm.injective (crossesAt_left_unique (hgc j hj) (he ▸ hgc k hk))
    · obtain ⟨j, hj, hjy⟩ := hget y hy
      exact ⟨j, hj, h.crossesAt_right_unique hA (hgc j hj) hjy⟩
  omega

/-- A numbered drawing has the shape of a side of the move. -/
theorem isMoveShape {hv : IsDrawable (m := fun _ : Fin n => N) (v e)}
    {σ : Equiv.Perm (Fin hv.drawing.numCrossings)} {m : ℕ} (hle : m ≤ hv.drawing.numCrossings)
    (hm : ∀ x, m ≤ (σ x : ℕ) ↔
      IsArcEdge I lo hi (edgeAt (fun _ : Fin n => N) (hv.drawing.overEdge x))) :
    IsMoveShape (renumber hv.drawing σ) (roundDisc (toPlane c) r) m a
      (arcCrossings (D e) I lo hi).ncard := by
  obtain ⟨hcount, hin, -⟩ := h.crossings_inside hA hP hle hm
  refine ⟨hcount, ?_, fun f hf => ?_, fun ha j hj hs => ?_, fun ha j k hj hk hs => ?_⟩
  · choose fst _ hfst _ _ _ _ z hz he using h.exists_ends hA hv
    rw [← Nat.card_fin a]
    refine (congrArg Set.ncard ?_).trans (Set.ncard_range_of_injective (f := fst) ?_)
    · refine Set.ext fun f => ⟨fun hf => ?_, by rintro ⟨q, rfl⟩; exact hfst q⟩
      obtain ⟨q, k, hk, hke⟩ := h.node_of_isEntry hA (hv := hv) hf
      exact ⟨q, eq_of_liesAt (hz q) hk ((he q).trans hke.symm)⟩
    · intro q q' heq
      exact (h.liesAt_unique hA (hz q) (heq ▸ hz q')).1
  · obtain ⟨q, z, hz⟩ := h.exists_liesAt ((h.inDisc_drawing_iff hA.pair.pos hv f).1 hf)
    obtain ⟨x, _, hx, -, -, -, -, z₀, hz₀, -⟩ := h.exists_ends hA hv q
    exact ⟨x, hx, (h.sameArc_iff hv hA hz₀ hz).2 rfl⟩
  · obtain ⟨y, hy, z, z', _, _, -, hq, -, hq', -⟩ := hin j hj
    exact hA.apart ha e y hy ((h.sameArc_iff hv hA hq hq').1 hs)
  · obtain ⟨y, hy, hyc⟩ := hin j hj
    obtain ⟨y', hy', hyc'⟩ := hin k hk
    obtain ⟨_, _, _, _, -, o₁, -, u₁, -⟩ := id hyc
    obtain ⟨_, _, _, _, -, o₂, -, u₂, -⟩ := id hyc'
    replace hs := hs.imp
      (And.imp (h.sameArc_iff hv hA o₁ o₂).1 (h.sameArc_iff hv hA u₁ u₂).1)
      (And.imp (h.sameArc_iff hv hA o₁ u₂).1 (h.sameArc_iff hv hA u₁ o₂).1)
    obtain ⟨T, M, B, X, Y, Z, n1, n2, n3, hset, -⟩ := hA.third ha
    suffices y = y' from σ.symm.injective (crossesAt_left_unique hyc (this ▸ hyc'))
    rw [hset] at hy hy'
    simp only [mem_insert_iff, mem_singleton_iff] at hy hy'
    rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> grind

omit h hA hP in
/-- Different crossings have different segments, on either side. -/
theorem branch_ne {x x' : Fin hv.drawing.numCrossings} (hx : x ≠ x') (b b' : Bool) :
    (bif b then hv.drawing.overEdge x else hv.drawing.underEdge x) ≠
      bif b' then hv.drawing.overEdge x' else hv.drawing.underEdge x' :=
  fun he => hx <| by
    have hinj := hv.drawing.crossing_injective
    cases b <;> cases b'
    · exact Sum.inr_injective (hinj (a₁ := .inr x) (a₂ := .inr x') he)
    · exact absurd (hinj (a₁ := .inr x) (a₂ := .inl x') he) Sum.inr_ne_inl
    · exact absurd (hinj (a₁ := .inl x) (a₂ := .inr x') he) Sum.inl_ne_inr
    · exact Sum.inl_injective (hinj (a₁ := .inl x) (a₂ := .inl x') he)

omit hP in
/-- The order of two branches on one arc is that of their parameters. -/
theorem precedes_iff_lt {f f' : Fin hv.drawing.numEdges} (hne : f ≠ f') {q : Fin a} {k k' : ℤ}
    {s t : ℝ} (hk : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f) q k)
    (hk' : LiesAt I lo hi (edgeAt (fun _ : Fin n => N) f') q k') (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    MovePlacement.Precedes hv.drawing (roundDisc (toPlane c) r) f f' ↔
      polygonAngle N k + step N * s < polygonAngle N k' + step N * t := by
  rw [h.precedes_iff hv hA hk hk', node_le_iff_lt (N := N)
    (fun he => hne ((edgeAt _).injective (hk.2.2.trans (by rw [he, ← hk'.2.2])))) hs ht]
  exact and_iff_right rfl

/-- **The shape of a step.**  The numbered drawings differ in the disc as the sides of a positive
move differ. -/
theorem isStepShape {hv : ∀ e, IsDrawable (m := fun _ : Fin n => N) (v e)}
    {σ : ∀ e, Equiv.Perm (Fin (hv e).drawing.numCrossings)} {m : ℕ}
    (hag : AgreeOutside (renumber (hv 0).drawing (σ 0)) (renumber (hv 1).drawing (σ 1))
      (roundDisc (toPlane c) r) m)
    (hm : ∀ e x, m ≤ (σ e x : ℕ) ↔
      IsArcEdge I lo hi (edgeAt (fun _ : Fin n => N) ((hv e).drawing.overEdge x))) :
    MovePlacement.IsStepShape (renumber (hv 0).drawing (σ 0)) (renumber (hv 1).drawing (σ 1))
      (roundDisc (toPlane c) r) m := by
  have hle : ∀ e, m ≤ (hv e).drawing.numCrossings :=
    Fin.forall_fin_two.2 ⟨hag.2.2.2.2.2.1.1, hag.2.2.2.2.2.2.1.1⟩
  have hcr := fun e => h.crossings_inside hA hP (hle e) (hm e)
  refine ⟨a, _, _, hA.kind, h.isMoveShape hA hP (hle 0) (hm 0), h.isMoveShape hA hP (hle 1) (hm 1),
    fun p p' => (h.joins_iff hA (hv 0) p p').trans (h.joins_iff hA (hv 1) p p').symm,
    fun ha => ?_, fun ha => ?_⟩
  · have hsec : ∀ e (j k : Fin (hv e).drawing.numCrossings), m ≤ (j : ℕ) → m ≤ (k : ℕ) →
        SameArc (hv e).drawing (roundDisc (toPlane c) r) ((hv e).drawing.overEdge ((σ e).symm j))
          ((hv e).drawing.overEdge ((σ e).symm k)) := fun e j k hj hk => by
      obtain ⟨y, hy, _, _, _, _, -, hz, -, -, -⟩ := (hcr e).2.1 j hj
      obtain ⟨y', hy', _, _, _, _, -, hz', -, -, -⟩ := (hcr e).2.1 k hk
      exact (h.sameArc_iff (hv e) hA hz hz').2 (hA.second ha e y hy y' hy')
    exact ⟨hsec 0, hsec 1⟩
  · obtain ⟨T, M, B, X, Y, Z, n1, n2, n3, hset, hsign, o1, o2, o3⟩ := hA.third ha
    choose x hxm hx using fun e => (hcr e).2.2 ((T, (X e).1), M, (X e).2) (by simp [hset e])
    choose y hym hy using fun e => (hcr e).2.2 ((T, (Y e).1), B, (Y e).2) (by simp [hset e])
    choose z hzm hz using fun e => (hcr e).2.2 ((M, (Z e).1), B, (Z e).2) (by simp [hset e])
    have d1 := h.det_pos_iff hP (hx 0)
    have d2 := h.det_pos_iff hP (hy 0)
    have d3 := h.det_pos_iff hP (hz 0)
    choose xo xu xs xs' xov lxo exo lxu exu using hx
    choose yo yu ys ys' yov lyo eyo lyu eyu using hy
    choose zo zu zs zs' zov lzo ezo lzu ezu using hz
    have hne : ∀ e, (σ e).symm (x e) ≠ (σ e).symm (y e) ∧ (σ e).symm (x e) ≠ (σ e).symm (z e) ∧
        (σ e).symm (y e) ≠ (σ e).symm (z e) := fun e => by
      refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
      · exact n3 (h.liesAt_unique hA (lxu e) (he ▸ lyu e)).1
      · exact n1 (h.liesAt_unique hA (lxo e) (he ▸ lzo e)).1
      · exact n1 (h.liesAt_unique hA (lyo e) (he ▸ lzo e)).1
    have hlay : ∀ e, MovePlacement.IsLayered (renumber (hv e).drawing (σ e))
        (roundDisc (toPlane c) r) m (x e) (y e) (z e) := fun e =>
      ⟨⟨hxm e, hym e, hzm e⟩, fun he => (hne e).1 (congrArg _ he),
        fun he => (hne e).2.1 (congrArg _ he), fun he => (hne e).2.2 (congrArg _ he),
        (h.sameArc_iff (hv e) hA (lxo e) (lyo e)).2 rfl,
        (h.sameArc_iff (hv e) hA (lxu e) (lzo e)).2 rfl,
        (h.sameArc_iff (hv e) hA (lyu e) (lzu e)).2 rfl⟩
    refine ⟨x 0, y 0, z 0, x 1, y 1, z 1, hlay 0, hlay 1,
      h.startsTogether hA (hv := hv) (lxo 0) (lxo 1),
      h.startsTogether hA (hv := hv) (lxu 0) (lxu 1),
      h.startsTogether hA (hv := hv) (lyu 0) (lyu 1), ?_, ?_, ?_, ?_⟩
    · simp only [CyclicThird.IsPositiveSigns, MovePlacement.crossingDet] at hsign ⊢
      rw [d1, d2, d3]
      exact hsign
    · refine (h.precedes_iff_lt hA (branch_ne (hne 0).1 true true) (lxo 0) (lyo 0) (xov 0).1
        (yov 0).1).trans (Iff.trans ?_ (h.precedes_iff_lt hA (branch_ne (hne 1).1.symm true true)
          (lyo 1) (lxo 1) (yov 1).1 (xov 1).1).symm)
      simp only [← exo, ← eyo]
      rcases o1 with ⟨p, p'⟩ | ⟨p, p'⟩
      exacts [iff_of_true p p', iff_of_false p.not_gt p'.not_gt]
    · refine (h.precedes_iff_lt hA (branch_ne (hne 0).2.1 false true) (lxu 0) (lzo 0) (xov 0).2.1
        (zov 0).1).trans (Iff.trans ?_ (h.precedes_iff_lt hA (branch_ne (hne 1).2.1.symm true false)
          (lzo 1) (lxu 1) (zov 1).1 (xov 1).2.1).symm)
      simp only [← exu, ← ezo]
      rcases o2 with ⟨p, p'⟩ | ⟨p, p'⟩
      exacts [iff_of_true p p', iff_of_false p.not_gt p'.not_gt]
    · refine (h.precedes_iff_lt hA (branch_ne (hne 0).2.2 false false) (lyu 0) (lzu 0) (yov 0).2.1
        (zov 0).2.1).trans (Iff.trans ?_ (h.precedes_iff_lt hA
          (branch_ne (hne 1).2.2.symm false false) (lzu 1) (lyu 1) (zov 1).2.1 (yov 1).2.1).symm)
      simp only [← eyu, ← ezu]
      rcases o3 with ⟨p, p'⟩ | ⟨p, p'⟩
      exacts [iff_of_true p p', iff_of_false p.not_gt p'.not_gt]

end IsRimPolygon

end FloerLinks.MoveStep

end
