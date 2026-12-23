/-
Flags of the real plane as points of the circle, and crossing paths in the disc.
-/
import Canon.Lemmas.FockGoncharov.Transition.Polygon
import Canon.Lemmas.Topology.TriangleCrossing

/-!
# The circle of flags

A line of the real plane gives the point of the unit circle at twice its angle.  The orientation
of three such points is the product of the three minors, so positive frames give points in the
cyclic order.  Two paths in the disc whose ends on the circle separate each other meet.

## Main definitions and statements

* `FockGoncharov.flagPoint`: the point of a flag of the plane.
* `FockGoncharov.IsPosTriple.orient_pos`: positive frames give positively oriented points.
* `FockGoncharov.exists_eq_of_linked`: linked paths in the disc meet.
-/

open Set Matrix

noncomputable section

namespace FockGoncharov

/-- Twice the signed area of a triangle in the plane. -/
def orient (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

theorem orient_rotate (p q r : ℝ × ℝ) : orient q r p = orient p q r := by
  unfold orient
  ring

theorem orient_swap (p q r : ℝ × ℝ) : orient q p r = -orient p q r := by
  unfold orient
  ring

theorem orient_swap' (p q r : ℝ × ℝ) : orient p r q = -orient p q r := by
  unfold orient
  ring

theorem orient_self (p q : ℝ × ℝ) : orient p q p = 0 ∧ orient p q q = 0 ∧ orient p p q = 0 := by
  unfold orient
  exact ⟨by ring, by ring, by ring⟩

/-- The orientation is affine in the last point. -/
theorem orient_sum (p q : ℝ × ℝ) {w : Fin 3 → ℝ} (hw : w 0 + w 1 + w 2 = 1)
    (x : Fin 3 → ℝ × ℝ) : orient p q (∑ i, w i • x i) = ∑ i, w i * orient p q (x i) := by
  simp only [orient, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  linear_combination ((q.1 - p.1) * p.2 - (q.2 - p.2) * p.1) * hw

/-! ### The point of a line -/

/-- The point of the circle at twice the angle of a vector. -/
def doubleAngle (v : ℝ × ℝ) : ℝ × ℝ :=
  ((v.1 ^ 2 - v.2 ^ 2) / (v.1 ^ 2 + v.2 ^ 2), 2 * v.1 * v.2 / (v.1 ^ 2 + v.2 ^ 2))

theorem sq_add_sq_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  rcases ne_or_eq v.1 0 with h | h
  · positivity
  · have : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
    positivity

theorem doubleAngle_smul {s : ℝ} (hs : s ≠ 0) (v : ℝ × ℝ) :
    doubleAngle (s • v) = doubleAngle v := by
  have h : ∀ A B : ℝ, s ^ 2 * A / (s ^ 2 * B) = A / B :=
    fun A B => mul_div_mul_left _ _ (pow_ne_zero _ hs)
  refine Prod.ext ?_ ?_
  · simp only [doubleAngle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact Eq.trans (by congr 1 <;> ring) (h _ _)
  · simp only [doubleAngle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact Eq.trans (by congr 1 <;> ring) (h _ _)

theorem sq_add_sq_doubleAngle {v : ℝ × ℝ} (hv : v ≠ 0) :
    (doubleAngle v).1 ^ 2 + (doubleAngle v).2 ^ 2 = 1 := by
  have := sq_add_sq_pos hv
  simp only [doubleAngle]
  field_simp
  ring

theorem orient_doubleAngle {u v w : ℝ × ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    orient (doubleAngle u) (doubleAngle v) (doubleAngle w) =
      4 * (u.1 * v.2 - u.2 * v.1) * (v.1 * w.2 - v.2 * w.1) * (u.1 * w.2 - u.2 * w.1) /
        ((u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2)) := by
  have := sq_add_sq_pos hu
  have := sq_add_sq_pos hv
  have := sq_add_sq_pos hw
  simp only [orient, doubleAngle]
  field_simp
  ring

/-- The first vector of a frame of the plane. -/
def firstVec (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ := (C 0 0, C 1 0)

/-- The point of the circle of a flag of the plane. -/
def flagPoint (H : Flag ℝ 2) : ℝ × ℝ :=
  doubleAngle (firstVec (Quotient.out H : GL (Fin 2) ℝ))

theorem firstVec_ne_zero {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.det ≠ 0) : firstVec C ≠ 0 := by
  intro h
  simp only [firstVec, Prod.mk_eq_zero] at h
  exact hC (by rw [Matrix.det_fin_two, h.1, h.2]; ring)

theorem sq_add_sq_flagPoint (H : Flag ℝ 2) :
    (flagPoint H).1 ^ 2 + (flagPoint H).2 ^ 2 = 1 :=
  sq_add_sq_doubleAngle (firstVec_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _))

/-- The point of a flag from any of its frames. -/
theorem flagPoint_eq {C : Matrix (Fin 2) (Fin 2) ℝ} {H : Flag ℝ 2} (h : IsFrameOf C H) :
    flagPoint H = doubleAngle (firstVec C) := by
  obtain ⟨g, rfl, rfl⟩ := h
  set o : GL (Fin 2) ℝ := Quotient.out (g : Flag ℝ 2)
  have hmem : o⁻¹ * g ∈ HigherTeichmuller.borelUpper 2 ℝ :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  set U : Matrix (Fin 2) (Fin 2) ℝ := ((o⁻¹ * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  have hU : U 1 0 = 0 := hmem (show (0 : Fin 2) < 1 by decide)
  have hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = (o : Matrix (Fin 2) (Fin 2) ℝ) * U := by
    rw [← Units.val_mul, mul_inv_cancel_left]
  have hs : U 0 0 ≠ 0 := fun h0 => Matrix.GeneralLinearGroup.det_ne_zero (o⁻¹ * g) (by
    show U.det = 0
    rw [Matrix.det_fin_two, h0, hU]
    ring)
  rw [flagPoint, ← doubleAngle_smul hs]
  congr 1
  simp only [firstVec, hg, Matrix.mul_apply, Fin.sum_univ_two, hU, Prod.smul_mk, smul_eq_mul]
  ext <;> ring

theorem frameMinor_two (g : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) :
    frameMinor g 1 1 0 = g 0 0 0 * g 1 1 0 - g 0 1 0 * g 1 0 0 ∧
      frameMinor g 1 0 1 = g 0 0 0 * g 2 1 0 - g 0 1 0 * g 2 0 0 ∧
      frameMinor g 0 1 1 = g 1 0 0 * g 2 1 0 - g 1 1 0 * g 2 0 0 := by
  simp [frameMinor, prefixCols, colVec, rowsDet, rowsMatrix, Matrix.det_fin_two]

/-- **Positive frames give positively oriented points.** -/
theorem IsPosTriple.orient_pos {ε : ℝ} (hε : ε ≠ 0) {A B C : Matrix (Fin 2) (Fin 2) ℝ}
    {HA HB HC : Flag ℝ 2} (hA : IsFrameOf A HA) (hB : IsFrameOf B HB) (hC : IsFrameOf C HC)
    (h : IsPosTriple {r : ℝ | 0 < r} ε A B C) :
    0 < ε * orient (flagPoint HA) (flagPoint HB) (flagPoint HC) := by
  obtain ⟨e₁, e₂, e₃⟩ := frameMinor_two ![A, B, C]
  have h₁ : 0 < frameMinor ![A, B, C] 1 1 0 / ε := h 1 1 0 rfl
  have h₂ : 0 < frameMinor ![A, B, C] 1 0 1 / ε := h 1 0 1 rfl
  have h₃ : 0 < frameMinor ![A, B, C] 0 1 1 / ε := h 0 1 1 rfl
  have ne : ∀ {X : Matrix (Fin 2) (Fin 2) ℝ} {H : Flag ℝ 2}, IsFrameOf X H → firstVec X ≠ 0 := by
    rintro X H ⟨g, rfl, -⟩
    exact firstVec_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero _)
  have := sq_add_sq_pos (ne hA)
  have := sq_add_sq_pos (ne hB)
  have := sq_add_sq_pos (ne hC)
  rw [flagPoint_eq hA, flagPoint_eq hB, flagPoint_eq hC,
    orient_doubleAngle (ne hA) (ne hB) (ne hC), ← mul_div_assoc]
  refine div_pos ?_ (by positivity)
  have e : ∀ a b c : ℝ, ε * (4 * a * b * c) = 4 * ε ^ 4 * ((a / ε) * (b / ε) * (c / ε)) :=
    fun a b c => by field_simp
  rw [e]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e₁ e₂ e₃
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [e₃] at h₃
  simp only [firstVec]
  positivity

/-! ### Paths in the disc -/

/-- Two paths in the disc whose ends on the circle separate each other meet inside. -/
theorem exists_eq_of_linked_aux {p q : ℝ → ℝ × ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hq : ContinuousOn q (Icc 0 1))
    (hpi : ∀ t ∈ Ioo (0 : ℝ) 1, (p t).1 ^ 2 + (p t).2 ^ 2 < 1)
    (hqi : ∀ t ∈ Ioo (0 : ℝ) 1, (q t).1 ^ 2 + (q t).2 ^ 2 < 1)
    (p0 : (p 0).1 ^ 2 + (p 0).2 ^ 2 = 1) (p1 : (p 1).1 ^ 2 + (p 1).2 ^ 2 = 1)
    (q0 : (q 0).1 ^ 2 + (q 0).2 ^ 2 = 1) (q1 : (q 1).1 ^ 2 + (q 1).2 ^ 2 = 1)
    (hflat : (p 0).2 = (p 1).2) (hlt : (p 0).1 < (p 1).1)
    (h0 : (q 0).2 < (p 0).2) (h1 : (p 0).2 < (q 1).2) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, p s = q t := by
  have cases01 : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → u = 0 ∨ u = 1 ∨ u ∈ Ioo (0 : ℝ) 1 := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases hu.2.eq_or_lt with h' | h'
      exacts [Or.inr (Or.inl h'), Or.inr (Or.inr ⟨h, h'⟩)]
  have le1 : ∀ {r : ℝ → ℝ × ℝ}, (∀ t ∈ Ioo (0 : ℝ) 1, (r t).1 ^ 2 + (r t).2 ^ 2 < 1) →
      (r 0).1 ^ 2 + (r 0).2 ^ 2 = 1 → (r 1).1 ^ 2 + (r 1).2 ^ 2 = 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, (r t).1 ^ 2 + (r t).2 ^ 2 ≤ 1 := by
    intro r hr r0 r1 t ht
    rcases cases01 ht with rfl | rfl | ht
    exacts [r0.le, r1.le, (hr t ht).le]
  have hmid : (p 0).1 = -(p 1).1 := by
    have : ((p 0).1 - (p 1).1) * ((p 0).1 + (p 1).1) = 0 := by
      rw [← hflat] at p1
      linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have hh : -1 < (p 0).2 ∧ (p 0).2 < 1 := by
    constructor <;> nlinarith
  -- the two rays outside the disc
  have out : ∀ (a w : ℝ × ℝ), a.1 ^ 2 + a.2 ^ 2 = 1 → w.2 ≠ 0 → 0 ≤ a.1 * w.1 + a.2 * w.2 →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → p s ≠ a + r • w := by
    intro a w ha hw hdot s hs r hr e
    have h := le1 hpi p0 p1 s hs
    rw [e] at h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
    have : 0 < (r * w.2) ^ 2 := by positivity
    nlinarith [sq_nonneg (r * w.1), mul_nonneg hr.le hdot]
  obtain ⟨w, hw, hwd⟩ : ∃ w : ℝ × ℝ, w.2 < 0 ∧ 0 ≤ (q 0).1 * w.1 + (q 0).2 * w.2 := by
    rcases le_or_gt (q 0).2 0 with h | h
    · exact ⟨(0, -1), by norm_num, by simpa using h⟩
    · have : (q 0).1 ≠ 0 := fun e => by rw [e] at q0; nlinarith
      exact ⟨((q 0).2 / (q 0).1, -1), by norm_num, le_of_eq (by field_simp; ring)⟩
  obtain ⟨w', hw', hwd'⟩ : ∃ w : ℝ × ℝ, 0 < w.2 ∧ 0 ≤ (q 1).1 * w.1 + (q 1).2 * w.2 := by
    rcases le_or_gt 0 (q 1).2 with h | h
    · exact ⟨(0, 1), by norm_num, by simpa using h⟩
    · have : (q 1).1 ≠ 0 := fun e => by rw [e] at q1; nlinarith
      exact ⟨(-(q 1).2 / (q 1).1, 1), by norm_num, le_of_eq (by field_simp; ring)⟩
  obtain ⟨s, hs, t, ht, e⟩ := Skein.Punctured.exists_eq_of_crossing_of_rays hp hq hflat h0 h1
    (fun t ht ht' => by
      have := le1 hqi q0 q1 t ht
      rw [ht'] at this
      constructor <;> nlinarith) hw hw' (out _ _ q0 hw.ne hwd) (out _ _ q1 hw'.ne' hwd')
  rcases cases01 ht with rfl | rfl | ht'
  · rcases cases01 hs with rfl | rfl | hs'
    · exact absurd (e ▸ rfl : (q 0).2 = (p 0).2) h0.ne
    · exact absurd ((congrArg Prod.snd e).symm.trans hflat.symm) h0.ne
    · have := hpi s hs'
      rw [e, q0] at this
      exact absurd this (lt_irrefl _)
  · rcases cases01 hs with rfl | rfl | hs'
    · exact absurd (congrArg Prod.snd e) h1.ne
    · exact absurd (hflat.trans (congrArg Prod.snd e)) h1.ne
    · have := hpi s hs'
      rw [e, q1] at this
      exact absurd this (lt_irrefl _)
  · rcases cases01 hs with rfl | rfl | hs'
    · have := hqi t ht'
      rw [← e, p0] at this
      exact absurd this (lt_irrefl _)
    · have := hqi t ht'
      rw [← e, p1] at this
      exact absurd this (lt_irrefl _)
    · exact ⟨s, hs', t, ht', e⟩

/-- **Linked paths in the disc meet.** -/
theorem exists_eq_of_linked {p q : ℝ → ℝ × ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hq : ContinuousOn q (Icc 0 1))
    (hpi : ∀ t ∈ Ioo (0 : ℝ) 1, (p t).1 ^ 2 + (p t).2 ^ 2 < 1)
    (hqi : ∀ t ∈ Ioo (0 : ℝ) 1, (q t).1 ^ 2 + (q t).2 ^ 2 < 1)
    (p0 : (p 0).1 ^ 2 + (p 0).2 ^ 2 = 1) (p1 : (p 1).1 ^ 2 + (p 1).2 ^ 2 = 1)
    (q0 : (q 0).1 ^ 2 + (q 0).2 ^ 2 = 1) (q1 : (q 1).1 ^ 2 + (q 1).2 ^ 2 = 1)
    (h : orient (p 0) (p 1) (q 0) * orient (p 0) (p 1) (q 1) < 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, p s = q t := by
  wlog h0 : orient (p 0) (p 1) (q 0) < 0 generalizing q
  · have hmem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 :=
      fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨s, hs, t, ht, e⟩ := this (q := fun t => q (1 - t))
      (hq.comp (continuousOn_const.sub continuousOn_id) fun t ht => hmem ht)
      (fun t ht => hqi _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simpa using q1)
      (by simpa using q0) (by simpa [mul_comm] using h) (by
        simp only [sub_zero]
        nlinarith [not_lt.1 h0])
    exact ⟨s, hs, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, e⟩
  have hne : p 1 - p 0 ≠ 0 := by
    intro e
    rw [sub_eq_zero] at e
    rw [e, (orient_self _ _).2.2, zero_mul] at h
    exact lt_irrefl _ h
  set D := Real.sqrt ((p 1 - p 0).1 ^ 2 + (p 1 - p 0).2 ^ 2) with hD
  have hD0 : 0 < D := Real.sqrt_pos.2 (sq_add_sq_pos hne)
  have hD2 : D ^ 2 = (p 1 - p 0).1 ^ 2 + (p 1 - p 0).2 ^ 2 := Real.sq_sqrt (sq_add_sq_pos hne).le
  set d := p 1 - p 0
  let R : ℝ × ℝ → ℝ × ℝ := fun z =>
    ((d.1 * z.1 + d.2 * z.2) / D, (d.1 * z.2 - d.2 * z.1) / D)
  have hR : Continuous R := by fun_prop
  have hnorm : ∀ z, (R z).1 ^ 2 + (R z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := fun z => by
    simp only [R]
    field_simp
    linear_combination (-(z.1 ^ 2 + z.2 ^ 2)) * hD2
  have hinj : ∀ z z', R z = R z' → z = z' := fun z z' e => by
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    simp only [R] at h1 h2
    field_simp at h1 h2
    have := sq_add_sq_pos hne
    refine Prod.ext (mul_left_cancel₀ this.ne' ?_) (mul_left_cancel₀ this.ne' ?_)
    · linear_combination d.1 * h1 - d.2 * h2
    · linear_combination d.2 * h1 + d.1 * h2
  have hor : ∀ z, (R z).2 - (R (p 0)).2 = orient (p 0) (p 1) z / D := fun z => by
    simp only [R, orient, d, Prod.fst_sub, Prod.snd_sub]
    field_simp
    ring
  have h1 : 0 < orient (p 0) (p 1) (q 1) := by
    by_contra h'
    nlinarith [not_lt.1 h']
  obtain ⟨s, hs, t, ht, e⟩ := exists_eq_of_linked_aux (p := R ∘ p) (q := R ∘ q)
    (hR.comp_continuousOn hp) (hR.comp_continuousOn hq)
    (fun t ht => by simpa [hnorm] using hpi t ht) (fun t ht => by simpa [hnorm] using hqi t ht)
    (by simpa [hnorm] using p0) (by simpa [hnorm] using p1)
    (by simpa [hnorm] using q0) (by simpa [hnorm] using q1)
    (by
      have := hor (p 1)
      rw [(orient_self _ _).2.1, zero_div] at this
      exact (sub_eq_zero.1 this).symm)
    (by
      simp only [Function.comp, R, d, Prod.fst_sub, Prod.snd_sub]
      rw [div_lt_div_iff_of_pos_right hD0]
      have := sq_add_sq_pos hne
      simp only [d, Prod.fst_sub, Prod.snd_sub] at this
      nlinarith)
    (by
      have := hor (q 0)
      have : orient (p 0) (p 1) (q 0) / D < 0 := div_neg_of_neg_of_pos h0 hD0
      simp only [Function.comp]
      linarith)
    (by
      have := hor (q 1)
      have : 0 < orient (p 0) (p 1) (q 1) / D := div_pos h1 hD0
      simp only [Function.comp]
      linarith)
  exact ⟨s, hs, t, ht, hinj _ _ e⟩

end FockGoncharov
