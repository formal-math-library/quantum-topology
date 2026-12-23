/-
The solid torus with an annulus that winds twice around it is a twisted interval bundle.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.WindingAnnulus
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The twisted interval bundle over the Möbius band

Seen as a square, the disc is made of parallel segments between two opposite sides.  After half a
turn the segments return in the opposite direction, so they make the solid torus a twisted interval
bundle, and their ends form one annulus, which winds twice around it.

## Main results

* `FurtherTheory.exists_segments_windingAnnulus_two`.
-/

open Set Metric Topology TopManifold Manifold3
open scoped ComplexConjugate

namespace FurtherTheory

/-- A radial homeomorphism of the plane takes the square onto the disc. -/
theorem exists_square_homeomorph_disc : ∃ e : ℂ ≃ₜ ℂ, (∀ w, e (-w) = -e w) ∧
    (∀ w, ‖e w‖ ≤ 1 ↔ |w.re| ≤ 1 ∧ |w.im| ≤ 1) ∧ (∀ w, ‖e w‖ < 1 ↔ |w.re| < 1 ∧ |w.im| < 1) ∧
    ∀ w, ∃ c : ℝ, e w = c * w := by
  let Q : Set ℂ := Icc (-1) 1 ×ℂ Icc (-1) 1
  have hQ : ∀ w, w ∈ Q ↔ |w.re| ≤ 1 ∧ |w.im| ≤ 1 := fun w => by
    simp [Q, Complex.mem_reProdIm, abs_le]
  have hi : ∀ w, w ∈ interior Q ↔ |w.re| < 1 ∧ |w.im| < 1 := fun w => by
    simp [Q, Complex.interior_reProdIm, Complex.mem_reProdIm, abs_lt]
  have hc : Convex ℝ Q := ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)
  have h0 : Q ∈ 𝓝 0 := mem_interior_iff_mem_nhds.1 ((hi 0).2 (by simp))
  have hcl : IsClosed Q := isClosed_Icc.reProdIm isClosed_Icc
  have hb : Bornology.IsVonNBounded ℝ Q := NormedSpace.isVonNBounded_of_isBounded ℝ
    ((isCompact_Icc.reProdIm isCompact_Icc).isBounded)
  have h0' : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := closedBall_mem_nhds _ one_pos
  have hb' : Bornology.IsVonNBounded ℝ (closedBall (0 : ℂ) 1) :=
    NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall
  let e := gaugeRescaleHomeomorph Q (closedBall 0 1) hc h0 hb (convex_closedBall _ _) h0' hb'
  have he : ∀ w, e w = (gauge Q w / gauge (closedBall (0 : ℂ) 1) w) • w := fun w => rfl
  have hnorm : ∀ w, ‖e w‖ = gauge Q w := fun w => by
    have := gauge_gaugeRescale Q (absorbent_nhds_zero h0') hb' w
    rwa [gauge_closedBall zero_le_one, div_one] at this
  refine ⟨e, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ⟨_, he w⟩⟩
  · rw [he, he, gauge_neg fun x hx => (hQ _).2 (by simpa using (hQ x).1 hx),
      gauge_neg fun x hx => by simpa using hx, smul_neg]
  · rw [hnorm, gauge_le_one_iff_mem_closure hc h0, hcl.closure_eq, hQ]
  · rw [hnorm, gauge_lt_one_iff_mem_interior hc h0, hi]

/-- The solid torus with an annulus that winds twice around it is a twisted interval bundle: it is
swept by segments which cross the annulus exactly at their ends, and two segments that meet are one
segment, run through in the same or in the opposite direction. -/
theorem exists_segments_windingAnnulus_two :
    ∃ φ : (Circle × Icc (-1 : ℝ) 1) × unitInterval → closedBall (0 : ℂ) 1 × Circle, Continuous φ ∧
      (∀ k, Function.Injective fun u => φ (k, u)) ∧
      (∀ k u, φ (k, u) ∈ windingAnnulus 2 ↔ u = 0 ∨ u = 1) ∧
      (∀ k l s t, φ (k, s) = φ (l, t) → (t = s ∧ ∀ u, φ (l, u) = φ (k, u)) ∨
        (t = unitInterval.symm s ∧ ∀ u, φ (l, u) = φ (k, unitInterval.symm u))) ∧
      range φ = univ := by
  obtain ⟨e, hneg, hle, hlt, hray⟩ := exists_square_homeomorph_disc
  let q : ℝ → unitInterval → ℂ := fun y u => ⟨2 * u - 1, y⟩
  have hq : ∀ (y : Icc (-1 : ℝ) 1) (u : unitInterval), ‖e (q y u)‖ ≤ 1 := fun y u =>
    (hle _).2 ⟨abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩, abs_le.2 y.2⟩
  have hmem : ∀ (v : Circle) (y : Icc (-1 : ℝ) 1) (u : unitInterval),
      (v : ℂ) * e (q y u) ∈ closedBall (0 : ℂ) 1 := fun v y u => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact hq y u
  let φ : (Circle × Icc (-1 : ℝ) 1) × unitInterval → closedBall (0 : ℂ) 1 × Circle := fun p =>
    (⟨p.1.1 * e (q p.1.2 p.2), hmem _ _ _⟩, p.1.1 ^ 2)
  have hqc : Continuous fun p : (Circle × Icc (-1 : ℝ) 1) × unitInterval => q p.1.2 p.2 := by
    have : (fun p : (Circle × Icc (-1 : ℝ) 1) × unitInterval => q p.1.2 p.2) = fun p =>
        ((2 * (p.2 : ℝ) - 1 : ℝ) : ℂ) + ((p.1.2 : ℝ) : ℂ) * Complex.I := by
      ext p
      simp [q, Complex.ext_iff]
    rw [this]
    fun_prop
  have hφ : Continuous φ :=
    ((Continuous.mul (by fun_prop) (e.continuous.comp hqc)).subtype_mk _).prodMk (by fun_prop)
  have hinj : ∀ (v : Circle) (y y' : Icc (-1 : ℝ) 1) (s t : unitInterval),
      (v : ℂ) * e (q y s) = v * e (q y' t) → y = y' ∧ s = t := fun v y y' s t h => by
    have h1 := e.injective (mul_left_cancel₀ (Circle.coe_ne_zero v) h)
    have h2 := congrArg Complex.re h1
    exact ⟨Subtype.ext (congrArg Complex.im h1), Subtype.ext (by simp only [q] at h2; linarith)⟩
  have hsymm : ∀ (y : ℝ) (u : unitInterval), q (-y) u = -q y (unitInterval.symm u) := fun y u => by
    simp only [q, Complex.ext_iff, Complex.neg_re, Complex.neg_im, unitInterval.coe_symm_eq]
    exact ⟨by ring, trivial⟩
  refine ⟨φ, hφ, fun k s t h => (hinj k.1 k.2 k.2 s t
    (congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h)).2, fun k u => ?_,
    fun k l s t h => ?_, eq_univ_of_forall fun x => ?_⟩
  · have e1 : ((k.1 : ℂ) * e (q k.2 u)) ^ 2 * conj ((k.1 ^ 2 : Circle) : ℂ) = e (q k.2 u) ^ 2 := by
      have h5 : (k.1 : ℂ) ^ 2 * conj ((k.1 : ℂ) ^ 2) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, Circle.norm_coe]
        simp
      rw [Circle.coe_pow, mul_pow]
      linear_combination e (q k.2 u) ^ 2 * h5
    obtain ⟨c, hc⟩ := hray (q k.2 u)
    have e2 : (e (q k.2 u) ^ 2).re = c ^ 2 * ((2 * (u : ℝ) - 1) ^ 2 - (k.2 : ℝ) ^ 2) := by
      rw [hc, pow_two]
      simp only [q, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hu : φ (k, u) ∈ windingAnnulus 2 ↔
        ‖e (q k.2 u)‖ = 1 ∧ 0 ≤ c ^ 2 * ((2 * (u : ℝ) - 1) ^ 2 - (k.2 : ℝ) ^ 2) := by
      show ‖(k.1 : ℂ) * e (q k.2 u)‖ = 1 ∧
        0 ≤ (((k.1 : ℂ) * e (q k.2 u)) ^ 2 * conj ((k.1 ^ 2 : Circle) : ℂ)).re ↔ _
      rw [e1, e2, norm_mul, Circle.norm_coe, one_mul]
    have hy : (k.2 : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 k.2.2)
    rw [hu]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      rw [not_or, ← ne_eq, ← ne_eq, ← unitInterval.pos_iff_ne_zero,
        ← unitInterval.lt_one_iff_ne_one] at hne
      have hx : |2 * (u : ℝ) - 1| < 1 := abs_lt.2 ⟨by linarith [show (0 : ℝ) < u from hne.1],
        by linarith [show (u : ℝ) < 1 from hne.2]⟩
      have h3 : 1 ≤ |(k.2 : ℝ)| := by
        by_contra h
        exact absurd h1 ((hlt _).2 ⟨hx, not_le.1 h⟩).ne
      have h4 : c ≠ 0 := fun h => by
        rw [hc, h] at h1
        simp at h1
      have h5 := nonneg_of_mul_nonneg_right h2 (by positivity)
      have h6 := (sq_lt_one_iff_abs_lt_one _).2 hx
      have h7 := (one_le_sq_iff_one_le_abs _).2 h3
      linarith
    · intro h
      have hx : (2 * (u : ℝ) - 1) ^ 2 = 1 := by rcases h with rfl | rfl <;> norm_num
      refine ⟨(hq _ _).antisymm (not_lt.1 fun h1 => ?_), by rw [hx]; nlinarith [sq_nonneg c]⟩
      exact absurd ((sq_lt_one_iff_abs_lt_one _).2 ((hlt _).1 h1).1)
        (by simp only [q]; rw [hx]; simp)
  · have h1 : (k.1 : ℂ) * e (q k.2 s) = l.1 * e (q l.2 t) :=
      congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h
    have h2 : (k.1 : ℂ) ^ 2 = (l.1 : ℂ) ^ 2 :=
      congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.2 : ℂ)) h
    obtain ⟨v, y⟩ := k
    obtain ⟨v', y'⟩ := l
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · obtain rfl : v = v' := Circle.ext h3
      obtain ⟨rfl, rfl⟩ := hinj v y y' s t h1
      exact Or.inl ⟨rfl, fun _ => rfl⟩
    · obtain rfl : v = -v' := Circle.ext h3
      have h4 : e (q y' t) = e (-q y s) := by
        rw [hneg]
        refine mul_left_cancel₀ (Circle.coe_ne_zero v') ?_
        rw [← h1]
        show -(v' : ℂ) * _ = _
        ring
      have h5 := e.injective h4
      have hy : (y' : ℝ) = -y := congrArg Complex.im h5
      have ht : 2 * (t : ℝ) - 1 = -(2 * s - 1) := congrArg Complex.re h5
      refine Or.inr ⟨Subtype.ext ?_, fun u => Prod.ext (Subtype.ext ?_) (neg_sq v').symm⟩
      · rw [unitInterval.coe_symm_eq]
        linarith
      · show (v' : ℂ) * e (q y' u) = -(v' : ℂ) * e (q y (unitInterval.symm u))
        rw [hy, hsymm, hneg]
        ring
  · let v : Circle := Circle.exp (Complex.arg x.2 / 2)
    have hv : v ^ 2 = x.2 := by
      rw [pow_two, ← Circle.exp_add, add_halves, Circle.exp_arg]
    have h0 : ‖e (e.symm ((v⁻¹ : Circle) * x.1))‖ ≤ 1 := by
      rw [e.apply_symm_apply, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 x.1.2
    obtain ⟨h1, h2⟩ := (hle _).1 h0
    have h3 := abs_le.1 h1
    refine ⟨((v, ⟨(e.symm ((v⁻¹ : Circle) * x.1)).im, abs_le.1 h2⟩),
      ⟨((e.symm ((v⁻¹ : Circle) * x.1)).re + 1) / 2, by linarith, by linarith⟩),
      Prod.ext (Subtype.ext ?_) hv⟩
    show (v : ℂ) * e (q _ _) = x.1
    have h4 : q (e.symm ((v⁻¹ : Circle) * x.1)).im
        ⟨((e.symm ((v⁻¹ : Circle) * x.1)).re + 1) / 2, by linarith, by linarith⟩ =
        e.symm ((v⁻¹ : Circle) * x.1) := Complex.ext (by simp only [q]; ring) rfl
    rw [h4, e.apply_symm_apply, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
      one_mul]

end FurtherTheory
