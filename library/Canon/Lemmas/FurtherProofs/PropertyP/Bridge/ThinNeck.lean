/-
Thin copies of a neck around a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubNeck

/-!
# Thin necks in necks

Between any two times a neck around a surface contains a copy of itself.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.angle`: the coordinates without the time.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_thinNeck`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck

variable {K : SurfaceNeck}

theorem time_mem (x : K.piece) : K.slab.time x ∈ Ioo (0 : ℝ) 1 := by
  have h1 := base_mem x
  have h2 : 0 < ‖K.plane x‖ := norm_pos_iff.2 (plane_ne_zero x)
  have h3 := (Real.lt_log_iff_exp_lt h2).2 h1.1
  have h4 := (Real.log_lt_iff_lt_exp h2).2 h1.2
  show (Real.log ‖K.plane x‖ + 1) / 2 ∈ _
  constructor <;> linarith

theorem norm_plane_eq_one {x : K.piece} (hx : K.slab.time x = 1 / 2) : ‖K.plane x‖ = 1 := by
  have h1 : (Real.log ‖K.plane x‖ + 1) / 2 = 1 / 2 := hx
  exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (plane_ne_zero x)) (by linarith)

variable (K)

instance : Nonempty (K.isLabelling.piece finrank_neck K.isLocalFrameOn) := by
  obtain ⟨s⟩ : Nonempty K := inferInstance
  have h : ((1 : ℂ), s) ∈ K.region := by
    show _ < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < _
    rw [norm_one, ← Real.exp_zero, Real.exp_lt_exp, Real.exp_lt_exp]
    norm_num
  obtain ⟨x, -⟩ := range_base.ge h
  exact ⟨x⟩

/-- The angle in the plane and the point of the surface. -/
def angle (x : K.piece) : ℂ × K := (K.plane x / ‖K.plane x‖, (K.base x).2)

/-- A contraction of a neck towards the slice at the time `m`. -/
theorem exists_contraction {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
    ∃ σ : K.piece → K.piece, Piece.IsPart σ ∧
      (∀ x, K.base (σ x) = (subPlane (2 * m - 1) (K.plane x), (K.base x).2)) ∧
      (∀ x, K.slab.time (σ x) = (K.slab.time x + 2 * m) / 3 ∧ K.angle (σ x) = K.angle x) ∧
      ∀ x, 3 * K.slab.time x - 2 * m ∈ Ioo (0 : ℝ) 1 → ∃ y, σ y = x := by
  obtain ⟨σ, hσ, -, hσ1⟩ := K.exists_subNeck (j := 2 * m - 1)
    ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have h1 (x) : K.plane (σ x) = subPlane (2 * m - 1) (K.plane x) := congrArg Prod.fst (hσ1 x)
  have h2 (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  refine ⟨σ, hσ, hσ1, fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · show (Real.log ‖K.plane (σ x)‖ + 1) / 2 = ((Real.log ‖K.plane x‖ + 1) / 2 + 2 * m) / 3
    rw [h1, log_norm_subPlane (plane_ne_zero x)]
    ring
  · refine Prod.ext ?_ (Prod.ext_iff.1 (hσ1 x)).2
    show K.plane (σ x) / ‖K.plane (σ x)‖ = K.plane x / ‖K.plane x‖
    rw [h1, subPlane, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
  · set w := K.plane x
    have hw : w ≠ 0 := plane_ne_zero x
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hx' : 3 * ((Real.log ‖w‖ + 1) / 2) - 2 * m ∈ Ioo (0 : ℝ) 1 := hx
    let z : ℂ := Real.exp (2 * Real.log ‖w‖ - 2 * (2 * m - 1)) * w
    have hz : ‖z‖ = Real.exp (3 * Real.log ‖w‖ - 2 * (2 * m - 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      nth_rw 2 [← Real.exp_log hw']
      rw [← Real.exp_add]
      congr 1
      ring
    have hz' : (z, (K.base x).2) ∈ K.region := by
      show _ < ‖z‖ ∧ ‖z‖ < _
      rw [hz, Real.exp_lt_exp, Real.exp_lt_exp]
      constructor <;> linarith [hx'.1, hx'.2]
    obtain ⟨y, hy⟩ := range_base.ge hz'
    have h3 : subPlane (2 * m - 1) z = w := by
      rw [subPlane, h2, hz, Real.log_pow, Real.log_exp, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add]
      convert one_mul w
      rw [← Complex.ofReal_one, ← Real.exp_zero]
      congr 2
      push_cast
      ring
    obtain ⟨g, hg⟩ := base_eq_iff.1 ((hσ1 y).trans (by
      rw [plane, hy]
      exact Prod.ext h3 rfl) : K.base (σ y) = K.base x)
    exact ⟨g • y, (hσ.map_smul g y).trans hg⟩

/-- **Thin necks**: between two times a neck contains a copy of itself. -/
theorem exists_thinNeck {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ σ : K.piece → K.piece, Piece.IsPart σ ∧
      (∀ x, K.slab.time (σ x) ∈ Ioo a b ∧ K.angle (σ x) = K.angle x) ∧
      ∃ t ∈ Ioo a b, ∀ x, K.slab.time x = t → ∃ y, K.slab.time y = 1 / 2 ∧ σ y = x := by
  obtain ⟨m, hm, hm'⟩ := exists_between hab
  have hm0 : 0 < m := ha.trans_lt hm
  have hm1 : m < 1 := hm'.trans_le hb
  obtain ⟨σ, hσ, -, hσ1, hσ2⟩ := K.exists_contraction ⟨hm0.le, hm1.le⟩
  have key (n : ℕ) : Piece.IsPart σ^[n] ∧ (∀ x, K.slab.time (σ^[n] x) =
      m + (K.slab.time x - m) * (1 / 3) ^ n ∧ K.angle (σ^[n] x) = K.angle x) ∧
      ∀ x, K.slab.time x = m + (1 / 2 - m) * (1 / 3) ^ n →
        ∃ y, K.slab.time y = 1 / 2 ∧ σ^[n] y = x := by
    induction n with
    | zero => exact ⟨.id, fun x => ⟨by simp, rfl⟩, fun x hx => ⟨x, by simpa using hx, rfl⟩⟩
    | succ n ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      rw [Function.iterate_succ']
      refine ⟨hσ.comp ih1, fun x => ⟨?_, (hσ1 _).2.trans (ih2 x).2⟩, fun x hx => ?_⟩
      · rw [Function.comp_apply, (hσ1 _).1, (ih2 x).1]
        ring
      · have h1 : 3 * K.slab.time x - 2 * m = m + (1 / 2 - m) * (1 / 3) ^ n := by
          rw [hx]
          ring
        have h2 : (0 : ℝ) < (1 / 3) ^ n := by positivity
        have h3 : ((1 / 3) ^ n : ℝ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        obtain ⟨y, rfl⟩ := hσ2 x ⟨by rw [h1]; nlinarith, by rw [h1]; nlinarith⟩
        obtain ⟨z, hz, rfl⟩ := ih3 y (by rw [← h1, (hσ1 y).1]; ring)
        exact ⟨z, hz, rfl⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min (sub_pos.2 hm) (sub_pos.2 hm'))
    (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨hn1, hn2⟩ := lt_min_iff.1 hn
  have h0 : (0 : ℝ) < (1 / 3) ^ n := by positivity
  have h1 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : m + (t - m) * (1 / 3) ^ n ∈ Ioo a b :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  exact ⟨σ^[n], (key n).1, fun x => ⟨((key n).2.1 x).1 ▸ h1 (time_mem x), ((key n).2.1 x).2⟩, _,
    h1 (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1), (key n).2.2⟩

end FurtherProofs.PropertyP.SurfaceNeck
