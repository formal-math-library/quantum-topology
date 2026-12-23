import Canon.Lemmas.Hyperbolic.Detour
import Canon.Lemmas.Hyperbolic.PuncturedHalfSpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hyperbolic 3-space minus a wall

The wall `Hyperbolic.wall` is the part at height at least `1` of the vertical plane over the
imaginary axis. Its complement is open, dense and simply connected, but paths of the complement
between points on the two sides of the wall have to pass below it: their length is bounded below
by twice the logarithm of the height of the end points, while the distance of the points
`(-1, T)` and `(1, T)` is at most `2 / T`. So the length distance of the complement of the wall
is not the hyperbolic distance, and hyperbolic 3-space is not the metric completion of the
complement of the wall, although the complement is open and dense in it.

## Main results

* `Hyperbolic.isClosed_wall`, `Hyperbolic.dense_compl_wall`,
  `Hyperbolic.simplyConnectedSpace_compl_wall`.
* `Hyperbolic.two_mul_log_le_eVariationOn_of_forall_notMem_wall`: the lower bound for the length
  of a path that crosses the plane of the wall off the wall.
* `Hyperbolic.edist_mk_neg_one_mk_one_lt`: the distance of `(-1, T)` and `(1, T)` is less than
  `2 log T` for `T ≥ 2`.
* `Hyperbolic.edist_lt_iInf_eVariationOn_compl_wall`: the length distance of the complement of the
  wall between these points is greater than their distance.
-/

open Set unitInterval Topology Real
open scoped ENNReal

namespace Hyperbolic

open UpperHalfSpace

/-- The wall: the part at height at least `1` of the vertical plane over the imaginary axis. -/
def wall : Set UpperHalfSpace :=
  {p | p.z.re = 0 ∧ 1 ≤ p.t}

/-- The coordinate `z` is a continuous function on the upper half-space. -/
private theorem continuous_z : Continuous fun p : UpperHalfSpace => p.z :=
  continuous_fst.comp continuous_coords

/-- The height `t` is a continuous function on the upper half-space. -/
private theorem continuous_t : Continuous fun p : UpperHalfSpace => p.t :=
  continuous_snd.comp continuous_coords

/-- The wall is closed. -/
theorem isClosed_wall : IsClosed wall :=
  (isClosed_eq (Complex.continuous_re.comp continuous_z) continuous_const).inter
    (isClosed_le continuous_const continuous_t)

/-- The complement of the wall is dense. -/
theorem dense_compl_wall : Dense (wallᶜ : Set UpperHalfSpace) := by
  intro p
  by_cases hp : p.z.re = 0
  · have hcont : Continuous fun η : ℝ => mk (p.z + η) p.t p.t_pos := by
      have h : Continuous fun η : ℝ =>
          (⟨(p.z + (η : ℂ), p.t), p.t_pos⟩ : {q : ℂ × ℝ // 0 < q.2}) :=
        Continuous.subtype_mk
          ((continuous_const.add Complex.continuous_ofReal).prodMk continuous_const) _
      exact homeomorphSubtype.symm.continuous.comp h
    have h0 : mk (p.z + (0 : ℝ)) p.t p.t_pos = p :=
      UpperHalfSpace.ext (by simp) rfl
    have htend : Filter.Tendsto (fun η : ℝ => mk (p.z + η) p.t p.t_pos) (𝓝[≠] 0) (𝓝 p) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [h0] at this
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with η hη h
    apply hη
    have := h.1
    rw [mk_z, Complex.add_re, hp, zero_add, Complex.ofReal_re] at this
    exact this
  · exact subset_closure fun h => hp h.1

/-- The complement of the wall is simply connected: in the coordinates `(Re z, Im z, log t)` it is
star-shaped about the point `(0, 0, -1)`. -/
theorem simplyConnectedSpace_compl_wall : SimplyConnectedSpace (wallᶜ : Set UpperHalfSpace) := by
  have hstar : StarConvex ℝ (![0, 0, -1] : Fin 3 → ℝ) {v | ¬ (v 0 = 0 ∧ 0 ≤ v 2)} := by
    intro y hy a b ha hb hab h
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one]
      at h
    obtain ⟨h0, h2⟩ := h
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0, zero_mul] at h2
      linarith
    · refine hy ⟨(mul_eq_zero.1 h0).resolve_left hb0.ne', ?_⟩
      by_contra hneg
      have : b * y 2 < 0 := mul_neg_of_pos_of_neg hb0 (not_le.1 hneg)
      linarith
  have hne : ({v | ¬ (v 0 = 0 ∧ 0 ≤ v 2)} : Set (Fin 3 → ℝ)).Nonempty :=
    ⟨![0, 0, -1], fun h => by
      have := h.2
      simp at this
      linarith⟩
  have := hstar.contractibleSpace hne
  have e : (wallᶜ : Set UpperHalfSpace) ≃ₜ ({v | ¬ (v 0 = 0 ∧ 0 ≤ v 2)} : Set (Fin 3 → ℝ)) :=
    homeomorphPi.subtype fun p => by
      change ¬ (p.z.re = 0 ∧ 1 ≤ p.t) ↔ ¬ (p.z.re = 0 ∧ 0 ≤ log p.t)
      rw [log_nonneg_iff p.t_pos]
  have := e.contractibleSpace
  infer_instance

/-- A path of hyperbolic 3-space that avoids the wall, from a point at height at least `T` on one
side of the plane of the wall to such a point on the other side, has length at least `2 log T`:
it crosses the plane at a height less than `1`. -/
theorem two_mul_log_le_eVariationOn_of_forall_notMem_wall {T : ℝ} (hT : 0 < T)
    {a b : UpperHalfSpace} (ha : a.z.re ≤ 0) (hb : 0 ≤ b.z.re) (hat : T ≤ a.t) (hbt : T ≤ b.t)
    (c : Path a b) (hc : ∀ t, c t ∉ wall) :
    ENNReal.ofReal (2 * log T) ≤ eVariationOn c univ := by
  obtain ⟨t₀, ht₀⟩ : ∃ t, (c t).z.re = 0 :=
    intermediate_value_univ₂ (a := (0 : I)) (b := 1)
      (Complex.continuous_re.comp (continuous_z.comp c.continuous)) continuous_const
      (by simpa using ha) (by simpa using hb)
  have hlt : (c t₀).t < 1 := by
    by_contra h
    exact hc t₀ ⟨ht₀, not_lt.1 h⟩
  have hlog : log (c t₀).t < 0 := log_neg (c t₀).t_pos hlt
  have h1 : log T ≤ dist a (c t₀) := by
    have := (le_abs_self _).trans (abs_log_t_sub_log_t_le a (c t₀))
    have := log_le_log hT hat
    linarith
  have h2 : log T ≤ dist (c t₀) b := by
    have := (neg_abs_le _).trans' (neg_le_neg (abs_log_t_sub_log_t_le (c t₀) b))
    have := log_le_log hT hbt
    linarith
  refine le_trans ?_ (c.edist_add_edist_le_eVariationOn t₀)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The distance of the points `(-1, T)` and `(1, T)` is at most `2 / T`. -/
theorem dist_mk_neg_one_mk_one_le {T : ℝ} (hT : 0 < T) :
    dist (mk (-1) T hT) (mk 1 T hT) ≤ 2 / T := by
  have h4 : √(Complex.normSq (-1 - 1 : ℂ) + (T - T) ^ 2) = 2 := by
    rw [sub_self, zero_pow two_ne_zero, add_zero, show (-1 - 1 : ℂ) = ((-2 : ℝ) : ℂ) by
      push_cast; ring, Complex.normSq_ofReal]
    rw [show (-2 : ℝ) * -2 = 2 ^ 2 by norm_num]
    exact sqrt_sq zero_le_two
  rw [UpperHalfSpace.dist_eq, mk_z, mk_z, mk_t, mk_t, h4, sqrt_mul_self hT.le,
    show (2 : ℝ) / (2 * T) = 1 / T by field_simp]
  have h : arsinh (1 / T) ≤ 1 / T := by
    rw [← arsinh_sinh (1 / T), arsinh_le_arsinh, arsinh_sinh]
    exact self_le_sinh_iff.2 (by positivity)
  calc 2 * arsinh (1 / T) ≤ 2 * (1 / T) := by gcongr
    _ = 2 / T := by ring

/-- For `T ≥ 2` the distance of the points `(-1, T)` and `(1, T)` is less than `2 log T`. -/
theorem edist_mk_neg_one_mk_one_lt {T : ℝ} (hT : 2 ≤ T) :
    edist (mk (-1) T (by linarith)) (mk 1 T (by linarith)) < ENNReal.ofReal (2 * log T) := by
  have hT0 : 0 < T := by linarith
  have h1 : 2 / T ≤ 1 := by
    rw [div_le_one hT0]
    exact hT
  have h2 : (1 : ℝ) < 2 * log T := by
    have := log_two_gt_d9
    have := log_le_log zero_lt_two hT
    linarith
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  exact ((dist_mk_neg_one_mk_one_le hT0).trans h1).trans_lt h2

/-- The length distance of the complement of the wall is not the hyperbolic distance: for `T ≥ 2`
the infimum of the lengths, measured in hyperbolic 3-space, of the paths of the complement of the
wall between the points `(-1, T)` and `(1, T)` is greater than their distance. -/
theorem edist_lt_iInf_eVariationOn_compl_wall {T : ℝ} (hT : 2 ≤ T)
    (a b : (wallᶜ : Set UpperHalfSpace)) (ha : (a : UpperHalfSpace) = mk (-1) T (by linarith))
    (hb : (b : UpperHalfSpace) = mk 1 T (by linarith)) :
    edist (a : UpperHalfSpace) b <
      ⨅ c : Path a b, eVariationOn (fun t => (c t : UpperHalfSpace)) univ := by
  have hT0 : 0 < T := by linarith
  refine lt_of_lt_of_le (b := ENNReal.ofReal (2 * log T)) ?_ (le_iInf fun c => ?_)
  · rw [ha, hb]
    exact edist_mk_neg_one_mk_one_lt hT
  · exact two_mul_log_le_eVariationOn_of_forall_notMem_wall hT0 (a := (a : UpperHalfSpace))
      (b := (b : UpperHalfSpace)) (by rw [ha]; simp) (by rw [hb]; simp)
      (by rw [ha]; simp) (by rw [hb]; simp) (c.map continuous_subtype_val) fun t => (c t).2

end Hyperbolic
