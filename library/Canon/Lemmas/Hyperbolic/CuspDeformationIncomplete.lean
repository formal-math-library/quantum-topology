/-
Distances in the model deformation of a cusp: the vertical lines have finite length.
-/
import Canon.Lemmas.Hyperbolic.CuspDeformation
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UnitInterval

/-!
# Distances in the model deformation of a cusp

For `w ≠ 0` the developing map `cuspDev w` of the model deformation of a cusp sends the vertical
line over `z` onto a geodesic ray that ends on the geodesic from `-1 / w` to `∞`, at the distance
`arsinh (1 / (|w| t))` from the point of height `t`. So the rays have finite length, while their
end is not in the developed image.

* `Hyperbolic.dist_cuspDev_mk_mk`: the distance of the developed images of two points of a
  vertical line.
* `Hyperbolic.eVariationOn_cuspDev_le`: the length of the developed image of a vertical segment.
* `Hyperbolic.exists_pos_forall_le_dist_cuspDev`: the developed images of the points of a fixed
  height stay away from the developed images of the points that are four times higher.
* `eVariationOn_le_of_forall_edist_le`: a map whose increments are bounded by those of a monotone
  function has bounded variation.
* `exists_tendsto_edist_of_forall_le`: in a complete space a sequence whose tails have diameters
  that tend to zero converges.
-/

open scoped ENNReal Topology

/-- A map whose increments are bounded by the increments of a monotone real function `G` has
variation at most the total increment of `G`. -/
theorem eVariationOn_le_of_forall_edist_le {α M : Type*} [LinearOrder α] [PseudoEMetricSpace M]
    {f : α → M} {G : α → ℝ} {s : Set α} {a b : α} (hG : MonotoneOn G s)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (f x) (f y) ≤ ENNReal.ofReal (G y - G x))
    (ha : ∀ x ∈ s, G a ≤ G x) (hb : ∀ x ∈ s, G x ≤ G b) :
    eVariationOn f s ≤ ENNReal.ofReal (G b - G a) := by
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, hus⟩ := p
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (G (u (i + 1)) - G (u i)) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_comm]
          exact h _ (hus i) _ (hus (i + 1)) (hu (Nat.le_succ i))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (G (u (i + 1)) - G (u i))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ =>
          sub_nonneg.2 (hG (hus i) (hus (i + 1)) (hu (Nat.le_succ i)))).symm
    _ = ENNReal.ofReal (G (u n) - G (u 0)) := by rw [Finset.sum_range_sub fun i => G (u i)]
    _ ≤ ENNReal.ofReal (G b - G a) :=
        ENNReal.ofReal_le_ofReal (by linarith [ha _ (hus 0), hb _ (hus n)])

/-- In a complete space a sequence such that the distances between the terms after the `N`-th
are bounded by `b N`, with `b N → 0`, has a limit. -/
theorem exists_tendsto_edist_of_forall_le {Z : Type*} [PseudoEMetricSpace Z] [CompleteSpace Z]
    {x : ℕ → Z} {b : ℕ → ℝ≥0∞} (h : ∀ n m N, N ≤ n → N ≤ m → edist (x n) (x m) ≤ b N)
    (hb : Filter.Tendsto b Filter.atTop (𝓝 0)) :
    ∃ y, Filter.Tendsto (fun n => edist (x n) y) Filter.atTop (𝓝 0) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (EMetric.cauchySeq_iff_le_tendsto_0.2 ⟨b, h, hb⟩)
  exact ⟨y, tendsto_iff_edist_tendsto_0.1 hy⟩

noncomputable section

namespace Hyperbolic

open Real

/-- The absolute value of `w Z + 1` for the complex coordinate `Z` of `cuspDev w p`. -/
theorem norm_mul_cuspDev_z_add_one (w : ℂ) (p : UpperHalfSpace) :
    ‖w * (cuspDev w p).z + 1‖ = ‖Complex.exp (w * p.z)‖ / √(1 + ‖w‖ ^ 2 * p.t ^ 2) := by
  rw [mul_cuspDev_z_add_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The height of `cuspDev w p` is the height of `p` times the absolute value of `w Z + 1`. -/
theorem norm_mul_cuspDev_z_add_one_mul_t (w : ℂ) (p : UpperHalfSpace) :
    ‖w * (cuspDev w p).z + 1‖ * p.t = (cuspDev w p).t := by
  rw [norm_mul_cuspDev_z_add_one, cuspDev_t, div_mul_eq_mul_div]

/-- The developed images of a point `q` and of a point `p` at least four times higher are at a
distance bounded from below in terms of the height of `q`. -/
theorem one_add_min_le_cosh_dist_cuspDev {w : ℂ} (hw : w ≠ 0) {p q : UpperHalfSpace}
    (h : 4 * q.t ≤ p.t) :
    1 + min (1 / (16 * ‖w‖ ^ 2 * q.t ^ 2)) (1 / 4) ≤
      cosh (dist (cuspDev w p) (cuspDev w q)) := by
  have hW : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hp := p.t_pos
  have hq := q.t_pos
  have hT := (cuspDev w p).t_pos
  have hT' := (cuspDev w q).t_pos
  have e1 := norm_mul_cuspDev_z_add_one_mul_t w p
  have e2 := norm_mul_cuspDev_z_add_one_mul_t w q
  have hN : |‖w * (cuspDev w p).z + 1‖ - ‖w * (cuspDev w q).z + 1‖| ≤
      ‖w‖ * ‖(cuspDev w p).z - (cuspDev w q).z‖ := by
    rw [← norm_mul]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    congr 1
    ring
  have hN0 := norm_nonneg ((cuspDev w p).z - (cuspDev w q).z)
  rw [UpperHalfSpace.cosh_dist, Complex.normSq_eq_norm_sq]
  set a := ‖w * (cuspDev w p).z + 1‖
  set a' := ‖w * (cuspDev w q).z + 1‖
  set D := ‖(cuspDev w p).z - (cuspDev w q).z‖
  set T := (cuspDev w p).t
  set T' := (cuspDev w q).t
  have ha : 0 ≤ a := norm_nonneg _
  have ha' : 0 ≤ a' := norm_nonneg _
  have hpos : 0 < 2 * T * T' := by positivity
  gcongr
  rw [le_div_iff₀ hpos]
  rcases le_or_gt T (2 * T') with hc | hc
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le).trans ?_
    have h1 : a ≤ a' / 2 := by
      have : a * p.t ≤ a' / 2 * p.t := by
        rw [e1]
        calc T ≤ 2 * T' := hc
          _ = a' / 2 * (4 * q.t) := by rw [← e2]; ring
          _ ≤ a' / 2 * p.t := by gcongr
      exact le_of_mul_le_mul_right this hp
    have h2 : a' / 2 ≤ ‖w‖ * D := by
      have := (abs_le.1 hN).1
      linarith
    have h3 : (a' / 2) ^ 2 ≤ (‖w‖ * D) ^ 2 := by gcongr
    have h4 : 1 / (16 * ‖w‖ ^ 2 * q.t ^ 2) * (2 * T * T') = T * T' / (8 * ‖w‖ ^ 2 * q.t ^ 2) := by
      field_simp
      ring
    rw [h4, div_le_iff₀ (by positivity)]
    have h5 : T * T' ≤ 2 * (a' * q.t) ^ 2 := by
      rw [e2]
      nlinarith
    nlinarith [sq_nonneg (T - T'), mul_pos hW hq, sq_nonneg (‖w‖ * q.t), mul_pos hW hW,
      mul_nonneg (mul_nonneg hW.le hW.le) (sq_nonneg q.t)]
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans ?_
    nlinarith [sq_nonneg D]

/-- For `w ≠ 0` the developed images of the points of a fixed height stay at a distance bounded
from below from the developed images of the points that are at least four times higher. -/
theorem exists_pos_forall_le_dist_cuspDev {w : ℂ} (hw : w ≠ 0) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ δ > 0, ∀ p q : UpperHalfSpace, q.t = t₀ → 4 * t₀ ≤ p.t →
      δ ≤ dist (cuspDev w p) (cuspDev w q) := by
  have hW : 0 < ‖w‖ := norm_pos_iff.2 hw
  set η := min (1 / (16 * ‖w‖ ^ 2 * t₀ ^ 2)) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  refine ⟨log (1 + η), Real.log_pos (by linarith), fun p q hq hp => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : cosh (dist (cuspDev w p) (cuspDev w q)) < cosh (log (1 + η)) :=
    Real.cosh_lt_cosh.2 (by
      rwa [abs_of_nonneg dist_nonneg, abs_of_pos (Real.log_pos (by linarith))])
  have h2 : cosh (log (1 + η)) ≤ 1 + η := by
    rw [Real.cosh_log (by linarith)]
    have : (1 + η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have h3 := one_add_min_le_cosh_dist_cuspDev hw (p := p) (q := q) (by rw [hq]; exact hp)
  rw [hq, ← hη] at h3
  linarith

/-- The hyperbolic cosine of the distance between the developed images of two points of a
vertical line. -/
theorem cosh_dist_cuspDev_mk_mk {w : ℂ} (hw : w ≠ 0) (z : ℂ) {t t' : ℝ} (ht : 0 < t)
    (ht' : 0 < t') :
    cosh (dist (cuspDev w (UpperHalfSpace.mk z t ht)) (cuspDev w (UpperHalfSpace.mk z t' ht'))) =
      (√(1 + ‖w‖ ^ 2 * t ^ 2) * √(1 + ‖w‖ ^ 2 * t' ^ 2) - 1) / (‖w‖ ^ 2 * t * t') := by
  have hW : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hE0 : 0 < ‖Complex.exp (w * z)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hr0 : 0 < √(1 + ‖w‖ ^ 2 * t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr0' : 0 < √(1 + ‖w‖ ^ 2 * t' ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr2 : √(1 + ‖w‖ ^ 2 * t ^ 2) ^ 2 = 1 + ‖w‖ ^ 2 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hr2' : √(1 + ‖w‖ ^ 2 * t' ^ 2) ^ 2 = 1 + ‖w‖ ^ 2 * t' ^ 2 := Real.sq_sqrt (by positivity)
  have h1 := mul_cuspDev_z_add_one w (UpperHalfSpace.mk z t ht)
  have h2 := mul_cuspDev_z_add_one w (UpperHalfSpace.mk z t' ht')
  have hT := cuspDev_t w (UpperHalfSpace.mk z t ht)
  have hT' := cuspDev_t w (UpperHalfSpace.mk z t' ht')
  simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t] at h1 h2 hT hT'
  set r := √(1 + ‖w‖ ^ 2 * t ^ 2)
  set r' := √(1 + ‖w‖ ^ 2 * t' ^ 2)
  set E := ‖Complex.exp (w * z)‖
  have hZ : w * ((cuspDev w (UpperHalfSpace.mk z t ht)).z -
      (cuspDev w (UpperHalfSpace.mk z t' ht')).z) =
      Complex.exp (w * z) * ((1 / r - 1 / r' : ℝ) : ℂ) := by
    calc w * ((cuspDev w (UpperHalfSpace.mk z t ht)).z -
          (cuspDev w (UpperHalfSpace.mk z t' ht')).z)
        = (w * (cuspDev w (UpperHalfSpace.mk z t ht)).z + 1) -
          (w * (cuspDev w (UpperHalfSpace.mk z t' ht')).z + 1) := by ring
      _ = Complex.exp (w * z) * ((1 / r - 1 / r' : ℝ) : ℂ) := by
        rw [h1, h2]
        push_cast
        ring
  have hN : ‖w‖ ^ 2 * Complex.normSq ((cuspDev w (UpperHalfSpace.mk z t ht)).z -
      (cuspDev w (UpperHalfSpace.mk z t' ht')).z) = E ^ 2 * (1 / r - 1 / r') ^ 2 := by
    have := congrArg (fun x : ℂ => ‖x‖ ^ 2) hZ
    simp only [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs] at this
    rw [Complex.normSq_eq_norm_sq]
    exact this
  have hN' : Complex.normSq ((cuspDev w (UpperHalfSpace.mk z t ht)).z -
      (cuspDev w (UpperHalfSpace.mk z t' ht')).z) = E ^ 2 * (1 / r - 1 / r') ^ 2 / ‖w‖ ^ 2 := by
    rw [← hN]
    field_simp
  rw [UpperHalfSpace.cosh_dist, hN', hT, hT']
  field_simp
  linear_combination (-(r' ^ 2)) * hr2 - r ^ 2 * hr2'

/-- For `w ≠ 0` the developing map of the model deformation of a cusp maps a vertical line onto a
geodesic ray: the developed image of the point of height `t` is at the distance
`arsinh (1 / (|w| t))` from the end of the ray. -/
theorem dist_cuspDev_mk_mk {w : ℂ} (hw : w ≠ 0) (z : ℂ) {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    dist (cuspDev w (UpperHalfSpace.mk z t ht)) (cuspDev w (UpperHalfSpace.mk z t' ht')) =
      |arsinh (1 / (‖w‖ * t)) - arsinh (1 / (‖w‖ * t'))| := by
  have hW : 0 < ‖w‖ := norm_pos_iff.2 hw
  have key : ∀ {s : ℝ}, 0 < s →
      cosh (arsinh (1 / (‖w‖ * s))) = √(1 + ‖w‖ ^ 2 * s ^ 2) / (‖w‖ * s) := by
    intro s hs
    have h0 : 0 < ‖w‖ * s := mul_pos hW hs
    have h1 : 1 + (1 / (‖w‖ * s)) ^ 2 = (1 + ‖w‖ ^ 2 * s ^ 2) / (‖w‖ * s) ^ 2 := by
      field_simp
      ring
    rw [Real.cosh_arsinh, h1, Real.sqrt_div (by positivity), Real.sqrt_sq h0.le]
  have h : cosh (dist (cuspDev w (UpperHalfSpace.mk z t ht))
      (cuspDev w (UpperHalfSpace.mk z t' ht'))) =
      cosh (arsinh (1 / (‖w‖ * t)) - arsinh (1 / (‖w‖ * t'))) := by
    rw [cosh_dist_cuspDev_mk_mk hw z ht ht', Real.cosh_sub, key ht, key ht', Real.sinh_arsinh,
      Real.sinh_arsinh]
    field_simp
  have h1 := le_antisymm (Real.cosh_le_cosh.1 h.le) (Real.cosh_le_cosh.1 h.ge)
  rwa [abs_of_nonneg dist_nonneg] at h1

/-- The developed image of a path that goes up a vertical line has length at most the difference
of the distances `arsinh (1 / (|w| t))` of its ends from the end of the developed ray. -/
theorem eVariationOn_cuspDev_le {w : ℂ} (hw : w ≠ 0) {a : unitInterval → UpperHalfSpace}
    (hz : ∀ σ, (a σ).z = (a 0).z) (ht : Monotone fun σ => (a σ).t) :
    eVariationOn (fun σ => cuspDev w (a σ)) Set.univ ≤
      ENNReal.ofReal (arsinh (1 / (‖w‖ * (a 0).t)) - arsinh (1 / (‖w‖ * (a 1).t))) := by
  have hW : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hA : ∀ x y : unitInterval, x ≤ y →
      arsinh (1 / (‖w‖ * (a y).t)) ≤ arsinh (1 / (‖w‖ * (a x).t)) := fun x y hxy =>
    Real.arsinh_le_arsinh.2 (one_div_le_one_div_of_le (mul_pos hW (a x).t_pos)
      (mul_le_mul_of_nonneg_left (ht hxy) hW.le))
  have h := eVariationOn_le_of_forall_edist_le (f := fun σ => cuspDev w (a σ))
    (G := fun σ => -arsinh (1 / (‖w‖ * (a σ).t))) (s := Set.univ) (a := 0) (b := 1)
    (fun x _ y _ hxy => neg_le_neg (hA x y hxy)) (fun x _ y _ hxy => ?_)
    (fun x _ => neg_le_neg (hA 0 x unitInterval.nonneg')) (fun x _ => neg_le_neg (hA x 1 unitInterval.le_one'))
  · refine h.trans (le_of_eq ?_)
    congr 1
    ring
  · have ex : a x = UpperHalfSpace.mk (a 0).z (a x).t (a x).t_pos := UpperHalfSpace.ext (hz x) rfl
    have ey : a y = UpperHalfSpace.mk (a 0).z (a y).t (a y).t_pos := UpperHalfSpace.ext (hz y) rfl
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    show dist (cuspDev w (a x)) (cuspDev w (a y)) = _
    rw [ex, ey, dist_cuspDev_mk_mk hw, abs_of_nonneg (sub_nonneg.2 (hA x y hxy))]
    simp only [UpperHalfSpace.mk_t]
    ring

end Hyperbolic
