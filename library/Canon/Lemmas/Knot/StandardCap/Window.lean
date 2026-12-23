/-
Flattening a knot in supporting position onto a coordinate axis near its touching point.
-/
import Canon.Lemmas.Knot.StandardCap.Ambient
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Analysis.EuclideanDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Flattening a knot near a supporting plane

A knot in supporting position (see `Canon.Lemmas.Knot.StandardCap.Supporting`) is isotopic to a
knot that contains a straight segment of the second coordinate axis through the origin, by an
isotopy that only moves a short arc of the knot.  Arcs of the parameter circle around `0` are
described by inequalities `cos w < cos t`, which are invariant under the period.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

namespace Link


/-- Every real number differs by an integer multiple of `2π` from a point of `(-π, π]`. -/
theorem exists_int_sub_mem_Ioc (t : ℝ) :
    ∃ k : ℤ, t - k * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨toIocDiv hp (-Real.pi) t, ?_⟩
  have h1 := toIocMod_mem_Ioc hp (-Real.pi) t
  have h2 : toIocMod hp (-Real.pi) t = t - toIocDiv hp (-Real.pi) t * (2 * Real.pi) := by
    rw [toIocMod]
    simp
  rw [h2] at h1
  have h3 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h3] at h1
  exact h1

/-- If `|t| ≤ w ≤ π` then `cos w ≤ cos t`. -/
theorem cos_le_cos_of_abs_le {t w : ℝ} (ht : |t| ≤ w) (hw : w ≤ Real.pi) :
    Real.cos w ≤ Real.cos t := by
  rw [← Real.cos_abs t]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hw ht

/-- For `0 ≤ w`, a real number `t` with `cos w < cos t` lies within `w` of an integer multiple of
`2π`. -/
theorem exists_int_abs_sub_lt_of_cos_lt {t w : ℝ} (hw0 : 0 ≤ w)
    (h : Real.cos w < Real.cos t) : ∃ k : ℤ, |t - k * (2 * Real.pi)| < w := by
  obtain ⟨k, hk⟩ := exists_int_sub_mem_Ioc t
  refine ⟨k, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : |t - k * (2 * Real.pi)| ≤ Real.pi := abs_le.2 ⟨hk.1.le, hk.2⟩
  have h2 : Real.cos (t - k * (2 * Real.pi)) = Real.cos t := Real.cos_sub_int_mul_two_pi t k
  have h3 : Real.cos |t - k * (2 * Real.pi)| ≤ Real.cos w :=
    Real.cos_le_cos_of_nonneg_of_le_pi hw0 h1 hcon
  rw [Real.cos_abs, h2] at h3
  linarith

/-- For `w ≤ π`, a real number `t` with `cos t ≤ cos w` differs by an integer multiple of `2π`
from a point of `[w, 2π - w]`. -/
theorem exists_int_sub_mem_Icc_of_cos_le {t w : ℝ} (hw : w ≤ Real.pi)
    (h : Real.cos t ≤ Real.cos w) :
    ∃ k : ℤ, t - k * (2 * Real.pi) ∈ Set.Icc w (2 * Real.pi - w) := by
  obtain ⟨k, hk⟩ := exists_int_sub_mem_Ioc t
  have h2 : Real.cos (t - k * (2 * Real.pi)) = Real.cos t := Real.cos_sub_int_mul_two_pi t k
  have h1 : |t - k * (2 * Real.pi)| ≤ Real.pi := abs_le.2 ⟨hk.1.le, hk.2⟩
  have h3 : w ≤ |t - k * (2 * Real.pi)| := by
    by_contra hcon
    rw [not_le] at hcon
    have h4 : Real.cos w < Real.cos |t - k * (2 * Real.pi)| :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hw hcon
    rw [Real.cos_abs, h2] at h4
    linarith
  rcases le_abs.1 h3 with h5 | h5
  · exact ⟨k, h5, by linarith [hk.2]⟩
  · refine ⟨k - 1, ?_, ?_⟩
    · push_cast
      linarith [hk.1]
    · push_cast
      linarith

/-- A knot in supporting position is isotopic to a knot that runs along the second coordinate
axis near the parameter `0`: it is still at the origin for the parameter `0` and in the half-space
`x ≤ 0`, and for `|t| ≤ w` its first and third coordinates vanish while the second has positive
derivative.  The isotopy multiplies the first and third coordinates by `1 - u χ`, with `χ` a bump
function of the parameter supported near `0`; it moves no point across the rest of the knot since
the second coordinate is monotone near `0` and the rest of the knot stays away from the plane
`x = 0`. -/
theorem exists_isotopic_flat_of_supporting
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (ha : K 0 0 = 0)
    (hb : ∀ t, K 0 t 0 ≤ 0) (hc : ∀ t, K 0 t 0 = 0 → K 0 t = 0)
    (hd : 0 < deriv (fun s => K 0 s 1) 0) :
    ∃ (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (w : ℝ),
      K.IsotopicB K' ∧ 0 < w ∧ w < Real.pi ∧ K' 0 0 = 0 ∧ (∀ t, K' 0 t 0 ≤ 0) ∧
      (∀ t, |t| ≤ w → K' 0 t 0 = 0 ∧ K' 0 t 2 = 0) ∧
      ∀ t, |t| ≤ w → 0 < deriv (fun s => K' 0 s 1) t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- coordinates
  have hKs : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  have hcoord : ∀ j : Fin 3, ContDiff ℝ ∞ fun t => K 0 t j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hKs
  have hcper : ∀ (j : Fin 3) (k : ℤ) (t : ℝ), K 0 (t - k * (2 * Real.pi)) j = K 0 t j := by
    intro j k t
    rw [(K.periodic 0).sub_int_mul_eq k]
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, x = fun t => K 0 t 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = fun t => K 0 t 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℝ, z = fun t => K 0 t 2 := ⟨_, rfl⟩
  have hxs : ContDiff ℝ ∞ x := hx ▸ hcoord 0
  have hys : ContDiff ℝ ∞ y := hy ▸ hcoord 1
  have hzs : ContDiff ℝ ∞ z := hz ▸ hcoord 2
  have hxp : ∀ (k : ℤ) (t : ℝ), x (t - k * (2 * Real.pi)) = x t := fun k t => by
    rw [hx]; exact hcper 0 k t
  have hyp : ∀ (k : ℤ) (t : ℝ), y (t - k * (2 * Real.pi)) = y t := fun k t => by
    rw [hy]; exact hcper 1 k t
  have hK : ∀ t, K 0 t = !₂[x t, y t, z t] := fun t => by
    rw [hx, hy, hz]; exact (vec3_eta _).symm
  have hx0 : x 0 = 0 := by rw [hx]; simp [ha]
  have hy0 : y 0 = 0 := by rw [hy]; simp [ha]
  have hxle : ∀ t, x t ≤ 0 := fun t => by rw [hx]; exact hb t
  have hdy : 0 < deriv y 0 := by rw [hy]; exact hd
  -- the derivative of `y` is continuous and periodic
  have hdyc : Continuous (deriv y) := hys.continuous_deriv (by simp)
  have hdyp : ∀ (k : ℤ) (t : ℝ), deriv y (t - k * (2 * Real.pi)) = deriv y t := by
    intro k t
    have h1 : (fun s => y (s - k * (2 * Real.pi))) = y := funext fun s => hyp k s
    have h2 := deriv_comp_sub_const (f := y) (k * (2 * Real.pi)) t
    rw [h1] at h2
    exact h2.symm
  -- the big window
  obtain ⟨δ, hδ, hδy⟩ : ∃ δ > 0, ∀ t, |t| < δ → 0 < deriv y t := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv y t := hdyc.continuousAt.eventually (lt_mem_nhds hdy)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun t ht => h2 (by simpa [Real.dist_eq] using ht)⟩
  obtain ⟨w₀, hw₀, hw₀δ, hw₀π⟩ : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < δ ∧ w₀ < Real.pi := by
    refine ⟨min δ Real.pi / 2, by positivity, ?_, ?_⟩
    · have := min_le_left δ Real.pi
      have h2 : 0 < min δ Real.pi := lt_min hδ hpi
      linarith
    · have := min_le_right δ Real.pi
      have h2 : 0 < min δ Real.pi := lt_min hδ hpi
      linarith
  have hW1 : ∀ t, Real.cos w₀ < Real.cos t → 0 < deriv y t := by
    intro t ht
    obtain ⟨k, hk⟩ := exists_int_abs_sub_lt_of_cos_lt hw₀.le ht
    rw [← hdyp k t]
    exact hδy _ (hk.trans hw₀δ)
  have hmono : StrictMonoOn y (Set.Ioo (-w₀) w₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hys.continuous.continuousOn
    intro t ht
    rw [interior_Ioo] at ht
    exact hδy t ((abs_lt.2 ⟨ht.1, ht.2⟩).trans hw₀δ)
  have hW2 : ∀ s t, Real.cos w₀ < Real.cos s → Real.cos w₀ < Real.cos t → y s = y t →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro s t hs ht hst
    obtain ⟨k, hk⟩ := exists_int_abs_sub_lt_of_cos_lt hw₀.le hs
    obtain ⟨m, hm⟩ := exists_int_abs_sub_lt_of_cos_lt hw₀.le ht
    have h1 : y (s - k * (2 * Real.pi)) = y (t - m * (2 * Real.pi)) := by
      rw [hyp, hyp, hst]
    have h2 := hmono.injOn (abs_lt.1 hk) (abs_lt.1 hm) h1
    refine ⟨k - m, ?_⟩
    push_cast
    linarith
  -- the gap of the rest of the knot
  obtain ⟨η, hη, hW3⟩ : ∃ η > 0, ∀ t, Real.cos t ≤ Real.cos w₀ → x t ≤ -η := by
    have hne : (Set.Icc w₀ (2 * Real.pi - w₀)).Nonempty := Set.nonempty_Icc.2 (by linarith)
    obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hxs.continuous.continuousOn
    have hneg : x ts < 0 := by
      rcases lt_or_eq_of_le (hxle ts) with h | h
      · exact h
      · exfalso
        have h1 : K 0 ts = K 0 0 := by
          rw [ha]
          apply hc
          rw [hx] at h
          exact h
        obtain ⟨-, k, hk⟩ := K.injective h1
        rw [sub_zero] at hk
        have h2 : (0 : ℝ) < k := by
          by_contra hcon
          rw [not_lt] at hcon
          have : (k : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
          linarith [hts.1]
        have h3 : (k : ℝ) < 1 := by
          by_contra hcon
          rw [not_lt] at hcon
          have : (1 : ℝ) * (2 * Real.pi) ≤ k * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hcon (by positivity)
          linarith [hts.2]
        have h4 : (0 : ℤ) < k := by exact_mod_cast h2
        have h5 : k < (1 : ℤ) := by exact_mod_cast h3
        omega
    refine ⟨-x ts, by linarith, fun t ht => ?_⟩
    obtain ⟨k, hk⟩ := exists_int_sub_mem_Icc_of_cos_le hw₀π.le ht
    rw [neg_neg, ← hxp k t]
    exact hmax hk
  -- the small window
  obtain ⟨δ₁, hδ₁, hδ₁x⟩ : ∃ δ₁ > 0, ∀ t, |t| < δ₁ → -η < x t := by
    have h0 : -η < x 0 := by rw [hx0]; linarith
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), -η < x t := hxs.continuous.continuousAt.eventually (lt_mem_nhds h0)
    obtain ⟨δ₁, hδ₁, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ₁, hδ₁, fun t ht => h2 (by simpa [Real.dist_eq] using ht)⟩
  obtain ⟨w₁, hw₁, hw₁δ, hw₁w⟩ : ∃ w₁ : ℝ, 0 < w₁ ∧ w₁ < δ₁ ∧ w₁ < w₀ := by
    refine ⟨min δ₁ w₀ / 2, by positivity, ?_, ?_⟩
    · have := min_le_left δ₁ w₀
      have h2 : 0 < min δ₁ w₀ := lt_min hδ₁ hw₀
      linarith
    · have := min_le_right δ₁ w₀
      have h2 : 0 < min δ₁ w₀ := lt_min hδ₁ hw₀
      linarith
  have hW4 : ∀ t, Real.cos w₁ < Real.cos t → -η < x t := by
    intro t ht
    obtain ⟨k, hk⟩ := exists_int_abs_sub_lt_of_cos_lt hw₁.le ht
    rw [← hxp k t]
    exact hδ₁x _ (hk.trans hw₁δ)
  have hc01 : Real.cos w₀ < Real.cos w₁ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hw₁.le hw₀π.le hw₁w
  have hc12 : Real.cos w₁ < Real.cos (w₁ / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  -- the bump function
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = fun t =>
      Real.smoothTransition ((Real.cos t - Real.cos w₁) / (Real.cos (w₁ / 2) - Real.cos w₁)) :=
    ⟨_, rfl⟩
  have hχs : ContDiff ℝ ∞ χ := by
    rw [hχ]
    exact Real.smoothTransition.contDiff.comp ((Real.contDiff_cos.sub contDiff_const).div_const _)
  have hχ0 : ∀ t, Real.cos t ≤ Real.cos w₁ → χ t = 0 := by
    intro t ht
    rw [hχ]
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  have hχ1 : ∀ t, Real.cos (w₁ / 2) ≤ Real.cos t → χ t = 1 := by
    intro t ht
    rw [hχ]
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hχnn : ∀ t, 0 ≤ χ t := fun t => by rw [hχ]; exact Real.smoothTransition.nonneg _
  have hχle : ∀ t, χ t ≤ 1 := fun t => by rw [hχ]; exact Real.smoothTransition.le_one _
  have hχp : Function.Periodic χ (2 * Real.pi) := fun t => by
    rw [hχ]
    simp only [Real.cos_add_two_pi]
  -- the family of curves
  have hΓs : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (!₂[(1 - p.1 * χ p.2) * x p.2, y p.2, (1 - p.1 * χ p.2) * z p.2] :
        EuclideanSpace ℝ (Fin 3)) :=
    contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  have hγs : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ =>
      (!₂[(1 - u * χ t) * x t, y t, (1 - u * χ t) * z t] : EuclideanSpace ℝ (Fin 3)) :=
    fun u => contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  have hper : ∀ u : ℝ, Function.Periodic (fun t : ℝ =>
      (!₂[(1 - u * χ t) * x t, y t, (1 - u * χ t) * z t] : EuclideanSpace ℝ (Fin 3)))
      (2 * Real.pi) := by
    intro u t
    have h1 : K 0 (t + 2 * Real.pi) = K 0 t := K.periodic 0 t
    have hx' : x (t + 2 * Real.pi) = x t := by rw [hx]; simp only [h1]
    have hy' : y (t + 2 * Real.pi) = y t := by rw [hy]; simp only [h1]
    have hz' : z (t + 2 * Real.pi) = z t := by rw [hz]; simp only [h1]
    simp only [hx', hy', hz', hχp t]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, deriv (fun t : ℝ =>
      (!₂[(1 - u * χ t) * x t, y t, (1 - u * χ t) * z t] : EuclideanSpace ℝ (Fin 3))) t ≠ 0 := by
    intro u _ t
    by_cases h : Real.cos w₀ < Real.cos t
    · intro h0
      have h1 := deriv_euclidean_apply ((hγs u).differentiable (by simp) t) 1
      rw [h0] at h1
      have h2 : (fun s : ℝ => (!₂[(1 - u * χ s) * x s, y s, (1 - u * χ s) * z s] :
          EuclideanSpace ℝ (Fin 3)) 1) = y := rfl
      rw [h2] at h1
      have h3 := hW1 t h
      rw [← h1] at h3
      simp at h3
    · rw [not_lt] at h
      have h1 : (fun s : ℝ => (!₂[(1 - u * χ s) * x s, y s, (1 - u * χ s) * z s] :
          EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 t] K 0 := by
        have hopen : IsOpen {s : ℝ | Real.cos s < Real.cos w₁} :=
          isOpen_lt Real.continuous_cos continuous_const
        filter_upwards [hopen.mem_nhds (show Real.cos t < Real.cos w₁ by linarith)] with s hs
        rw [hK s, hχ0 s (le_of_lt hs)]
        simp
      rw [h1.deriv_eq]
      exact K.deriv_ne_zero 0 t
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t,
      (!₂[(1 - u * χ s) * x s, y s, (1 - u * χ s) * z s] : EuclideanSpace ℝ (Fin 3)) =
        !₂[(1 - u * χ t) * x t, y t, (1 - u * χ t) * z t] →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu s t hst
    have hst0 : (1 - u * χ s) * x s = (1 - u * χ t) * x t := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hst
      simpa using this
    have hst1 : y s = y t := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hst
      simpa using this
    -- a point moved by the modification is not met by the rest of the knot
    have hfar : ∀ s t, Real.cos w₁ < Real.cos s → Real.cos t ≤ Real.cos w₀ →
        (1 - u * χ s) * x s ≠ (1 - u * χ t) * x t := by
      intro s t hs ht h
      have h1 : χ t = 0 := hχ0 t (by linarith)
      have h2 : -η < x s := hW4 s hs
      have h3 : x t ≤ -η := hW3 t ht
      have h4 : x s ≤ (1 - u * χ s) * x s := by
        have h5 : 0 ≤ u * χ s := mul_nonneg hu.1 (hχnn s)
        nlinarith [hxle s]
      rw [h1] at h
      linarith
    by_cases hs : Real.cos w₁ < Real.cos s
    · by_cases ht : Real.cos t ≤ Real.cos w₀
      · exact absurd hst0 (hfar s t hs ht)
      · exact hW2 s t (by linarith) (not_le.1 ht) hst1
    · by_cases ht : Real.cos w₁ < Real.cos t
      · by_cases hs' : Real.cos s ≤ Real.cos w₀
        · exact absurd hst0.symm (hfar t s ht hs')
        · exact hW2 s t (not_le.1 hs') (by linarith) hst1
      · rw [not_lt] at hs ht
        have h1 : K 0 s = K 0 t := by
          rw [hχ0 s hs, hχ0 t ht] at hst
          rw [hK s, hK t]
          simpa using hst
        exact (K.injective h1).2
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, K' 0 t = !₂[(1 - χ t) * x t, y t, (1 - χ t) * z t] := by
    refine ⟨ofContDiff (fun _ t => !₂[(1 - 1 * χ t) * x t, y t, (1 - 1 * χ t) * z t])
      (fun _ => hγs 1) (fun _ => hper 1) (fun _ => hderiv 1 h1mem)
      (fun i j s t h => ⟨Subsingleton.elim i j, hinj 1 h1mem s t h⟩), fun t => ?_⟩
    simp
  have hiso : K.IsotopicB K' := by
    refine isotopic_of_curveFamily K K'
      (fun u _ t => !₂[(1 - u * χ t) * x t, y t, (1 - u * χ t) * z t]) (fun _ => hΓs)
      (fun u _ _ => hper u) (fun u hu _ => hderiv u hu)
      (fun u hu i j s t h => ⟨Subsingleton.elim i j, hinj u hu s t h⟩) ?_ ?_
    · intro i t
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi, hK t]
      simp
    · intro i t
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi, hK' t]
      simp
  have hw₂π : w₁ / 2 < Real.pi := by linarith
  refine ⟨K', w₁ / 2, hiso, by positivity, hw₂π, ?_, ?_, ?_, ?_⟩
  · rw [hK', hx0, hy0]
    have : z 0 = 0 := by rw [hz]; simp [ha]
    rw [this]
    simp [vec3_zero]
  · intro t
    rw [hK']
    have h1 : 0 ≤ 1 - χ t := by linarith [hχle t]
    exact mul_nonpos_of_nonneg_of_nonpos h1 (hxle t)
  · intro t ht
    have h1 : χ t = 1 := hχ1 t (cos_le_cos_of_abs_le ht hw₂π.le)
    rw [hK', h1]
    simp
  · intro t ht
    have h1 : (fun s => K' 0 s 1) = y := by
      funext s
      rw [hK']
      rfl
    rw [h1]
    apply hW1
    have h2 := cos_le_cos_of_abs_le ht hw₂π.le
    linarith

end Link

end Knot
