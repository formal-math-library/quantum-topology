/-
Every knot in Euclidean 3-space is isotopic to one that contains a straight segment.
-/
import Canon.Lemmas.Knot.StandardCap.Supporting
import Canon.Lemmas.Knot.StandardCap.Window

/-!
# Knots with a straight segment

Every knot in `ℝ³` is isotopic to a knot `k` in the half-space `x ≤ 0` that runs upwards along
the segment `{0} × [-1, 1] × {0}` of the second coordinate axis, passing through the origin at the
parameter `0`, and whose remaining part lies outside the closed unit ball
(`Knot.exists_isotopic_segment`).  This is the first step towards the standard position of a knot
used for connected sums.  The last step of the proof is a homothety
(`Knot.exists_isotopic_segment_of_flat`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- **Segment position from a flat piece.**  Let `K₂` be a knot of `ℝ³` in the half-space
`x ≤ 0` which is at the origin for the parameter `0` and, for `|t| ≤ w`, lies on the second
coordinate axis with increasing second coordinate.  Then a homothety of ratio `c > 0` carries
`K₂` to an isotopic knot `k` which, for the parameters in `[-w, w]`, runs upwards along that
axis from a point below `(0, -1, 0)` through the origin to a point above `(0, 1, 0)`, and for
the other parameters of a period is outside the closed unit ball. -/
theorem exists_isotopic_segment_of_flat
    (K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {w : ℝ}
    (hw : 0 < w) (hwπ : w < Real.pi) (ha₂ : K₂ 0 0 = 0) (hb₂ : ∀ t, K₂ 0 t 0 ≤ 0)
    (hflat : ∀ t, |t| ≤ w → K₂ 0 t 0 = 0 ∧ K₂ 0 t 2 = 0)
    (hdpos : ∀ t, |t| ≤ w → 0 < deriv (fun s => K₂ 0 s 1) t) :
    ∃ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (c : ℝ),
      0 < c ∧ K₂.IsotopicB k ∧ (∀ t, k 0 t = c • K₂ 0 t) ∧
      (∀ t ∈ Set.Icc (-w) w, (k 0 t) 0 = 0 ∧ (k 0 t) 2 = 0) ∧
      (∀ t ∈ Set.Icc (-w) w, 0 < deriv (fun s => (k 0 s) 1) t) ∧
      (k 0 0) 1 = 0 ∧ (k 0 (-w)) 1 < -1 ∧ 1 < (k 0 w) 1 ∧
      (∀ t ∈ Set.Ioo w (-w + 2 * Real.pi), 1 < ‖k 0 t‖) ∧
      ∀ t, (k 0 t) 0 ≤ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK₂c : Continuous (K₂ 0) := (K₂.contDiff 0).continuous
  -- the distance from the origin to the rest of the knot
  have hne : (Set.Icc w (2 * Real.pi - w)).Nonempty := Set.nonempty_Icc.2 (by linarith)
  obtain ⟨ts, hts, hmin⟩ := isCompact_Icc.exists_isMinOn hne hK₂c.norm.continuousOn
  have hr : 0 < ‖K₂ 0 ts‖ := by
    rw [norm_pos_iff]
    intro h
    have h1 : K₂ 0 ts = K₂ 0 0 := by rw [h, ha₂]
    obtain ⟨-, j, hj⟩ := K₂.injective h1
    rw [sub_zero] at hj
    have h2 : (0 : ℝ) < j := by
      by_contra hcon
      rw [not_lt] at hcon
      have : (j : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
      linarith [hts.1]
    have h3 : (j : ℝ) < 1 := by
      by_contra hcon
      rw [not_lt] at hcon
      have : (1 : ℝ) * (2 * Real.pi) ≤ j * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hcon (by positivity)
      linarith [hts.2]
    have h4 : (0 : ℤ) < j := by exact_mod_cast h2
    have h5 : j < (1 : ℤ) := by exact_mod_cast h3
    omega
  have hfar : ∀ t ∈ Set.Icc w (2 * Real.pi - w), ‖K₂ 0 ts‖ ≤ ‖K₂ 0 t‖ := fun t ht => hmin ht
  -- homothety
  have hcpos : 0 < 2 / ‖K₂ 0 ts‖ := by positivity
  obtain ⟨K₃, h23, hK₃⟩ := Link.exists_isotopic_smul K₂ hcpos
  have hnorm : ∀ t ∈ Set.Icc w (2 * Real.pi - w), 2 ≤ ‖K₃ 0 t‖ := by
    intro t ht
    rw [hK₃, norm_smul, Real.norm_of_nonneg hcpos.le, div_mul_eq_mul_div, le_div_iff₀ hr]
    have := hfar t ht
    linarith
  -- the second coordinate along the segment
  have hy : ∀ t, K₃ 0 t 1 = 2 / ‖K₂ 0 ts‖ * K₂ 0 t 1 := fun t => by
    rw [hK₃]
    simp
  have hys : ContDiff ℝ ∞ fun t => K₂ 0 t 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (K₂.contDiff 0)
  have hfun : (fun s => K₃ 0 s 1) = fun s => 2 / ‖K₂ 0 ts‖ * K₂ 0 s 1 := funext hy
  have hd₃ : ∀ t, |t| ≤ w → 0 < deriv (fun s => K₃ 0 s 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => 2 / ‖K₂ 0 ts‖ * K₂ 0 s 1)
        (2 / ‖K₂ 0 ts‖ * deriv (fun s => K₂ 0 s 1) t) t :=
      ((hys.differentiable (by simp) t).hasDerivAt).const_mul _
    rw [hfun, h1.deriv]
    exact mul_pos hcpos (hdpos t ht)
  have hmono : StrictMonoOn (fun s => K₃ 0 s 1) (Set.Icc (-w) w) := by
    have hcont : Continuous fun s => K₃ 0 s 1 :=
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (K₃.contDiff 0)).continuous
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    exact hd₃ t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
  have hzero : K₃ 0 0 = 0 := by rw [hK₃, ha₂, smul_zero]
  have hflat₃ : ∀ t, |t| ≤ w → K₃ 0 t 0 = 0 ∧ K₃ 0 t 2 = 0 := by
    intro t ht
    obtain ⟨h0, h2⟩ := hflat t ht
    rw [hK₃]
    simp [h0, h2]
  have hnormy : ∀ t, |t| ≤ w → ‖K₃ 0 t‖ = |K₃ 0 t 1| := by
    intro t ht
    obtain ⟨h0, h2⟩ := hflat₃ t ht
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, h0, h2]
    simp [Real.sqrt_sq_eq_abs]
  have hw_mem : w ∈ Set.Icc (-w) w := ⟨by linarith, le_refl w⟩
  have hnw_mem : -w ∈ Set.Icc (-w) w := ⟨le_refl _, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-w) w := ⟨by linarith, hw.le⟩
  have hy0 : K₃ 0 0 1 = 0 := by rw [hzero]; rfl
  have hyw : 0 < K₃ 0 w 1 := by
    have := hmono h0_mem hw_mem hw
    simp only [hy0] at this
    exact this
  have hynw : K₃ 0 (-w) 1 < 0 := by
    have := hmono hnw_mem h0_mem (by linarith : -w < 0)
    simp only [hy0] at this
    exact this
  refine ⟨K₃, 2 / ‖K₂ 0 ts‖, hcpos, h23, hK₃ 0, ?_, ?_, hy0, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hflat₃ t (abs_le.2 ⟨ht.1, ht.2⟩)
  · intro t ht
    exact hd₃ t (abs_le.2 ⟨ht.1, ht.2⟩)
  · have h1 : 2 ≤ ‖K₃ 0 (-w)‖ := by
      have h2 : K₃ 0 (-w) = K₃ 0 (-w + 2 * Real.pi) := (K₃.periodic 0 (-w)).symm
      rw [h2]
      exact hnorm _ ⟨by linarith, by linarith⟩
    rw [hnormy (-w) (by rw [abs_neg, abs_of_pos hw]), abs_of_neg hynw] at h1
    linarith
  · have h1 : 2 ≤ ‖K₃ 0 w‖ := hnorm _ ⟨le_refl w, by linarith⟩
    rw [hnormy w (by rw [abs_of_pos hw]), abs_of_pos hyw] at h1
    linarith
  · intro t ht
    have h1 : 2 ≤ ‖K₃ 0 t‖ := hnorm t ⟨ht.1.le, by linarith [ht.2]⟩
    linarith
  · intro t
    rw [hK₃]
    have := hb₂ t
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hcpos.le this

/-- Every knot `K` in `ℝ³` is isotopic to a knot `k` of the following shape: there is a parameter
interval `[a, b]` around `0`, shorter than the period, along which `k` lies on the second
coordinate axis and moves upwards, from a point below `(0, -1, 0)` through the origin (at the
parameter `0`) to a point above `(0, 1, 0)`; for the other parameters of a period `k` is outside
the closed unit ball; and `k` lies in the half-space `x ≤ 0`. -/
theorem exists_isotopic_segment
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ),
      k.IsotopicB K ∧ a < 0 ∧ 0 < b ∧ b - a < 2 * Real.pi ∧
      (∀ t ∈ Set.Icc a b, (k 0 t) 0 = 0 ∧ (k 0 t) 2 = 0) ∧
      (∀ t ∈ Set.Icc a b, 0 < deriv (fun s => (k 0 s) 1) t) ∧
      (k 0 0) 1 = 0 ∧ (k 0 a) 1 < -1 ∧ 1 < (k 0 b) 1 ∧
      (∀ t ∈ Set.Ioo b (a + 2 * Real.pi), 1 < ‖k 0 t‖) ∧
      ∀ t, (k 0 t) 0 ≤ 0 := by
  obtain ⟨K₁, h01, ha₁, hb₁, hc₁, hd₁⟩ := Link.exists_isotopic_supporting K
  obtain ⟨K₂, w, h12, hw, hwπ, ha₂, hb₂, hflat, hdpos⟩ :=
    Link.exists_isotopic_flat_of_supporting K₁ ha₁ hb₁ hc₁ hd₁
  obtain ⟨k, c, -, h23, -, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_isotopic_segment_of_flat K₂ hw hwπ ha₂ hb₂ hflat hdpos
  exact ⟨k, -w, w, ((h01.trans h12).trans h23).symm, by linarith, hw, by linarith, h1, h2, h3, h4,
    h5, h6, h7⟩

end Knot
