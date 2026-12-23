/-
The angle between two frames over a half disc.
-/
import Canon.Lemmas.KnotContact.WeightUnique
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CappingPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearestFrame
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# The angle between two frames over a half disc

Two frames over one unit vector differ by a turn about it.  Let two families of frames over a half
disc agree on the half circle and near some marked boundary points.  The nearest frames over unit
vectors, to which none of them is opposite, then differ by a continuous angle along the boundary,
that vanishes at the two ends and consists of whole turns near the marked points.

## Main definition

* `KnotContact.frameTurn`: the turn between two frames.

## Main results

* `KnotContact.exists_angle_halfDisc`: angles of maps of a half disc to the circle.
* `KnotContact.exists_angle_nearestFrame`: the angle between the nearest frames.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

/-- The turn from the frame `T` to the frame `T'` over one vector, as a complex number. -/
def frameTurn (T T' : sphere (0 : ℍ[ℝ]) 1) : ℂ :=
  ⟨(star (T : ℍ[ℝ]) * T').re, (star (T : ℍ[ℝ]) * T').imI⟩

theorem tendsto_frameTurn {α : Type*} {F : Filter α} {f f' : α → sphere (0 : ℍ[ℝ]) 1}
    {T T' : sphere (0 : ℍ[ℝ]) 1} (hf : Tendsto f F (𝓝 T)) (hf' : Tendsto f' F (𝓝 T')) :
    Tendsto (fun a => frameTurn (f a) (f' a)) F (𝓝 (frameTurn T T')) := by
  have h : Tendsto (fun a => star (f a : ℍ[ℝ]) * f' a) F (𝓝 (star (T : ℍ[ℝ]) * T')) :=
    ((continuous_subtype_val.tendsto T).comp hf).star.mul
      ((continuous_subtype_val.tendsto T').comp hf')
  exact (Complex.equivRealProdCLM.symm.continuous.tendsto (_, _)).comp
    (((Quaternion.continuous_re.tendsto _).comp h).prodMk_nhds
      ((Quaternion.continuous_imI.tendsto _).comp h))

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

theorem frameTurn_mul_halfTurn (T : sphere (0 : ℍ[ℝ]) 1) (t : ℝ) :
    frameTurn T (T * halfTurn (2 * t)) = Complex.exp (t * Complex.I) := by
  have h : star (T : ℍ[ℝ]) * ((T * halfTurn (2 * t) : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) =
      halfTurn (2 * t) := by
    rw [unitSphere.coe_mul, ← mul_assoc, star_mul_sphere, one_mul]
  have h2 : 2 * t / 2 = t := by ring
  rw [frameTurn, h]
  exact Complex.ext ((congrArg Real.cos h2).trans (Complex.exp_ofReal_mul_I_re _).symm)
    ((congrArg Real.sin h2).trans (Complex.exp_ofReal_mul_I_im _).symm)

theorem frameTurn_self (T : sphere (0 : ℍ[ℝ]) 1) : frameTurn T T = 1 := by
  simpa [halfTurn_zero] using frameTurn_mul_halfTurn T 0

variable {T T' : sphere (0 : ℍ[ℝ]) 1}

theorem exists_eq_mul_halfTurn_two_mul (h : (adPair T').1 = (adPair T).1) :
    ∃ t, T' = T * halfTurn (2 * t) := by
  obtain ⟨t, ht⟩ := exists_eq_mul_halfTurn h
  exact ⟨t / 2, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩

theorem norm_frameTurn (h : (adPair T').1 = (adPair T).1) : ‖frameTurn T T'‖ = 1 := by
  obtain ⟨t, rfl⟩ := exists_eq_mul_halfTurn_two_mul h
  rw [frameTurn_mul_halfTurn, Complex.norm_exp_ofReal_mul_I]

theorem eq_mul_halfTurn (h : (adPair T').1 = (adPair T).1) {φ : ℝ}
    (hφ : frameTurn T T' = Complex.exp (φ * Complex.I)) : T' = T * halfTurn (2 * φ) := by
  obtain ⟨t, rfl⟩ := exists_eq_mul_halfTurn_two_mul h
  rw [frameTurn_mul_halfTurn] at hφ
  have hc := congrArg Complex.re hφ
  have hs := congrArg Complex.im hφ
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hc
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at hs
  have h2 (t : ℝ) : 2 * t / 2 = t := by ring
  have h3 : halfTurn (2 * t) = halfTurn (2 * φ) := Subtype.ext <| QuaternionAlgebra.ext
    (by simpa only [halfTurn, h2] using hc) (by simpa only [halfTurn, h2] using hs) rfl rfl
  rw [h3]

/-- **Maps of a half disc to the circle** that are constant on the half circle have continuous
angles that vanish at its two ends. -/
theorem exists_angle_halfDisc {m r : ℝ} (hr : 0 ≤ r) {W : ℂ → ℂ}
    (hW : ContinuousOn W {z | z ∈ upperHalf ∧ ‖z - m‖ ≤ r})
    (hn : ∀ z ∈ upperHalf, ‖z - m‖ ≤ r → ‖W z‖ = 1)
    (h1 : ∀ z ∈ upperHalf, ‖z - m‖ = r → W z = 1) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc (m - r) (m + r)) ∧ φ (m - r) = 0 ∧ φ (m + r) = 0 ∧
      ∀ t ∈ Icc (m - r) (m + r), W t = Complex.exp (φ t * Complex.I) := by
  set D : Set ℂ := {z | z ∈ upperHalf ∧ ‖z - m‖ ≤ r} with hD
  have hDc : Convex ℝ D := by
    convert (convex_halfSpace_im_ge 0).inter (convex_closedBall (m : ℂ) r) using 1
    ext z
    simp [hD, upperHalf, dist_eq_norm]
  have hm : (m : ℂ) ∈ D := by simp [hD, upperHalf, hr]
  have hreal {t : ℝ} (ht : t ∈ Icc (m - r) (m + r)) : (t : ℂ) ∈ D := by
    refine ⟨by simp [upperHalf], ?_⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := hDc.contractibleSpace ⟨_, hm⟩
  have := hDc.locallyPathConnectedSpace
  have hne (z : D) : W z ≠ 0 := norm_ne_zero_iff.1 (hn _ z.2.1 z.2.2 ▸ one_ne_zero)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun z : D => W z, continuousOn_iff_continuous_domRestrict.1 hW⟩ (a₀ := ⟨_, hm⟩)
    (Complex.exp_log (hne ⟨_, hm⟩)) hne
  obtain ⟨l, hl⟩ : ∃ l : ℂ → ℝ, ∀ z : D, l z = (L z).im := by
    classical
    exact ⟨fun z => if hz : z ∈ D then (L ⟨z, hz⟩).im else 0, by simp⟩
  have hlc : ContinuousOn l D := continuousOn_iff_continuous_domRestrict.2
    ((Complex.continuous_im.comp L.continuous).congr fun z => (hl z).symm)
  have hlW {z : ℂ} (hz : z ∈ D) : W z = Complex.exp (l z * Complex.I) := by
    have h : Complex.exp (L ⟨z, hz⟩) = W z := congrFun hL ⟨z, hz⟩
    have h0 : (L ⟨z, hz⟩).re = 0 := by
      have := hn _ hz.1 hz.2
      rwa [← h, Complex.norm_exp, Real.exp_eq_one_iff] at this
    rw [← h, hl ⟨z, hz⟩]
    congr 1
    exact Complex.ext (by simp [h0]) (by simp)
  -- the half circle
  let c : ℝ → ℂ := fun θ => m + r * Complex.exp (θ * Complex.I)
  have hc {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) : c θ ∈ upperHalf ∧ ‖c θ - m‖ = r := by
    constructor
    · simpa [c, upperHalf, Complex.exp_ofReal_mul_I_im] using
        mul_nonneg hr (Real.sin_nonneg_of_mem_Icc hθ)
    · simp [c, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  have hint {z : ℂ} (hz : z ∈ D) (h : W z = 1) : ∃ n : ℤ, l z / (2 * Real.pi) = n := by
    rw [hlW hz, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, (div_eq_iff (by positivity)).2 ?_⟩
    simpa using congrArg Complex.im hn
  have hcD {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) : c θ ∈ D := ⟨(hc hθ).1, (hc hθ).2.le⟩
  have hends := eq_of_isPreconnected_of_integer isPreconnected_Icc
    (f := fun θ => l (c θ) / (2 * Real.pi)) ((hlc.comp (by fun_prop) fun _ => hcD).div_const _)
    (fun θ hθ => hint (hcD hθ) (h1 _ (hc hθ).1 (hc hθ).2)) (left_mem_Icc.2 Real.pi_pos.le)
    (right_mem_Icc.2 Real.pi_pos.le)
  have e₀ : c 0 = (m + r : ℝ) := by simp [c]
  have e₁ : c Real.pi = (m - r : ℝ) := by simp [c, sub_eq_add_neg]
  have hr' : m - r ∈ Icc (m - r) (m + r) := ⟨le_rfl, by linarith⟩
  have h0 : Complex.exp (l (m - r : ℝ) * Complex.I) = 1 := by
    rw [← hlW (hreal hr'), ← e₁]
    exact h1 _ (hc (right_mem_Icc.2 Real.pi_pos.le)).1 (hc (right_mem_Icc.2 Real.pi_pos.le)).2
  refine ⟨fun t => l t - l (m - r : ℝ), (hlc.comp (by fun_prop) fun _ => hreal).sub
    continuousOn_const,
    sub_self _, ?_, fun t ht => ?_⟩
  · rw [e₀, e₁, div_left_inj' (by positivity)] at hends
    exact sub_eq_zero.2 hends
  · rw [hlW (hreal ht), Complex.ofReal_sub, sub_mul, Complex.exp_sub, h0, div_one]

/-- **The angle between two frames over a half disc** that agree on its half circle and near the
punctures. -/
theorem exists_angle_nearestFrame {ι : Type*} [Finite ι] {x : ι → ℝ} {m r : ℝ} (hr : 0 ≤ r)
    {P : ℂ → ℍ[ℝ]} {G G' : ℂ → sphere (0 : ℍ[ℝ]) 1} (hG : Continuous G) (hG' : Continuous G')
    (hP : ContinuousOn P {z | z ∈ upperHalf ∧ ∀ i, z ≠ x i})
    (hsq : ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → P z * P z = -1)
    (h : ∀ z ∈ upperHalf, ‖z - m‖ ≤ r → (∀ i, z ≠ x i) → (adPair (G z)).1 ≠ -P z)
    (h' : ∀ z ∈ upperHalf, ‖z - m‖ ≤ r → (∀ i, z ≠ x i) → (adPair (G' z)).1 ≠ -P z)
    (hc : ∀ z : ℂ, r ≤ ‖z - m‖ → G z = G' z)
    (hx : ∀ i, |x i - m| ≤ r → |x i - m| < r ∧ ∀ᶠ z in 𝓝 (x i : ℂ), G z = G' z) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc (m - r) (m + r)) ∧ φ (m - r) = 0 ∧ φ (m + r) = 0 ∧
      (∀ t ∈ Icc (m - r) (m + r), (∀ i, t ≠ x i) →
        nearestFrame (P t) (G' t) = nearestFrame (P t) (G t) * halfTurn (2 * φ t)) ∧
      ∀ i, x i ∈ Icc (m - r) (m + r) → ∃ n : ℤ, ∀ᶠ t in 𝓝 (x i), φ t = 2 * Real.pi * n := by
  classical
  let W : ℂ → ℂ := fun z =>
    if ∀ i, z ≠ x i then frameTurn (nearestFrame (P z) (G z)) (nearestFrame (P z) (G' z)) else 1
  have h1 {z : ℂ} (e : G z = G' z) : W z = 1 := by
    by_cases hz : ∀ i, z ≠ x i
    · simp only [W, if_pos hz, e, frameTurn_self]
    · exact if_neg hz
  have hpair {z : ℂ} (hz : z ∈ upperHalf) (hz' : ‖z - m‖ ≤ r) (hz'' : ∀ i, z ≠ x i) :
      (adPair (nearestFrame (P z) (G' z))).1 = (adPair (nearestFrame (P z) (G z))).1 :=
    (adPair_nearestFrame (hsq z hz hz'') (h' z hz hz' hz'')).trans
      (adPair_nearestFrame (hsq z hz hz'') (h z hz hz' hz'')).symm
  have hW : ContinuousOn W {z | z ∈ upperHalf ∧ ‖z - m‖ ≤ r} := fun z hz => by
    by_cases hz' : ∀ i, z ≠ x i
    · have hn : ∀ᶠ w : ℂ in 𝓝 z, ∀ i, w ≠ x i :=
        eventually_all.2 fun i => eventually_ne_nhds (hz' i)
      have hP' : Tendsto P (𝓝[{z | z ∈ upperHalf ∧ ‖z - m‖ ≤ r}] z) (𝓝 (P z)) :=
        (hP z ⟨hz.1, hz'⟩).mono_of_mem_nhdsWithin <| by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with w hw hw' using
            ⟨hw.1, hw'⟩
      refine Tendsto.congr' (f₁ := fun z => frameTurn (nearestFrame (P z) (G z))
        (nearestFrame (P z) (G' z))) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hn] with w hw using (if_pos hw).symm
      · rw [show W z = _ from if_pos hz']
        exact tendsto_frameTurn
          (tendsto_nearestFrame hP' ((hG.tendsto z).mono_left nhdsWithin_le_nhds)
            (h z hz.1 hz.2 hz'))
          (tendsto_nearestFrame hP' ((hG'.tendsto z).mono_left nhdsWithin_le_nhds)
            (h' z hz.1 hz.2 hz'))
    · push Not at hz'
      obtain ⟨i, rfl⟩ := hz'
      have hi : |x i - m| ≤ r := by
        simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hz.2
      refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => (1 : ℂ)) ?_
        (h1 (hx i hi).2.self_of_nhds)
      filter_upwards [nhdsWithin_le_nhds (hx i hi).2] with w hw using h1 hw
  obtain ⟨φ, hφ, hφ₀, hφ₁, hφW⟩ := exists_angle_halfDisc hr hW (fun z hz hz' => by
    by_cases hz'' : ∀ i, z ≠ x i
    · simp only [W, if_pos hz'', norm_frameTurn (hpair hz hz' hz'')]
    · simp [W, if_neg hz'']) fun z hz hz' => h1 (hc z hz'.ge)
  refine ⟨φ, hφ, hφ₀, hφ₁, fun t ht hti => ?_, fun i hi => ?_⟩
  · have hti' : ∀ i, (t : ℂ) ≠ x i := fun i e => hti i (by exact_mod_cast e)
    have ht' : ‖(t : ℂ) - m‖ ≤ r := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact eq_mul_halfTurn (hpair (by simp [upperHalf]) ht' hti')
      ((if_pos hti').symm.trans (hφW t ht))
  · obtain ⟨hlt, hnear⟩ := hx i (abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩)
    have hint {t : ℝ} (ht : t ∈ Icc (m - r) (m + r)) (e : G t = G' t) :
        ∃ n : ℤ, φ t = 2 * Real.pi * n := by
      have h2 := hφW t ht
      rw [h1 e, eq_comm, Complex.exp_eq_one_iff] at h2
      obtain ⟨n, hn⟩ := h2
      refine ⟨n, ?_⟩
      have h3 := congrArg Complex.im hn
      simp at h3
      linarith
    obtain ⟨n, hn⟩ := hint hi hnear.self_of_nhds
    have hnhds : Icc (m - r) (m + r) ∈ 𝓝 (x i) :=
      Icc_mem_nhds (by linarith [(abs_lt.1 hlt).1]) (by linarith [(abs_lt.1 hlt).2])
    refine ⟨n, ?_⟩
    filter_upwards [hnhds, Complex.continuous_ofReal.continuousAt.eventually hnear,
      ((hφ _ hi).continuousAt hnhds).eventually (ball_mem_nhds _ Real.two_pi_pos)] with t ht ht' hd
    obtain ⟨n', hn'⟩ := hint ht ht'
    rw [Real.dist_eq, hn', hn, ← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_right Real.two_pi_pos] at hd
    have h2 : n' - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hd)
    rw [hn', sub_eq_zero.1 h2]

end KnotContact
