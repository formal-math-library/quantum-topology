/-
The degree of a map to the circle times the sphere counts its preimages with signs.
-/
import Canon.Lemmas.Manifold.FrameJacobianIntegral
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreDegree.CircleSphereChart
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreDegree.OpenCount
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The degree of a map to the circle times the sphere

On a closed three-manifold with a frame the integral of the pairing of a map to the circle with a
map to the sphere is `4π` times the number of preimages of a regular point, counted with the signs
of the pairing.

## Main results

* `FurtherProofs.ContactClass.exists_integral_pairing_eq_sum_sign`: the signed count.
* `FurtherProofs.ContactClass.exists_regular_antipodes`: two opposite regular points.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Manifold Matrix MeasureTheory Module SeibergWitten

noncomputable section

namespace FurtherProofs.ContactClass

/-- Every vector of space has a unit vector orthogonal to it. -/
theorem exists_dotProduct_eq_zero (p : Fin 3 → ℝ) :
    ∃ a : Fin 3 → ℝ, a ⬝ᵥ a = 1 ∧ p ⬝ᵥ a = 0 := by
  by_cases h : p 0 ^ 2 + p 1 ^ 2 = 0
  · have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
      by simp [dotProduct, Fin.sum_univ_three, h0]⟩
  · have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hs := Real.sq_sqrt hpos.le
    have hs0 := (Real.sqrt_pos.2 hpos).ne'
    refine ⟨![-p 1 / √(p 0 ^ 2 + p 1 ^ 2), p 0 / √(p 0 ^ 2 + p 1 ^ 2), 0], ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]
      field_simp
      linarith
    · simp [dotProduct, Fin.sum_univ_three]
      ring

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The signed count over the point `1` of the circle. -/
theorem exists_integral_pairing_eq_sum_sign_one
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {w : M → ℂ}
    (hw : ContMDiff I 𝓘(ℝ, ℂ) ∞ w) (hw1 : ∀ x, ‖w x‖ = 1) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {p : Fin 3 → ℝ}
    (hp : p ⬝ᵥ p = 1) (hreg : ∀ x, w x = 1 → n x = p →
      ∑ k, angularForm I w x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x ≠ 0) :
    ∃ hZ : {x | w x = 1 ∧ n x = p}.Finite,
      ∫ x, ∑ k, angularForm I w x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x
          ∂frameVolume e = 4 * π * ∑ x ∈ hZ.toFinset, (SignType.sign (∑ k,
            angularForm I w x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x) : ℝ) := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  obtain ⟨a, ha, hpa⟩ := exists_dotProduct_eq_zero p
  set J : M → ℝ := fun x =>
    ∑ k, angularForm I w x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hbv : b.addHaar = volume :=
    OrthonormalBasis.addHaar_eq_volume (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hz : Continuous fun x => n x ⬝ᵥ p := (contMDiff_dotProduct hn contMDiff_const).continuous
  set F : M → EuclideanSpace ℝ (Fin 3) := circleSphereChart w n p a
  set W : Set M := {x | w x ∈ Complex.slitPlane ∧ 0 < n x ⬝ᵥ p}
  have hW : IsOpen W := (Complex.isOpen_slitPlane.preimage hw.continuous).inter
    (isOpen_Ioi.preimage hz)
  have hdet := fun x (hx : x ∈ W) =>
    det_frameDeriv_circleSphereChart (e := e) hw hw1 hn hp ha hpa hx.1 hx.2.ne'
  have hheight : ∀ x ∈ W, centralHeight (F x 1 ^ 2 + F x 2 ^ 2) = n x ⬝ᵥ p := fun x hx =>
    centralHeight_circleSphereChart (hn1 x) hp ha hpa hx.2
  have hpr : ∀ j : Fin 3, Continuous fun u : EuclideanSpace ℝ (Fin 3) => u j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  -- the preimage of a neighbourhood of zero is compact
  have hC : {u : EuclideanSpace ℝ (Fin 3) | |u 0| < 1 / 8 ∧ u 1 ^ 2 + u 2 ^ 2 < 3} ∈ 𝓝 0 :=
    ((isOpen_lt (hpr 0).abs continuous_const).inter
      (isOpen_lt (((hpr 1).pow 2).add ((hpr 2).pow 2)) continuous_const)).mem_nhds (by simp)
  have hK : IsCompact {x | 1 / 2 ≤ (w x).re ∧ 1 / 2 ≤ n x ⬝ᵥ p} :=
    ((isClosed_le continuous_const (Complex.continuous_re.comp hw.continuous)).inter
      (isClosed_le continuous_const hz)).isCompact
  have hKC : ∀ x ∈ W, F x ∈ {u : EuclideanSpace ℝ (Fin 3) | |u 0| < 1 / 8 ∧
      u 1 ^ 2 + u 2 ^ 2 < 3} → x ∈ {x | 1 / 2 ≤ (w x).re ∧ 1 / 2 ≤ n x ⬝ᵥ p} := by
    intro x hx ⟨h0, h12⟩
    constructor
    · have hπ := Real.pi_pos
      have hre : (w x).re = Real.cos (w x).arg := by
        rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero)), hw1, div_one]
      rw [hre, ← Real.cos_pi_div_three, ← Real.cos_abs (w x).arg]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      change |(w x).arg / (2 * π)| < 1 / 8 at h0
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * π), div_lt_iff₀ (by linarith)] at h0
      nlinarith
    · rw [← hheight x hx, centralHeight, ← one_div]
      refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) ?_
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
  have hzero : ∀ x, x ∈ W ∧ F x = 0 ↔ w x = 1 ∧ n x = p := by
    intro x
    constructor
    · rintro ⟨hx, hx0⟩
      have h1 : n x ⬝ᵥ p = 1 := by rw [← hheight x hx, hx0]; simp [centralHeight]
      have harg : (w x).arg / (2 * π) = 0 :=
        congrFun (congrArg (EuclideanSpace.equiv (Fin 3) ℝ) hx0) 0
      refine ⟨?_, sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)⟩
      · have h := Complex.norm_mul_exp_arg_mul_I (w x)
        rw [(div_eq_zero_iff.1 harg).resolve_right (by positivity), hw1] at h
        simpa using h.symm
      · rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hn1, hp, dotProduct_comm p, h1]
        norm_num
    · rintro ⟨h1, h2⟩
      have h3 : p ⬝ᵥ (p ⨯₃ a) = 0 := dot_self_cross p a
      refine ⟨⟨by rw [h1]; exact Complex.one_mem_slitPlane, by rw [h2, hp]; exact one_pos⟩, ?_⟩
      simp [F, circleSphereChart, h1, h2, hpa, h3]
  have hdet' : ∀ x, x ∈ W ∧ F x = 0 → b.det (fun i => frameDeriv e i F x) = J x := fun x hx => by
    have h := (hdet x hx.1).2
    rwa [((hzero x).1 hx).2, hp, one_pow, one_mul] at h
  obtain ⟨hZ, V, hV, hcount⟩ := exists_setIntegral_comp_mul_det_eq_sum b he hW
    (fun x hx => (hdet x hx).1) hC hK (fun x hx => ⟨Complex.mem_slitPlane_iff.2
      (Or.inl (by linarith [hx.1])), by linarith [hx.2]⟩) hKC fun x hx hx0 => by
        rw [hdet' x ⟨hx, hx0⟩]
        exact hreg x ((hzero x).1 ⟨hx, hx0⟩).1 ((hzero x).1 ⟨hx, hx0⟩).2
  have hZ' : {x | w x = 1 ∧ n x = p}.Finite := hZ.subset fun x hx => (hzero x).2 hx
  refine ⟨hZ', ?_⟩
  -- a bump over a small neighbourhood of the point
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨δ, hδ, hδ8, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ δ ≤ r ^ 2 / 8 :=
    ⟨min (1 / 8) (r ^ 2 / 8), lt_min (by norm_num) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  set S : ℝ → ℝ := fun t => Real.smoothTransition ((t + δ) / (2 * δ))
  set χ : ℝ → ℝ := fun z => Real.smoothTransition ((z - (1 - δ)) / (δ / 2))
  set G : ℝ → ℝ := fun z => (1 + z) * χ z
  have hS : ContDiff ℝ ∞ S :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hG : ContDiff ℝ ∞ G := (contDiff_const.add contDiff_id).mul hχ
  have hS0 : ∀ t ≤ -δ, S t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity))
  have hS1 : ∀ t, δ ≤ t → S t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  have hG0 : ∀ z ≤ 1 - δ, G z = 0 := fun z hz => by
    simp only [G, χ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)), mul_zero]
  have hχ1 : ∀ᶠ t in 𝓝 1, χ t = 1 :=
    (lt_mem_nhds (show 1 - δ / 2 < 1 by linarith)).mono fun z hz =>
      Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  have hS' : ∀ t, δ < |t| → deriv S t = 0 := by
    intro t ht
    rcases lt_abs.1 ht with h1 | h1
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
      exact (lt_mem_nhds h1).mono fun z hz => hS1 z hz.le
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
      exact (gt_mem_nhds (lt_neg.1 h1)).mono fun z hz => hS0 z hz.le
  have hG' : ∀ z < 1 - δ, deriv G z = 0 := fun z hz => by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      ((gt_mem_nhds hz).mono fun y hy => hG0 y hy.le), deriv_const]
  have hch : Continuous fun u : EuclideanSpace ℝ (Fin 3) => centralHeight (u 1 ^ 2 + u 2 ^ 2) :=
    (Real.continuous_sqrt.comp (continuous_const.add (((hpr 1).pow 2).add ((hpr 2).pow 2)))).inv₀
      fun u => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + (u 1 ^ 2 + u 2 ^ 2) by positivity)).ne'
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => deriv S (u 0) *
    (deriv G (centralHeight (u 1 ^ 2 + u 2 ^ 2)) * centralHeight (u 1 ^ 2 + u 2 ^ 2) ^ 3) with hg
  have hgc : Continuous g := ((hS.continuous_deriv (by simp)).comp (hpr 0)).mul
    (((hG.continuous_deriv (by simp)).comp hch).mul (hch.pow 3))
  have hgV : ∀ u ∉ V, g u = 0 := by
    intro u hu
    by_contra h0
    have hu0 : |u 0| ≤ δ := not_lt.1 fun h => h0 (by simp [hg, hS' _ h])
    have hu12 : 1 - δ ≤ centralHeight (u 1 ^ 2 + u 2 ^ 2) :=
      not_lt.1 fun h => h0 (by simp [hg, hG' _ h])
    refine hu (hball ?_)
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have hu0' : u 0 ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; gcongr
    have hs := Real.sq_sqrt (show 0 ≤ 1 + (u 1 ^ 2 + u 2 ^ 2) by positivity)
    have h1 : (1 - δ) * √(1 + (u 1 ^ 2 + u 2 ^ 2)) ≤ 1 :=
      (le_inv_mul_iff₀' (Real.sqrt_pos.2 (by positivity))).1 (by simpa [centralHeight] using hu12)
    have h2 : (1 - δ) ^ 2 * (1 + (u 1 ^ 2 + u 2 ^ 2)) ≤ 1 := by
      rw [← hs, ← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) h1
    have h3 : u 1 ^ 2 + u 2 ^ 2 ≤ 3 * δ := by
      have h4 : (2 / 3 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ u 1 ^ 2 + u 2 ^ 2 by positivity)]
    nlinarith
  have hmain := hcount g hgc hgV
  rw [hbv, integral_box_bump hS hS0 hS1 hG (by linarith) hG0] at hmain
  have hsum : ∑ x ∈ hZ.toFinset, (SignType.sign (b.det fun i => frameDeriv e i F x) : ℝ) =
      ∑ x ∈ hZ'.toFinset, (SignType.sign (J x) : ℝ) :=
    Finset.sum_congr (Finset.ext fun x => by
      rw [hZ.mem_toFinset, hZ'.mem_toFinset]; exact hzero x) fun x hx => by
        rw [hdet' x ((hzero x).2 (hZ'.mem_toFinset.1 hx))]
  have hG1 : 2 * π * G 1 = 4 * π := by
    simp only [G]
    rw [hχ1.self_of_nhds]
    ring
  rw [hsum, hG1] at hmain
  rw [mul_comm, ← hmain, integral_pairing_eq_integral_bump he hw hw1 hn hn1 hp hS
    (fun t ht => hS0 t (by linarith)) (fun t ht => hS1 t (by linarith)) hχ hχ1]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) fun x hx => ?_).symm.trans
    (setIntegral_congr_fun hW.measurableSet fun x hx => ?_)
  · rcases not_and_or.1 hx with h | h
    · rw [hS', zero_mul]
      rw [Complex.mem_slitPlane_iff_arg, not_and_or, not_not, not_not] at h
      rcases h with h | h
      · rw [h, show π / (2 * π) = 1 / 2 by field_simp]
        norm_num
        linarith
      · have h1 := hw1 x
        rw [h, norm_zero] at h1
        exact absurd h1 zero_ne_one
    · rw [hG' _ (by linarith [not_lt.1 h]), zero_mul, mul_zero]
  · simp only [hg]
    rw [hheight x hx, ← (hdet x hx).2]
    change deriv S (F x 0) * _ = _
    ring

/-- **The signed count of the preimages of a regular point** of the circle times the sphere is the
integral of the pairing divided by `4π`. -/
theorem exists_integral_pairing_eq_sum_sign
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {θ : M → ℂ}
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {c : ℂ} (hc : ‖c‖ = 1)
    {p : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1)
    (hreg : ∀ x, θ x * c = 1 → n x = p →
      ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x ≠ 0) :
    ∃ hZ : {x | θ x * c = 1 ∧ n x = p}.Finite,
      ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x
          ∂frameVolume e = 4 * π * ∑ x ∈ hZ.toFinset, (SignType.sign (∑ k,
            angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x) : ℝ) := by
  have hcc : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  have h : ∀ x k, angularForm I (fun y => θ y * c) x (fun _ => e k x) =
      angularForm I θ x (fun _ => e k x) := fun x k => by
    have h1 : frameDeriv e k (fun y => θ y * c) x = frameDeriv e k θ x * c :=
      frameDeriv_clm_apply e k ((ContinuousLinearMap.mul ℝ ℂ).flip c)
        ((hθ x).mdifferentiableAt (by simp))
    rw [angularForm_apply_frame, angularForm_apply_frame, h1, map_mul, mul_mul_mul_comm, hcc,
      mul_one]
  have h1 := exists_integral_pairing_eq_sum_sign_one he (w := fun y => θ y * c)
    (((ContinuousLinearMap.mul ℝ ℂ).flip c).contDiff.comp_contMDiff hθ)
    (fun x => by rw [norm_mul, hθ1, hc, one_mul]) hn hn1 hp
  simp only [h] at h1
  exact h1 hreg

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Some two opposite points of the sphere are regular over the same point of the circle. -/
theorem exists_regular_antipodes (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) :
    ∃ (t : ℝ) (p : Fin 3 → ℝ), p ⬝ᵥ p = 1 ∧ ∀ x, θ x * Complex.exp (t * Complex.I) = 1 →
      n x = p ∨ n x = -p →
      ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x ≠ 0 := by
  set q : Fin 3 → ℝ := ![0, 0, 1]
  set a : Fin 3 → ℝ := ![1, 0, 0]
  have hq : q ⬝ᵥ q = 1 := by simp [q, dotProduct, Fin.sum_univ_three]
  have ha : a ⬝ᵥ a = 1 := by simp [a, dotProduct, Fin.sum_univ_three]
  have hqa : q ⬝ᵥ a = 0 := by simp [q, a, dotProduct, Fin.sum_univ_three]
  -- a regular value of the chart map, which takes the same value at opposite points
  have hdet := fun x (hx : θ x ∈ Complex.slitPlane ∧ n x ⬝ᵥ q ≠ 0) =>
    det_frameDeriv_circleSphereChart (e := e) hθ hθ1 hn hq ha hqa hx.1 hx.2
  obtain ⟨y, hy0, hreg⟩ := exists_regular_value_frameDeriv
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis he
    (W := {x | θ x ∈ Complex.slitPlane ∧ n x ⬝ᵥ q ≠ 0})
    ((Complex.isOpen_slitPlane.preimage hθ.continuous).inter (isOpen_compl_singleton.preimage
      (contMDiff_dotProduct hn (contMDiff_const (c := q))).continuous))
    (fun x hx => (hdet x hx).1) (V := {y : EuclideanSpace ℝ (Fin 3) | |y 0| < 1 / 4})
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.abs continuous_const) ⟨0, by simp⟩
  have hr : 0 < √(1 + (y 1 ^ 2 + y 2 ^ 2)) := Real.sqrt_pos.2 (by positivity)
  have hr2 := Real.sq_sqrt (show 0 ≤ 1 + (y 1 ^ 2 + y 2 ^ 2) by positivity)
  set r := √(1 + (y 1 ^ 2 + y 2 ^ 2))
  refine ⟨-(2 * π * y 0), ![y 1 / r, y 2 / r, 1 / r], ?_, fun x hx hxp => ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
    field_simp
    linarith
  have hπ := Real.pi_pos
  obtain ⟨hlo, hhi⟩ := abs_lt.1 (show |y 0| < 1 / 4 from hy0)
  have harg : (θ x).arg = 2 * π * y 0 := by
    have hθx : θ x = Complex.exp ((2 * π * y 0 : ℝ) * Complex.I) := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg] at hx
      exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 hx
    rw [hθx, ← Complex.log_im, Complex.log_exp (by simp; nlinarith) (by simp; nlinarith)]
    simp
  obtain ⟨s, hs, hns⟩ : ∃ s : ℝ, s ≠ 0 ∧ n x = s • ![y 1, y 2, 1] := by
    rcases hxp with h | h
    · exact ⟨r⁻¹, (inv_pos.2 hr).ne', by rw [h]; ext j; fin_cases j <;> simp [div_eq_inv_mul]⟩
    · exact ⟨-r⁻¹, (neg_neg_of_pos (inv_pos.2 hr)).ne, by
        rw [h]; ext j; fin_cases j <;> simp [div_eq_inv_mul]⟩
  have hxW : θ x ∈ Complex.slitPlane ∧ n x ⬝ᵥ q ≠ 0 := by
    refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨by rw [harg]; nlinarith,
      norm_ne_zero_iff.1 (by rw [hθ1]; exact one_ne_zero)⟩, ?_⟩
    rw [hns]
    simpa [q, dotProduct, Fin.sum_univ_three] using hs
  rw [← (hdet x hxW).2]
  refine mul_ne_zero (pow_ne_zero 3 hxW.2)
    (hreg x hxW ((EuclideanSpace.equiv (Fin 3) ℝ).injective ?_))
  ext j
  fin_cases j
  · show (θ x).arg / (2 * π) = y 0
    rw [harg]
    field_simp
  · show (n x ⬝ᵥ a) * (n x ⬝ᵥ q)⁻¹ = y 1
    rw [hns]
    simp [q, a, dotProduct, Fin.sum_univ_three]
    field_simp
  · show (n x ⬝ᵥ (q ⨯₃ a)) * (n x ⬝ᵥ q)⁻¹ = y 2
    rw [hns]
    simp [q, a, dotProduct, Fin.sum_univ_three, cross_apply]
    field_simp

end FurtherProofs.ContactClass
