/-
A map of a surface with a handle to the circle which has a section.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Rotation
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CircleMap

/-!
# Maps to the circle with a section

A surface with a handle, given in the coordinates of a torus with a hole, has a map to the circle
which is constant off the handle, has a connected regular fibre, and maps a circle on the handle
identically to the circle.

## Main definitions

* `InstantonKnot.sectionAngle`: the angle of the map in the coordinates of the torus.

## Main results

* `InstantonKnot.exists_map_with_section`: the map.
-/

open scoped ContDiff Manifold Topology
open Set Function Real
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function on the plane which grows by one in the direction of `i`.  It is constant next to the
Gaussian integers, and it is the imaginary part over the line of real part `1/2`. -/
def sectionAngle (z : ℂ) : ℝ :=
  z.im + smoothTransition (2 * cos (2 * π * z.re)) * (turns z.im - z.im)

theorem contDiff_sectionAngle : ContDiff ℝ ∞ sectionAngle := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact him.add ((smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_cos.comp (contDiff_const.mul hre)))).mul ((contDiff_turns.comp him).sub him))

theorem sectionAngle_add (z : ℂ) (m n : ℤ) : sectionAngle (z + ⟨m, n⟩) = sectionAngle z + n := by
  have h1 : 2 * π * (z.re + m) = 2 * π * z.re + m * (2 * π) := by ring
  simp only [sectionAngle, Complex.add_re, Complex.add_im, turns_add_int, h1,
    cos_add_int_mul_two_pi]
  ring

theorem sectionAngle_half (y : ℝ) : sectionAngle ⟨1 / 2, y⟩ = y := by
  rw [sectionAngle, mul_one_div, mul_div_cancel_left₀ _ two_ne_zero, cos_pi,
    smoothTransition.zero_of_nonpos (by norm_num), zero_mul, add_zero]

/-- The angle is between the imaginary part and the number of turns. -/
theorem abs_sectionAngle_lt {z : ℂ} (h : |z.im| < 1 / 2) : |sectionAngle z| < 1 / 2 :=
  abs_lt.2 ((convex_Ioo (-(1 / 2) : ℝ) (1 / 2)).add_smul_sub_mem (abs_lt.1 h)
    (abs_lt.1 (abs_turns_lt h)) ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩)

/-- The angle is half an integer only on the lines in the middle between Gaussian integers. -/
theorem exists_im_eq_of_sectionAngle {z : ℂ} {k : ℤ} (h : sectionAngle z + 1 / 2 = k) :
    ∃ n : ℤ, z.im = n + 1 / 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊z.im + 1 / 2⌋ := ⟨_, rfl⟩
  have h1 := Int.floor_le (z.im + 1 / 2)
  have h2 := Int.lt_floor_add_one (z.im + 1 / 2)
  rw [← hn] at h1 h2
  refine ⟨n - 1, ?_⟩
  by_contra h3
  push_cast at h3
  have h4 : (z + ⟨(0 : ℤ), (-n : ℤ)⟩).im = z.im - n := by simp [sub_eq_add_neg]
  have h5 : |z.im - n| < 1 / 2 :=
    abs_lt.2 ⟨lt_of_le_of_ne (by linarith) fun h5 => h3 (by linarith), by linarith⟩
  have h6 := abs_lt.1 (abs_sectionAngle_lt (h4 ▸ h5))
  rw [sectionAngle_add] at h6
  push_cast at h6
  have h7 : (n : ℝ) < k := by linarith
  have h8 : (k : ℝ) < n + 1 := by linarith
  have h9 : n < k := by exact_mod_cast h7
  have h10 : k < n + 1 := by exact_mod_cast h8
  omega

/-- Next to a Gaussian integer the angle is constant. -/
theorem sectionAngle_eq_of_abs_le {z : ℂ} {m n : ℤ} (h : |z.re - m| ≤ 1 / 6)
    (h' : |z.im - n| ≤ 3 / 8) : sectionAngle z = n := by
  have h1 : 1 / 2 ≤ cos (2 * π * z.re) := by
    rw [← cos_sub_int_mul_two_pi _ m, show 2 * π * z.re - m * (2 * π) = 2 * π * (z.re - m) by ring,
      ← cos_abs, abs_mul, abs_of_pos two_pi_pos, ← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (by nlinarith [pi_pos])
  have h2 := turns_add_int (z.im - n) n
  rw [turns_eq_zero h', sub_add_cancel, zero_add] at h2
  rw [sectionAngle, smoothTransition.one_of_one_le (by linarith), h2]
  ring

/-- The angle grows upwards in the middle between the Gaussian integers. -/
theorem exists_hasDerivAt_sectionAngle (x : ℝ) :
    ∃ a ≠ 0, HasDerivAt (fun t : ℝ => sectionAngle ⟨x, t⟩) a (1 / 2) := by
  have h1 := (hasDerivAt_stair (fun q => (q / 2 : ℤ)) (q := 1) (τ := 4 * (1 / 2) + 3 / 2)
    (by norm_num) (by norm_num)).comp (1 / 2 : ℝ)
      (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 4).add_const (3 / 2))
  have h2 := smoothTransition.nonneg (2 * cos (2 * π * x))
  have h3 := smoothTransition.le_one (2 * cos (2 * π * x))
  have h4 := deriv_smoothTransition_pos (t := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨_, ne_of_gt ?_, (hasDerivAt_id (1 / 2 : ℝ)).add
    ((h1.sub (hasDerivAt_id _)).const_mul (smoothTransition (2 * cos (2 * π * x))))⟩
  norm_num
  rcases h3.lt_or_eq with h5 | h5
  · nlinarith [mul_nonneg h2 h4.le]
  · rw [h5]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R] {p : ℂ → R}

/-- The two directions of a torus with a hole exchanged. -/
theorem _root_.FurtherProofs.PropertyP.IsHoledTorus.swap (h : IsHoledTorus I p) :
    IsHoledTorus I fun z => p ⟨z.im, z.re⟩ := by
  have hs {z : ℂ} (hz : z ∈ holedPlane) : (⟨z.im, z.re⟩ : ℂ) ∈ holedPlane := fun m n =>
    (hz n m).symm
  refine ⟨fun z hz => ?_, fun z z' hz hz' => (h.eq_iff _ _ (hs hz) (hs hz')).trans
    ⟨fun ⟨m, n, e⟩ => ⟨n, m, ?_⟩, fun ⟨m, n, e⟩ => ⟨n, m, ?_⟩⟩⟩
  · let e : ℂ ≃L[ℝ] ℂ := Complex.equivRealProdCLM.trans
      ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm)
    exact IsLocalDiffeomorphAt.comp I R (e.toDiffeomorph.isLocalDiffeomorph z)
      (h.isLocalDiffeomorphAt _ (hs hz))
  · exact Complex.ext (congrArg Complex.im e) (congrArg Complex.re e)
  · exact Complex.ext (congrArg Complex.im e) (congrArg Complex.re e)

theorem exp_two_pi_mul_half : Circle.exp (2 * π * (1 / 2)) = -1 := by
  rw [mul_one_div, mul_div_cancel_left₀ _ two_ne_zero]
  exact Circle.ext (by simp)

/-- The points of the middle lines lie off the hole. -/
theorem mk_half_mem_holedPlane (t : ℝ) :
    (⟨1 / 2, t⟩ : ℂ) ∈ holedPlane ∧ (⟨t, 1 / 2⟩ : ℂ) ∈ holedPlane :=
  ⟨fun m _ => Or.inl (lt_abs_sub_intCast (by norm_num) m),
    fun _ n => Or.inr (lt_abs_sub_intCast (by norm_num) n)⟩

/-- A smooth map of a surface with a handle to the circle, with a given angle. -/
theorem exists_map_sectionAngle [T2Space R] (h : IsHoledTorus I p) :
    ∃ f : R → Circle, ContMDiff I (𝓡 1) ∞ f ∧
      (∀ z ∈ holedPlane, f (p z) = Circle.exp (2 * π * (sectionAngle z + 1 / 2))) ∧
        ∀ x ∉ p '' holedPlane, f x = -1 := by
  have hF : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ fun z : ℂ => Circle.exp (2 * π * (sectionAngle z + 1 / 2)) :=
    contMDiff_circleExp.comp (contDiff_const.mul (contDiff_sectionAngle.add
      contDiff_const)).contMDiff
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_descend isOpen_holedPlane h.isLocalDiffeomorphAt
    hF.contMDiffOn (fun z hz z' hz' hzz' => by
      obtain ⟨m, n, rfl⟩ := (h.eq_iff z z' hz hz').1 hzz'
      refine (exp_two_pi_mul_eq_iff _ _).2 ⟨-n, ?_⟩
      rw [sectionAngle_add]
      push_cast
      ring) fun _ => -1
  refine ⟨f, fun x => ?_, hf1, hf2⟩
  by_cases hx : x ∈ p '' holedPlane
  · obtain ⟨z, hz, rfl⟩ := hx
    exact hf3 z hz
  let K : Set ℂ := Icc (1 / 6) (5 / 6) ×ℂ Icc 0 1 ∪ Icc 0 1 ×ℂ Icc (3 / 8) (5 / 8)
  have hK : K ⊆ holedPlane := fun z hz m n => hz.imp
    (fun hz => lt_abs_sub_intCast ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ m)
    fun hz => lt_abs_sub_intCast ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ n
  have hKc : IsClosed (p '' K) := (((isCompact_Icc.reProdIm isCompact_Icc).union
    (isCompact_Icc.reProdIm isCompact_Icc)).image_of_continuousOn
      (h.continuousOn.mono hK)).isClosed
  refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => -1) ?_
  filter_upwards [hKc.isOpen_compl.mem_nhds fun hx' => hx (image_mono hK hx')] with y hy
  by_cases hy' : y ∈ p '' holedPlane
  · obtain ⟨z, hz, rfl⟩ := hy'
    have h1 : p (z + ⟨(-⌊z.re⌋ : ℤ), (-⌊z.im⌋ : ℤ)⟩) = p z := h.add_eq hz _ _
    have h2 : (z + ⟨(-⌊z.re⌋ : ℤ), (-⌊z.im⌋ : ℤ)⟩).re = Int.fract z.re := by
      simp [Int.fract, sub_eq_add_neg]
    have h3 : (z + ⟨(-⌊z.re⌋ : ℤ), (-⌊z.im⌋ : ℤ)⟩).im = Int.fract z.im := by
      simp [Int.fract, sub_eq_add_neg]
    have h4 : z + ⟨(-⌊z.re⌋ : ℤ), (-⌊z.im⌋ : ℤ)⟩ ∉ K := fun h4 => hy ⟨_, h4, h1⟩
    have h5 : ∀ r : ℝ, Int.fract r ∈ Icc (0 : ℝ) 1 := fun r =>
      ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
    simp only [K, mem_union, Complex.mem_reProdIm, h2, h3, h5, and_true, true_and, not_or, mem_Icc,
      not_and_or, not_le] at h4
    rw [hf1 z hz, sectionAngle_eq_of_abs_le (m := round z.re) (n := round z.im)
      (by rw [abs_sub_round_eq_min]; exact min_le_iff.2 (h4.1.imp le_of_lt fun h => by linarith))
      (by rw [abs_sub_round_eq_min]; exact min_le_iff.2 (h4.2.imp le_of_lt fun h => by linarith)),
      mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, one_mul, exp_two_pi_mul_half]
  · exact hf2 y hy'

/-- **A map of a surface with a handle to the circle**, with a section. -/
theorem exists_map_with_section [T2Space R] (h : IsHoledTorus I p) :
    ∃ (f : R → Circle) (c : Circle → R), ContMDiff I (𝓡 1) ∞ f ∧ ContMDiff (𝓡 1) I ∞ c ∧
      LeftInverse f c ∧ (∃ x ∉ range c, f x = -1) ∧ IsConnected {x | f x = 1} ∧
        (∀ x, f x = 1 → mfderiv I 𝓘(ℝ, ℂ) (fun x => (f x : ℂ)) x ≠ 0) ∧
          (∀ t : ℝ, c (Circle.exp (2 * π * t)) = p ⟨1 / 2, t - 1 / 2⟩) ∧
            (∀ z ∈ holedPlane, f (p z) = Circle.exp (2 * π * (sectionAngle z + 1 / 2))) ∧
              ∀ x ∉ p '' holedPlane, f x = -1 := by
  obtain ⟨f, hf, hf1, hf2⟩ := exists_map_sectionAngle h
  let c : Circle → R := fun ζ => p ⟨1 / 2, surjInv exp_two_pi_mul_surjective ζ - 1 / 2⟩
  have hc : ∀ t, c (Circle.exp (2 * π * t)) = p ⟨1 / 2, t - 1 / 2⟩ := fun t => by
    obtain ⟨k, hk⟩ := (exp_two_pi_mul_eq_iff _ t).1
      (surjInv_eq exp_two_pi_mul_surjective (Circle.exp (2 * π * t)))
    refine (congrArg p ?_).trans (h.add_eq (mk_half_mem_holedPlane (t - 1 / 2)).1 0 k)
    rw [hk]
    apply Complex.ext <;> simp
    ring
  have hcs : ContMDiff (𝓡 1) I ∞ c := by
    refine (Manifold.isLocalDiffeomorph_circleExp_mul two_pi_pos.ne').contMDiff_of_comp
      exp_two_pi_mul_surjective ?_
    have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => (⟨1 / 2, t - 1 / 2⟩ : ℂ) :=
      (Complex.equivRealProdCLM.symm.contDiff.comp
        (contDiff_const.prodMk (contDiff_id.sub contDiff_const))).contMDiff
    rw [show c ∘ (fun t => Circle.exp (2 * π * t)) = p ∘ fun t => ⟨1 / 2, t - 1 / 2⟩ from funext hc]
    exact fun t => ContMDiffAt.comp (g := p) t
      (h.isLocalDiffeomorphAt _ (mk_half_mem_holedPlane _).1).contMDiffAt (hg t)
  have hz : (⟨1 / 4, 0⟩ : ℂ) ∈ holedPlane := fun m _ => Or.inl (lt_abs_sub_intCast (by norm_num) m)
  have hfib : ∀ x, f x = 1 → ∃ t : ℝ, p ⟨t, 1 / 2⟩ = x := fun x hx => by
    by_cases hx' : x ∈ p '' holedPlane
    · obtain ⟨z, hz, rfl⟩ := hx'
      rw [hf1 z hz] at hx
      obtain ⟨k, hk⟩ := (exp_two_pi_mul_eq_iff (sectionAngle z + 1 / 2) 0).1 (by simpa using hx)
      obtain ⟨n, hn⟩ := exists_im_eq_of_sectionAngle (k := k) (by rw [hk, zero_add])
      refine ⟨z.re, (h.add_eq (mk_half_mem_holedPlane _).2 0 n).symm.trans (congrArg p ?_)⟩
      apply Complex.ext
      · simp
      · simp [hn, add_comm]
    · have h1 := congrArg ((↑) : Circle → ℂ) ((hf2 x hx').symm.trans hx)
      norm_num at h1
  refine ⟨f, c, hf, hcs, fun ζ => ?_, ⟨p ⟨1 / 4, 0⟩, ?_, ?_⟩, ?_, fun x hx h0 => ?_, hc, hf1, hf2⟩
  · obtain ⟨t, rfl⟩ := exp_two_pi_mul_surjective ζ
    rw [hc, hf1 _ (mk_half_mem_holedPlane _).1, sectionAngle_half, sub_add_cancel]
  · rintro ⟨ζ, hζ⟩
    obtain ⟨m, n, hm⟩ := (h.eq_iff _ _ (mk_half_mem_holedPlane _).1 hz).1 hζ
    have h1 : (1 / 4 : ℝ) = 1 / 2 + m := congrArg Complex.re hm
    have h2 : ((4 * m : ℤ) : ℝ) = (-1 : ℤ) := by push_cast; linarith
    have h3 : 4 * m = -1 := by exact_mod_cast h2
    omega
  · rw [hf1 _ hz, sectionAngle, turns_eq_zero (by norm_num), sub_zero, mul_zero, add_zero, zero_add,
      exp_two_pi_mul_half]
  · have h1 : {x | f x = 1} = range fun t : ℝ => p ⟨t, 1 / 2⟩ := by
      refine Subset.antisymm hfib (range_subset_iff.2 fun t => ?_)
      have h2 : turns (1 / 2) = 1 / 2 := by
        rw [turns_eq (q := 1) (by norm_num) (by norm_num)]
        norm_num [smoothTransition_half]
      show f _ = 1
      rw [hf1 _ (mk_half_mem_holedPlane t).2, sectionAngle, h2, sub_self, mul_zero, add_zero,
        add_halves, mul_one, Circle.exp_two_pi]
    rw [h1]
    exact isConnected_range (h.continuousOn.comp_continuous
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))
        fun t => (mk_half_mem_holedPlane t).2)
  · obtain ⟨t, rfl⟩ := hfib x hx
    obtain ⟨a, ha, had⟩ := exists_hasDerivAt_sectionAngle t
    have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun s : ℝ => (⟨t, s⟩ : ℂ) :=
      (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    have h1 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun x => (f x : ℂ)) (p ⟨t, 1 / 2⟩) 0 :=
      h0 ▸ ((Manifold.contMDiff_circle_coe.comp hf).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := h1.comp (1 / 2 : ℝ) (((h.isLocalDiffeomorphAt _
      (mk_half_mem_holedPlane t).2).contMDiffAt.comp (1 / 2 : ℝ) (hg _)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h2
    have h3 : HasFDerivAt (fun s : ℝ => (f (p ⟨t, s⟩) : ℂ)) (0 : ℝ →L[ℝ] ℂ) (1 / 2) :=
      h2.hasFDerivAt
    have h4 := (((had.add_const (1 / 2)).const_mul (2 * π)).ofReal_comp.mul_const Complex.I).cexp
    have h5 := h4.unique (h3.hasDerivAt.congr_of_eventuallyEq ?_)
    · exact ha (by simpa [Complex.exp_ne_zero, pi_ne_zero] using h5)
    · filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
        (isOpen_holedPlane.mem_nhds (mk_half_mem_holedPlane t).2)] with s hs
      exact (congrArg ((↑) : Circle → ℂ) (hf1 _ hs)).symm

end FurtherProofs.InstantonKnot
