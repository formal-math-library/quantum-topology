/-
The covering of the closed manifold of a knot on which its two dual functions have square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Generation
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Lifts
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CompactCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PairTwist
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.NarrowDual

/-!
# The covering of the two dual functions

The covering on which finitely many functions without zeros have square roots is the quotient
covering of the changes of the signs.  For the two dual functions of the closed manifold of a knot
it is trivial on the meridian, and the two circles of the torus part change one sign each.

## Main results

* `FurtherProofs.PropertyP.RootData.isQuotientCoveringMap_proj`
* `FurtherProofs.PropertyP.isOddCover_proj`, `FurtherProofs.PropertyP.pathConnectedSpace_cover`
-/

open Set Filter Function Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

/-- The covering is the quotient covering of the changes of the signs. -/
theorem RootData.isQuotientCoveringMap_proj {ι W : Type*} [TopologicalSpace W] [Finite ι]
    (a : RootData ι W) : IsQuotientCoveringMap a.proj (ι → ℤˣ) where
  __ := isLocalHomeomorph_proj.isOpenMap.isQuotientMap continuous_proj fun w => by
    choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (a.toFun i w) two_pos
    exact ⟨⟨(w, z), hz⟩, rfl⟩
  continuous_const_smul g := isClosedEmbedding_val.isInducing.continuous_iff.2
    (continuous_proj.prodMk (continuous_pi fun i => continuous_const.mul (continuous_root i)))
  apply_eq_iff_mem_orbit {p p'} := eq_comm.trans proj_eq_iff
  disjoint p := by
    refine ⟨(localInverse p).source, (localInverse p).open_source.mem_nhds fun i => ?_, ?_⟩
    · show 0 < (a.root i p / a.root i p).re
      rw [div_self (root_ne_zero i p)]
      exact one_pos
    · rintro g ⟨_, ⟨p', hp', rfl⟩, h⟩
      exact eq_one_of_smul_eq ((localInverse p).injOn h hp' (proj_smul g p'))

/-- A continuous square root of a constant is constant. -/
theorem eq_of_sq_eq {u : ℝ → ℂ} (hu : Continuous u) (h0 : ∀ s, u s ≠ 0)
    (h : ∀ s t, u s ^ 2 = u t ^ 2) (s t : ℝ) : u s = u t := by
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq hu.continuousOn
    (continuousOn_const (c := u t)) (fun x _ => h x t) (fun _ => h0 t) with h1 | h1
  · exact h1 (mem_univ s)
  · exact absurd (self_eq_neg.1 (h1 (mem_univ t))) (h0 t)

/-- A square root of a curve that goes once round the circle changes its sign. -/
theorem eq_neg_of_sq_eq {u f : ℝ → ℂ} (hu : Continuous u) (h : ∀ s, u s ^ 2 = f s) {a m b : ℝ}
    (ham : a < m) (hmb : m < b) (ha : f a = 1) (hm : f m = -1) (hb : f b = 1)
    (hf : ∀ s, ‖f s‖ = 1) (hf1 : ∀ s ∈ Icc a b, f s = -1 → s = m)
    (h1 : ∀ s ∈ Icc a m, 0 ≤ (f s).im) (h2 : ∀ s ∈ Icc m b, (f s).im ≤ 0) : u b = -u a := by
  have hua : u a * u a = 1 := by rw [← pow_two, h, ha]
  let p : ℝ → ℂ := fun s => u a * u s
  have hp : Continuous p := continuous_const.mul hu
  have hp2 : ∀ s, p s * p s = f s := fun s => by
    linear_combination u s * u s * hua + h s
  have him : ∀ s, (f s).im = 2 * ((p s).re * (p s).im) := fun s => by
    rw [← hp2, Complex.mul_im]
    ring
  have h0 : ∀ s ∈ Icc a b, (p s).re = 0 → s = m := fun s hs h0 => by
    refine hf1 s hs ?_
    have h3 : f s = ((-(p s).im ^ 2 : ℝ) : ℂ) := by
      rw [← hp2]
      apply Complex.ext <;> simp [h0, pow_two]
    have h4 := hf s
    rw [h3, Complex.norm_real, norm_neg, Real.norm_of_nonneg (sq_nonneg _)] at h4
    rw [h3, h4]
    simp
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, m ∉ uIcc x y → 0 < (p x).re → 0 < (p y).re :=
    fun x hx y hy hxy hpx => not_le.1 fun hpy => by
      obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (a := x) (b := y)
        (Complex.continuous_re.comp hp).continuousOn (mem_uIcc_of_ge hpy hpx.le)
      exact hxy (h0 s (uIcc_subset_Icc hx hy hs) hs0 ▸ hs)
  have hm1 : 0 ≤ (p m).im := by
    refine ge_of_tendsto ((Complex.continuous_im.comp hp).continuousWithinAt (s := Iio m)) ?_
    filter_upwards [Ioo_mem_nhdsLT ham] with s hs
    have h3 : 0 < (p s).re := key a ⟨le_rfl, (ham.trans hmb).le⟩ s ⟨hs.1.le, (hs.2.trans hmb).le⟩
      (fun h => by rw [uIcc_of_le hs.1.le] at h; exact hs.2.not_ge h.2) (by simp [p, hua])
    have h4 := h1 s ⟨hs.1.le, hs.2.le⟩
    rw [him] at h4
    exact nonneg_of_mul_nonneg_right (show 0 ≤ (p s).re * (p s).im by linarith) h3
  have hm2 : (p m).im ≠ 0 := fun h3 => by
    have h4 := congrArg Complex.re (hp2 m)
    rw [hm, Complex.mul_re, h3] at h4
    norm_num at h4
    nlinarith [mul_self_nonneg (p m).re]
  have hb1 : ¬ 0 < (p b).re := fun h3 => by
    refine hm2 (le_antisymm ?_ hm1)
    refine le_of_tendsto ((Complex.continuous_im.comp hp).continuousWithinAt (s := Ioi m)) ?_
    filter_upwards [Ioo_mem_nhdsGT hmb] with s hs
    have h5 : 0 < (p s).re := key b ⟨(ham.trans hmb).le, le_rfl⟩ s ⟨(ham.trans hs.1).le, hs.2.le⟩
      (fun h => by rw [uIcc_of_ge hs.2.le] at h; exact hs.1.not_ge h.1) h3
    have h4 := h2 s ⟨hs.1.le, hs.2.le⟩
    rw [him] at h4
    exact nonpos_of_mul_nonpos_right (show (p s).re * (p s).im ≤ 0 by linarith) h5
  rcases mul_self_eq_one_iff.1 ((hp2 b).trans hb) with h3 | h3
  · exact absurd (by rw [h3]; exact one_pos) hb1
  · linear_combination u a * h3 - u b * hua

variable {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L)

/-- The dual functions on the edges of the square. -/
theorem dual_side {p : Circle} {z : ℂ} (hz : squareInTorus p z ∈ piece)
    (hz' : squareInTorus p z ∉ openSquare) :
    waistDual T (side T (squareInTorus p z)) = waist (Circle.exp (Real.pi / 2 * z.re)) ∧
      surfaceDual T (side T (squareInTorus p z)) = -(Circle.exp (Real.pi * z.im) : ℂ) := by
  rw [side_of_mem T hz]
  refine ⟨(waistDual_inr T _).trans
    (congrArg (fun c : Circle => waist c) (torusCoord_one _ _ _)), ?_⟩
  refine (glueFun_inr T (g := fun y => innerDual y.1)
    (fun x hx => innerDual_toPiece T hx) _).trans ?_
  exact (if_neg hz').trans (congrArg (fun c : Circle => -(c : ℂ)) (torusCoord_two _ _ _))

/-- The points below the square and those off the right half of the circle. -/
theorem squareInTorus_notMem_openSquare {p : Circle} {z : ℂ}
    (h : z.im = -1 ∨ Real.cos (Real.pi / 2 * z.re) ≤ 0) : squareInTorus p z ∉ openSquare := by
  rintro ⟨h1, h2⟩
  rw [squareInTorus, torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h1
  rw [squareInTorus, torusCoord_two, h.resolve_right h1.not_ge, mul_neg_one, Circle.coe_exp,
    Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I] at h2
  norm_num [Complex.mem_slitPlane_iff] at h2

/-- The imaginary part of the map of the circle. -/
theorem im_waist (z : ℂ) :
    (waist z).im = ‖waistVector z‖⁻¹ * (Real.smoothTransition (-2 * z.re) * z.im) := by
  simp [waist, waistVector]

/-- A square root of the map of the circle changes its sign along the circle. -/
theorem eq_neg_of_sq_eq_waist {u : ℝ → ℂ} (hu : Continuous u)
    (h : ∀ s : ℝ, u s ^ 2 = waist (Circle.exp (Real.pi / 2 * s))) : u 3 = -u (-1) := by
  have hre : ∀ t : ℝ, (Circle.exp t : ℂ).re = Real.cos t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ t : ℝ, (Circle.exp t : ℂ).im = Real.sin t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h1 : ∀ t : ℝ, 0 ≤ Real.cos t → waist (Circle.exp t) = 1 := fun t ht =>
    waist_of_re_nonneg ((hre t).symm ▸ ht)
  have hpi := Real.pi_pos
  refine eq_neg_of_sq_eq hu h (m := 2) (by norm_num) (by norm_num) (h1 _ ?_) ?_ (h1 _ ?_)
    (fun s => norm_waist _) (fun s hs hs1 => ?_) (fun s hs => ?_) fun s hs => ?_
  · rw [mul_neg_one, Real.cos_neg, Real.cos_pi_div_two]
  · rw [waist_eq_neg_one_iff]
    congr 1
    ring
  · rw [show Real.pi / 2 * 3 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      neg_zero]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((waist_eq_neg_one_iff _).1 hs1)
    have h2 : s = 2 + 4 * m := by
      have h3 : Real.pi * s = Real.pi * (2 + 4 * m) := by linear_combination 2 * hm
      exact mul_left_cancel₀ hpi.ne' h3
    obtain rfl : m = 0 := by
      have h3 : (-1 : ℝ) < m := by linarith [hs.1]
      have h4 : (m : ℝ) < 1 := by linarith [hs.2]
      norm_cast at h3 h4
      omega
    simpa using h2
  · rcases le_or_gt 0 (Real.cos (Real.pi / 2 * s)) with h2 | h2
    · rw [h1 _ h2, Complex.one_im]
    · rw [im_waist, him]
      refine mul_nonneg (by positivity) (mul_nonneg (Real.smoothTransition.nonneg _)
        (Real.sin_nonneg_of_nonneg_of_le_pi ?_ (by nlinarith [hs.2])))
      by_contra h3
      refine h2.not_ge (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [hs.1]) ?_)
      linarith
  · rw [im_waist, him]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) ?_)
    have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi / 2 * s - Real.pi)
      (by nlinarith [hs.1]) (by nlinarith [hs.2])
    rw [Real.sin_sub_pi] at h2
    linarith

/-- **The covering of the two dual functions is odd.** -/
theorem isOddCover_proj {a : RootData (Fin 2) (Closed T)} {r : ℝ} (h0 : a.toFun 0 = narrowDual T r)
    (h1 : a.toFun 1 = waistDual T) : IsOddCover T a.proj pairTwist := by
  -- the root of the function dual to the surface
  let k : a.Cover → ℂ := fun p =>
    Complex.exp (-(narrowAngle r (surfaceDual T (a.proj p)) / 2 : ℝ) * Complex.I)
  have hk : ∀ p, k p ^ 2 * narrowDual T r (a.proj p) = -surfaceDual T (a.proj p) := fun p => by
    rw [narrowDual, narrow, ← Complex.exp_nat_mul, mul_neg, ← mul_assoc, ← Complex.exp_add,
      Nat.cast_ofNat]
    push_cast
    ring_nf
    rw [Complex.exp_zero, one_mul]
  have hkc : Continuous k := by
    have h2 : Continuous fun p => narrowAngle r (surfaceDual T (a.proj p)) :=
      contDiff_narrowAngle.continuous.comp
        ((contMDiff_surfaceDual T).continuous.comp RootData.continuous_proj)
    fun_prop
  let v : Fin 2 → a.Cover → ℂ := fun i p => (if i = 0 then k p else 1) * a.root i p
  have hvc : ∀ i, Continuous (v i) := fun i => by
    refine Continuous.mul ?_ (RootData.continuous_root i)
    split_ifs
    exacts [hkc, continuous_const]
  have hv0 : ∀ (i : Fin 2) p, (if i = 0 then k p else 1 : ℂ) ≠ 0 := fun i p => by
    split_ifs
    exacts [Complex.exp_ne_zero _, one_ne_zero]
  have hne : ∀ i p, v i p ≠ 0 := fun i p => mul_ne_zero (hv0 i p) (RootData.root_ne_zero i p)
  have hsq : ∀ {p : a.Cover} {c : Circle} {z : ℂ}, a.proj p = side T (squareInTorus c z) →
      z.im = -1 ∨ Real.cos (Real.pi / 2 * z.re) ≤ 0 →
      v 0 p ^ 2 = Circle.exp (Real.pi * z.im) ∧
        v 1 p ^ 2 = waist (Circle.exp (Real.pi / 2 * z.re)) := fun {p c z} hp hz => by
    have h2 := dual_side T (p := c) (z := z) (hz.elim
      (fun h => squareInTorus_mem_piece_of_im c (Or.inl h)) (squareInTorus_mem_piece_of_re c))
      (squareInTorus_notMem_openSquare hz)
    constructor
    · rw [mul_pow, RootData.root_sq, h0, if_pos rfl, hk, hp, h2.2, neg_neg]
    · rw [mul_pow, RootData.root_sq, h1, if_neg one_ne_zero, one_pow, one_mul, hp, h2.1]
  refine ⟨a.isQuotientCoveringMap_proj, fun c hc => ?_, fun c d g h hc hd hcd hg hh => ?_⟩
  · have h2 := fun s => hsq (hc s) (Or.inl rfl)
    have hp : a.proj (c (2 * Real.pi)) = a.proj (c 0) := by
      rw [hc, hc, Circle.exp_two_pi, Circle.exp_zero]
    have hkp : k (c (2 * Real.pi)) = k (c 0) := by simp only [k, hp]
    refine RootData.Cover.ext hp fun i => ?_
    have h3 : v i (c (2 * Real.pi)) = v i (c 0) :=
      eq_of_sq_eq ((hvc i).comp c.continuous) (fun s => hne i _) (fun s t => by
        fin_cases i
        exacts [(h2 s).1.trans (h2 t).1.symm, (h2 s).2.trans (h2 t).2.symm]) _ _
    simp only [v, hkp] at h3
    exact mul_left_cancel₀ (hv0 i _) h3
  · have h2 := fun s => hsq (hc s) (Or.inl rfl)
    have h3 := fun s => hsq (hd s) (Or.inr (by simp))
    have hs : ∀ {g : Fin 2 → ℤˣ} {p p' : a.Cover}, p' = g • p → ∀ i,
        (v i p' = v i p → g i = 1) ∧ (v i p' = -v i p → g i = -1) := by
      rintro g p _ rfl i
      have h4 : ∀ e : ℤˣ, v i (g • p) = ((e : ℤ) : ℂ) * v i p → g i = e := fun e he => by
        have h5 : v i (g • p) = ((g i : ℤ) : ℂ) * v i p := mul_left_comm _ _ _
        exact Units.ext (Int.cast_injective (mul_right_cancel₀ (hne i p) (h5.symm.trans he)))
      exact ⟨fun h5 => h4 1 (by simpa using h5), fun h5 => h4 (-1) (by simpa using h5)⟩
    have hg0 : g 0 = 1 := (hs hg 0).1 (eq_of_sq_eq ((hvc 0).comp c.continuous) (fun s => hne 0 _)
      (fun s t => (h2 s).1.trans (h2 t).1.symm) _ _)
    have hg1 : g 1 = -1 := (hs hg 1).2 (eq_neg_of_sq_eq_waist ((hvc 1).comp c.continuous)
      fun s => (h2 s).2)
    have hh1 : h 1 = 1 := (hs hh 1).1 (eq_of_sq_eq ((hvc 1).comp d.continuous) (fun s => hne 1 _)
      (fun s t => (h3 s).2.trans (h3 t).2.symm) _ _)
    have hh0 : h 0 = -1 := (hs hh 0).2 (by
      have h4 : ∀ s : ℝ, (v 0 (d s) * Circle.exp (-(Real.pi / 2 * s))) ^ 2 = 1 := fun s => by
        rw [mul_pow, (h3 s).1, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul,
          ← Complex.exp_add, ← Complex.exp_zero]
        congr 1
        push_cast
        ring
      have h5 := eq_of_sq_eq (u := fun s : ℝ => v 0 (d s) * Circle.exp (-(Real.pi / 2 * s)))
        (by have := (hvc 0).comp d.continuous; fun_prop)
        (fun s => mul_ne_zero (hne 0 _) (Circle.coe_ne_zero _))
        (fun s t => (h4 s).trans (h4 t).symm) 1 (-1)
      have h6 : (Circle.exp (-(Real.pi / 2 * 1)) : ℂ) = -Complex.I := by
        rw [Circle.coe_exp]
        convert Complex.exp_neg_pi_div_two_mul_I using 2
        push_cast
        ring
      have h7 : (Circle.exp (-(Real.pi / 2 * -1)) : ℂ) = Complex.I := by
        rw [Circle.coe_exp]
        convert Complex.exp_pi_div_two_mul_I using 2
        push_cast
        ring
      simp only [h6, h7] at h5
      linear_combination Complex.I * h5 +
        (v 0 (d 1) + v 0 (d (-1))) * Complex.I_mul_I)
    simp [pairTwist, hg0, hg1, hh0, hh1, unitJ_mul_unitI]

/-- The covering of the two dual functions is path connected. -/
theorem pathConnectedSpace_cover {a : RootData (Fin 2) (Closed T)} {r : ℝ}
    (h0 : a.toFun 0 = narrowDual T r) (h1 : a.toFun 1 = waistDual T) :
    PathConnectedSpace a.Cover := by
  obtain ⟨g, h, K₁, K₂, φ, R, hco, hq⟩ := (isOddCover_proj T h0 h1).exists_isCoordinates
  have hp := a.isQuotientCoveringMap_proj
  have := L.pathConnectedSpace_complement_knot
  have := pathConnectedSpace_closed T
  set x₀ := K₁ (0, -1) with hx₀
  have hsmul : ∀ (x : Fin 2 → ℤˣ) {y z : a.Cover}, Joined y z → Joined (x • y) (x • z) :=
    fun x y z hyz => hyz.map (f := fun y : a.Cover => x • y) (hp.continuous_const_smul x)
  have hg : Joined x₀ (g • x₀) := by
    rw [hx₀, ← hco.fst_add]
    exact (PathConnectedSpace.joined _ _).map K₁.continuous
  have hh : Joined x₀ (h • x₀) := by
    rw [hx₀, hco.fst_eq_snd, ← hco.snd_add]
    exact (PathConnectedSpace.joined _ _).map K₂.continuous
  have hall : ∀ x : Fin 2 → ℤˣ, Joined x₀ (x • x₀) := fun x => by
    rcases eq_of_pairTwist_mul hq x with rfl | rfl | rfl | rfl
    · rw [one_smul]
    · exact hg
    · exact hh
    · rw [mul_smul]
      exact hg.trans (hsmul g hh)
  have key : ∀ y, Joined x₀ y := fun y => by
    obtain ⟨γ⟩ := PathConnectedSpace.joined (a.proj x₀) (a.proj y)
    obtain ⟨Γ, h2, h3⟩ := hp.isCoveringMap.exists_path_lifts γ x₀ γ.source
    obtain ⟨x, rfl⟩ := RootData.proj_eq_iff.1 ((congrFun h2 1).trans γ.target)
    exact (hall x).trans (hsmul x ⟨⟨Γ, h3, rfl⟩⟩)
  exact ⟨⟨x₀⟩, fun y z => (key y).symm.trans (key z)⟩

end FurtherProofs.PropertyP

end
