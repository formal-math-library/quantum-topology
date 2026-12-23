/-
The outer part of a ring is a cylinder with two holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.AnnulusLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Double
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartSymm
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PolarNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ShiftedHoles

/-!
# Rings and holes

In polar coordinates the product of an annulus without two points and a surface is the cylinder over
the product of the surface and a circle, with two holes.

## Main results

* `FurtherProofs.PropertyP.isSquareTimes_polarHole`: the function of a hole in polar coordinates.
* `FurtherProofs.PropertyP.SurfaceNeck.IsRing.exists_outerStack`: the outer part of a ring.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The function of a hole in polar coordinates.** -/
theorem isSquareTimes_polarHole {W : Type*} [TopologicalSpace W] {U : Set W} {w : W → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hw : ContinuousOn w U) (h : ∀ x ∈ U, w x ≠ 0 ∧ w x ≠ 1) :
    IsSquareTimes U (fun x => 1 - w x) fun x =>
      (1 - (ε * Real.log ‖w x‖ : ℝ)) - (1 + (ε * Real.log ‖w x‖ : ℝ)) * (w x / ‖w x‖) := by
  have h0 : ∀ x ∈ U, ‖w x‖ ≠ 0 := fun x hx => norm_ne_zero_iff.2 (h x hx).1
  have hl : ContinuousOn (fun x => ((ε * Real.log ‖w x‖ : ℝ) : ℂ)) U :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hw.norm.log h0))
  refine .of_slitPlane (continuousOn_const.sub hw) ((continuousOn_const.sub hl).sub
    ((continuousOn_const.add hl).mul (hw.div (Complex.continuous_ofReal.comp_continuousOn hw.norm)
      fun x hx => Complex.ofReal_ne_zero.2 (h0 x hx)))) fun x hx => .inl ?_
  obtain ⟨hx0, hx1⟩ := h x hx
  obtain ⟨r, hr⟩ : ∃ r, r = ‖w x‖ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = w x / ‖w x‖ := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ norm_pos_iff.2 hx0
  have hwu : w x = r * u := by
    rw [hu, hr, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (h0 x hx))]
  have hu1 : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, norm_div, Complex.norm_real,
      norm_norm, div_self (h0 x hx), one_pow]
  rw [← hu, ← hr, hwu]
  obtain ⟨l, hl⟩ : ∃ l, l = ε * Real.log r := ⟨_, rfl⟩
  rw [← hl]
  have h2 : 0 < Complex.normSq (1 - r * u) := Complex.normSq_pos.2 (sub_ne_zero.2 (hwu ▸ hx1.symm))
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ h2
  have h3 : (((1 - l : ℂ) - (1 + l) * u).re * (1 - r * u).re +
      ((1 - l : ℂ) - (1 + l) * u).im * (1 - r * u).im) =
        (1 - u.re) * (1 + r) + (1 + u.re) * (l * (r - 1)) := by
    simp
    linear_combination r * (1 + l) * hu1
  rw [h3]
  have h4 : r ≠ 1 → 0 < l * (r - 1) := fun h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact mul_pos_of_neg_of_neg (hl ▸ mul_neg_of_pos_of_neg hε (Real.log_neg hr0 h)) (by linarith)
    · exact mul_pos (hl ▸ mul_pos hε (Real.log_pos h)) (by linarith)
  have h5 : u.re ≤ 1 := by nlinarith [mul_self_nonneg u.im]
  have h6 : -1 ≤ u.re := by nlinarith [mul_self_nonneg u.im]
  rcases h5.lt_or_eq with h5 | h5
  · have h7 : 0 ≤ l * (r - 1) := by
      rcases eq_or_ne r 1 with h | h
      · simp [h]
      · exact (h4 h).le
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
      (mul_nonneg (by linarith) h7)
  · have h7 : r ≠ 1 := fun h => hx1 <| by
      rw [hwu, h, Complex.ofReal_one, one_mul]
      refine Complex.ext h5 ?_
      rw [h5] at hu1
      exact mul_self_eq_zero.1 (by linarith)
    rw [h5, sub_self, zero_mul, zero_add]
    exact mul_pos (by norm_num) (h4 h7)

/-- A change of the time which is affine before `-3 / 4` and after `-1 / 2`. -/
theorem exists_ringTime : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    (∀ t ≤ -(3 / 4), φ t = (t - 1) / 2) ∧ ∀ t, -(1 / 2) ≤ t → φ t = (t + 1) / 2 := by
  have h0 : -(3 / 4) < (-(1 / 2) : ℝ) := by norm_num
  obtain ⟨s, hs⟩ : ∃ s, s = stepBetween (-(3 / 4)) (-(1 / 2)) := ⟨_, rfl⟩
  have hsc : ContDiff ℝ ∞ s := hs ▸ contDiff_stepBetween
  refine ⟨fun t => (t - 1) / 2 + s t, ((contDiff_id.sub contDiff_const).div_const 2).add hsc,
    fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : Monotone s := fun x y hxy => hs ▸ Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by norm_num))
    have h2 := (((hasDerivAt_id t).sub_const 1).div_const 2).add
      (hsc.differentiable (by simp) t).hasDerivAt
    refine h2.deriv.symm.subst (motive := (0 < ·)) ?_
    linarith [h1.deriv_nonneg (x := t)]
  · simp only [hs, stepBetween_of_le h0 ht, add_zero]
  · simp only [hs, stepBetween_of_ge h0 ht]
    ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {K : SurfaceNeck} {J : K × ℝ → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]} {a b : N → ℂ}

/-- **The outer part of a ring is a cylinder with two holes.**  In polar coordinates the time is
affine near both ends. -/
theorem SurfaceNeck.IsRing.exists_outerStack {X : TwistedSpace} {O O' : Opens ℂ} {q ρ : ℝ}
    {h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O}
    {h' : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O'}
    {σ : K.planePiece h → X.toPiece} {τ : K.planePiece h' → X.toPiece} (H : K.IsRing X σ τ ρ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hJ : IsCircleProduct J) (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1)
    {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) (hzc : IsCircleMap z)
    (hac : IsCircleMap a) (hbc : IsCircleMap b) (ha : IsSquareTimes univ (fun y => K.right (p y)) a)
    (hb : IsSquareTimes univ (fun y => K.left (p y) * z y) b) :
    ∃ (H₀ : IsStack a b [(1 / 4, z), (3 / 4, z)]) (j : (H₀.cylinder hf).piece → X.toPiece),
      (H₀.cylinder hf).IsIn v X j ∧ range j = range τ ∧ ∀ x, ∃ y, j y = τ x ∧
        (1 ≤ ‖(K.planeBase h' x).1‖ → (H₀.cylinder hf).base y =
          annulusMap J (1 / 4) (-2 * Real.log q)⁻¹ (K.planeBase h' x)) ∧
        (Real.log ‖(K.planeBase h' x).1‖ ≤ Real.log q / 4 → (H₀.cylinder hf).base y =
          annulusMap J (-(3 / 4)) (-2 * Real.log q)⁻¹ (K.planeBase h' x)) := by
  have hq0 := H.pos
  have hq1 : Real.log q < 0 := Real.log_neg hq0 (H.lt_sq.trans_le
    (pow_le_one₀ H.radius_pos.le H.radius_lt_one.le))
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (-2 * Real.log q)⁻¹ := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ inv_pos.2 (by linarith)
  have hεq : 2 * ε * Real.log q = -1 := by
    rw [hε]
    field_simp [hq1.ne]
  have H₀ : IsStack a b [(1 / 4, z), (3 / 4, z)] := ⟨hac, hbc, by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, hzc⟩, ⟨by norm_num, by norm_num⟩, hzc⟩⟩
  let C := H₀.cylinder hf
  let L : List (ℝ × (N → ℂ)) := [(-(1 / 2), z), (1 / 2, z)]
  have hL : ∀ h ∈ L, IsCircleMap h.2 := by
    simp only [L, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨hzc, hzc⟩
  have hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (stackHole L : ℝ × C → ℂ) C.region :=
    (contMDiff_stackHole hL).contMDiffOn
  let C' := C.withHole _ hF'
  let g : ℂ × K → ℝ × N := annulusMap J (-(1 / 2)) (2 * ε)
  let U : Opens (ℂ × K) := K.planeRegion O'
  have hU : ∀ w ∈ U, √q < ‖w.1‖ ∧ ‖w.1‖ < (q * √q)⁻¹ ∧ w.1 ≠ 1 ∧ w.1 ≠ (q : ℂ)⁻¹ := fun w hw =>
    (H.mem_iff' w.1).1 hw
  have hU0 : ∀ w ∈ U, w.1 ≠ 0 := fun w hw => norm_pos_iff.1 ((Real.sqrt_nonneg q).trans_lt
    (hU w hw).1)
  obtain ⟨f', -, hf'⟩ := hJ.exists_frame K.isStableFrame
  have hgs : ContinuousOn g U := fun w hw => (hJ.isPlaneAt_annulusMap K.isStableFrame hf' _ (2 * ε)
    (hU0 w hw) w.2).contMDiffAt.continuousAt.continuousWithinAt
  have hy : ContinuousOn (fun w => (g w).2) U := hgs.snd
  have hzg : ∀ w : ℂ × K, w.1 ≠ 0 → z (g w).2 = w.1 / ‖w.1‖ := fun w hw => by
    refine (hz _).trans ?_
    rw [eq_div_iff (by simpa using hw), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have e₀ : IsSquareTimes U (fun w => (1 - w.1) * (1 - q * w.1)) fun w => stackHole L (g w) := by
    have h1 := isSquareTimes_polarHole (U := (U : Set (ℂ × K))) (w := fun w => w.1) (ε := 2 * ε)
      (by positivity) (by fun_prop) fun w hw => ⟨hU0 w hw, (hU w hw).2.2.1⟩
    have h2 := isSquareTimes_polarHole (U := (U : Set (ℂ × K))) (w := fun w => q * w.1) (ε := 2 * ε)
      (by positivity) (by fun_prop) fun w hw => ⟨mul_ne_zero (by simpa using hq0.ne') (hU0 w hw),
        fun h => (hU w hw).2.2.2 (eq_inv_of_mul_eq_one_right h)⟩
    obtain ⟨r, hr, h3⟩ := h1.mul h2
    refine ⟨r, hr, fun w hw => ⟨(h3 w hw).1, Eq.trans ?_ (h3 w hw).2⟩⟩
    have h4 : ‖w.1‖ ≠ 0 := norm_ne_zero_iff.2 (hU0 w hw)
    have h5 : 2 * ε * Real.log ‖q * w.1‖ = -1 + 2 * ε * Real.log ‖w.1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, Real.log_mul hq0.ne' h4, mul_add,
        hεq]
    have h6 : q * w.1 / ‖q * w.1‖ = w.1 / ‖w.1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, Complex.ofReal_mul,
        mul_div_mul_left _ _ (by simpa using hq0.ne')]
    show stackHole L (g w) = _
    simp only [h5, h6, ← hzg w (hU0 w hw), stackHole, L, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, g, annulusMap]
    push_cast
    ring
  let P : Opens (ℝ × N) := C'.part
  let A' : Fin 2 → ℝ × N → ℂ := C'.label
  have hA' : IsLabelling (𝓘(ℝ).prod (𝓡 3)) A' P := C'.isLabelling
  have hg : MapsTo g U P := fun w hw => by
    obtain ⟨h1, h2, h3, h4⟩ := hU w hw
    have h5 : 0 < ‖w.1‖ := norm_pos_iff.2 (hU0 w hw)
    have h6 := Real.log_lt_log (Real.sqrt_pos.2 hq0) h1
    have h7 := Real.log_lt_log h5 h2
    rw [Real.log_inv, Real.log_mul hq0.ne' (Real.sqrt_pos.2 hq0).ne', Real.log_sqrt hq0.le] at h7
    rw [Real.log_sqrt hq0.le] at h6
    refine ⟨⟨⟨?_, ?_⟩, trivial⟩, fun h0 => ?_⟩
    · show -1 < -(1 / 2) + 2 * ε * Real.log ‖w.1‖
      nlinarith
    · show -(1 / 2) + 2 * ε * Real.log ‖w.1‖ < 1
      nlinarith
    · obtain ⟨r, -, hr⟩ := e₀
      exact mul_ne_zero (pow_ne_zero 2 (hr w hw).1) (h'.ne_zero 0 _ hw) ((hr w hw).2.symm.trans h0)
  have e : ∀ i, IsSquareTimes U (K.planeLabel ![fun w => (1 - w) * (1 - q * w), fun w => w] i)
      fun w => A' i (g w) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨r, hr, h1⟩ := (ha.comp_univ hy).mul e₀
      refine ⟨r, hr, fun w hw => ⟨(h1 w hw).1, (h1 w hw).2.trans ?_⟩⟩
      exact congrArg (fun s => r w ^ 2 * (K.right s * ((1 - w.1) * (1 - q * w.1)))) (hp _)
    · refine IsSquareTimes.trans ⟨fun w => ((√‖w.1‖)⁻¹ : ℝ), ?_, fun w hw => ?_⟩ (hb.comp_univ hy)
      · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop)
          fun w hw => ?_)
        exact (Real.sqrt_pos.2 (norm_pos_iff.2 (hU0 w hw))).ne'
      · have h1 : 0 < ‖w.1‖ := norm_pos_iff.2 (hU0 w hw)
        refine ⟨by simpa using (Real.sqrt_pos.2 h1).ne', ?_⟩
        show K.left (p (g w).2) * z (g w).2 = _ * (K.left w.2 * w.1)
        rw [hzg w (hU0 w hw), show p (g w).2 = w.2 from hp _, ← Complex.ofReal_pow, inv_pow,
          Real.sq_sqrt h1.le]
        push_cast
        ring
  obtain ⟨m, hm, hmv, hmb⟩ := hF.exists_annulusLift hJ hf (K.isLabelling_plane h') hA' hU0
    (by positivity) hg e
  obtain ⟨φ, hφ, hφ', hφ₀, hφ₁⟩ := exists_ringTime
  have hφm := strictMono_of_deriv_pos hφ'
  have hφI : ∀ t, φ t ∈ Ioo (-1) 1 ↔ t ∈ Ioo (-1) 1 := fun t => by
    have h3 := hφm.lt_iff_lt (a := -1) (b := t)
    have h4 := hφm.lt_iff_lt (a := t) (b := 1)
    rw [hφ₀ _ (by norm_num), show ((-1 : ℝ) - 1) / 2 = -1 by norm_num] at h3
    rw [hφ₁ 1 (by norm_num), show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h4
    exact and_congr h3 h4
  obtain ⟨m', hm', hmb', -, hmv'⟩ := HoledCylinder.exists_isPart_of_timeChange (C := C) hφ hφ'
    C.contMDiffOn_hole hF' (fun p hp => ⟨(hφI p.1).2 hp.1, trivial⟩) (isSquareTimes_timeChange
      hφ.continuous hφm (L := [(1 / 4, z), (3 / 4, z)]) (L' := L)
      (.cons ⟨rfl, (hφ₁ _ le_rfl).trans (by norm_num)⟩
        (.cons ⟨rfl, (hφ₁ _ (by norm_num)).trans (by norm_num)⟩ .nil)) hL fun p hp => hp.2)
  let n : K.planePiece h' → C.piece := fun x => m' (m x)
  have hn : Piece.IsPart n := hm'.comp hm
  have hnb : ∀ x, C.base (n x) = (φ (g (K.planeBase h' x)).1, (g (K.planeBase h' x)).2) := fun x =>
    (hmb' (m x)).trans (congrArg (fun p : ℝ × N => (φ p.1, p.2)) (hmb x))
  have hnv : Piece.CarriesField n (fun x => normalField K.normal (K.planeBase h' x).2) fun x =>
      v (C.base x).2 :=
    (hmv' v (hF.contMDiff hJ) (hF.mul_self hJ)).comp hmv hm' hm
  have hns : Function.Surjective n := fun y => by
    obtain ⟨⟨hy1, -⟩, hy2⟩ := HoledCylinder.base_mem y
    obtain ⟨t, ht, hty⟩ := intermediate_value_Ioo (a := (-1 : ℝ)) (b := 1) (f := φ) (by norm_num)
      hφ.continuous.continuousOn (by
        rw [hφ₀ _ (by norm_num), hφ₁ 1 (by norm_num)]
        norm_num
        exact hy1)
    obtain ⟨w, hw, hw0, hwt⟩ := hJ.exists_polar_eq (t := -(1 / 2)) (ε := 2 * ε) (by positivity)
      (t, (C.base y).2)
    have h1 : 2 * ε * Real.log ‖w.1‖ = t + 1 / 2 := by
      rw [hw, mul_div_cancel₀ _ (by positivity), sub_neg_eq_add]
    have h2 : 0 < ‖w.1‖ := norm_pos_iff.2 hw0
    have h3 : w.1 / ‖w.1‖ = 1 → φ t ≠ 1 / 4 ∧ φ t ≠ 3 / 4 := fun h3 => by
      have h4 : z (C.base y).2 = 1 :=
        (congrArg z (congrArg Prod.snd hwt).symm).trans ((hzg w hw0).trans h3)
      have h5 : stackHole [(1 / 4, z), (3 / 4, z)] (φ t, (C.base y).2) ≠ 0 := by
        rw [hty]
        exact hy2
      refine ⟨fun h6 => h5 ?_, fun h6 => h5 ?_⟩ <;> simp [stackHole, h4, h6]
    have h4 : w ∈ U := (H.mem_iff' w.1).2 ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx⟩ := exists_planeBase_eq (K := K) (h := h') h4
      obtain ⟨g', hg'⟩ := HoledCylinder.base_eq_iff.1 (show C.base (n x) = C.base y from by
        rw [hnb, hx, show g w = _ from hwt]
        exact Prod.ext hty rfl)
      exact ⟨g' • x, (hn.map_smul g' x).trans hg'⟩
    · refine (Real.log_lt_log_iff (Real.sqrt_pos.2 hq0) h2).1 (lt_of_mul_lt_mul_left ?_
        (show 0 ≤ 2 * ε by positivity))
      rw [Real.log_sqrt hq0.le, h1]
      linarith [ht.1]
    · refine (Real.log_lt_log_iff h2 (by positivity)).1 (lt_of_mul_lt_mul_left ?_
        (show 0 ≤ 2 * ε by positivity))
      rw [Real.log_inv, Real.log_mul hq0.ne' (Real.sqrt_pos.2 hq0).ne', Real.log_sqrt hq0.le, h1]
      linarith [ht.2]
    · rw [h, norm_one, Real.log_one] at h1
      exact (h3 (by simp [h])).1 (by rw [hφ₁ _ (by linarith)]; linarith)
    · have h4 : ‖w.1‖ = q⁻¹ := by
        rw [h, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      rw [h4, Real.log_inv] at h1
      refine (h3 ?_).2 (by rw [hφ₁ _ (by linarith)]; linarith)
      rw [h4, h, Complex.ofReal_inv, div_self (inv_ne_zero (by simpa using hq0.ne'))]
  obtain ⟨k, hk, hkn, hnk⟩ := hn.exists_symm hns
  refine ⟨H₀, τ ∘ k, ⟨H.isPart'.comp hk,
    H.carriesField'.comp (hnv.symm hn hk hkn hnk) H.isPart' hk⟩, hkn.surjective.range_comp τ,
    fun x => ⟨n x, congrArg τ (hkn x), fun hx => ?_, fun hx => ?_⟩⟩
  · refine (hnb x).trans (Prod.ext ?_ rfl)
    have h1 := Real.log_nonneg hx
    show φ (-(1 / 2) + 2 * ε * _) = 1 / 4 + _ * _
    rw [hφ₁ _ (le_add_of_nonneg_right (by positivity)), ← hε]
    ring
  · refine (hnb x).trans (Prod.ext ?_ rfl)
    show φ (-(1 / 2) + 2 * ε * _) = -(3 / 4) + _ * _
    rw [hφ₀ _ (by nlinarith), ← hε]
    ring

end FurtherProofs.PropertyP
