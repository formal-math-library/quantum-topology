/-
The writhe of the diagram of the closed braid in one-bridge position.
-/
import Canon.Diagram.SelfWrithe
import Canon.Lemmas.Analysis.AxisCrossings
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SlotTurning
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BridgeDiagram

/-!
# The writhe of the diagram in one-bridge position

A component of the diagram in one-bridge position crosses itself where the image of the line below
its slot crosses the line above its slot.  The signed number of these crossings is the framing of
the slot, so the diagram has the framing of the surgery as its blackboard framing.

## Main results

* `FurtherProofs.KuperbergHennings.sum_sign_underArc`: the signed number of the crossings.
* `FurtherProofs.KuperbergHennings.selfWrithe_bridge`: the self-writhe of a component.
-/

open scoped ContDiff Topology Manifold
open Complex (I)
open Filter Set Braid Diagram DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The signs of the zeros of a function which is positive at both ends add up to zero. -/
theorem sum_sign_deriv_eq_zero {D : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hD : ContinuousOn D (Icc x y))
    (hs : ∀ s ∈ Icc x y, D s = 0 → deriv D s ≠ 0) (hx : 0 < D x) (hy : 0 < D y) {Z : Finset ℝ}
    (hZ : ∀ s, s ∈ Z ↔ s ∈ Icc x y ∧ D s = 0) : ∑ s ∈ Z, (SignType.sign (deriv D s) : ℤ) = 0 := by
  have hpi := Real.pi_pos
  have hρ : ∀ s, 0 < √(1 + D s ^ 2) := fun s => Real.sqrt_pos.2 (by positivity)
  have h := AxisCrossings.sum_sign_eq_floor_sub (D := D) (L := fun _ => 1)
    (ρ := fun s => √(1 + D s ^ 2)) (φ := fun s => Real.pi / 2 - Real.arctan (D s)) hxy
    (continuousOn_const.sub (Real.continuous_arctan.comp_continuousOn hD)) (fun s _ => hρ s)
    (fun s _ => by
      rw [Real.cos_pi_div_two_sub, Real.sin_arctan, mul_div_cancel₀ _ (hρ s).ne'])
    (fun s _ => by
      rw [Real.sin_pi_div_two_sub, Real.cos_arctan, mul_one_div_cancel (hρ s).ne'])
    hs hx.ne' hy.ne' hZ
  have hf : ∀ a : ℝ, 0 < a → ⌊(Real.pi / 2 - Real.arctan a) / Real.pi - 1 / 2⌋ = -1 :=
      fun a ha => by
    have h1 := Real.arctan_pos.2 ha
    have h2 := Real.arctan_lt_pi_div_two a
    rw [show (Real.pi / 2 - Real.arctan a) / Real.pi - 1 / 2 = -(Real.arctan a / Real.pi) by
      field_simp; ring, Int.floor_eq_iff]
    have h3 : 0 < Real.arctan a / Real.pi := div_pos h1 hpi
    have h4 : Real.arctan a / Real.pi < 1 := (div_lt_one hpi).2 (by linarith)
    push_cast
    constructor <;> linarith
  rw [hf _ hx, hf _ hy, sub_self] at h
  simpa using h

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {κ : Fin n → ℤ} {d : ℝ}


/-- **The signed number of crossings of the vertical line above a slot with the image of the line
below the slot** is the framing of the slot. -/
theorem sum_sign_underArc (hw : strandPerm w = 1) (hd : 0 < d) (hd' : d ≤ 1 / 30)
    (h : ∀ (k j : Fin n) (s : ℝ), (underArc w κ (k.val + d) s).re = j.val →
      (deriv (underArc w κ (k.val + d)) s).re ≠ 0) (k : Fin n) {Z : Finset ℝ}
    (hZ : ∀ t, t ∈ Z ↔ t < 0 ∧ (underArc w κ (k.val + d) t).re = k.val ∧
      0 < (underArc w κ (k.val + d) t).im) :
    ∑ t ∈ Z, (SignType.sign (deriv (underArc w κ (k.val + d)) t).re : ℤ) = κ k := by
  classical
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let γ : ℝ → ℂ := underArc w κ (k.val + d)
  let D : ℝ → ℝ := fun t => (γ t).re - k.val
  have hγ : Differentiable ℝ γ := (contDiff_underArc _).differentiable (by simp)
  have hD : ∀ t, HasDerivAt D (deriv γ t).re t := fun t =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).sub_const _
  have hDd : ∀ t, deriv D t = (deriv γ t).re := fun t => (hD t).deriv
  have hDc : Continuous D := (Complex.continuous_re.comp hγ.continuous).sub continuous_const
  have hnear : ∀ t, t < 0 → -(1 / 60) ≤ t → D t = d := fun t h0 h1 => by
    have h2 : ‖((k.val + d - k.val : ℝ) : ℂ) + t * I‖ ≤ 1 / 15 := by
      refine (norm_add_le _ _).trans ?_
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hd.le, Real.norm_of_nonpos h0.le]
      linarith
    simp only [D, γ]
    rw [underArc_of_near hw k h2]
    simp
  have hfar : ∀ t, t ≤ -1 → D t = d := fun t h1 => by
    simp only [D, γ]
    rw [underArc_of_one_le (le_trans (by linarith) (neg_le_abs t))]
    simp
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Finset ℝ, ∀ t, t ∈ Z' ↔ t ∈ Icc (-(n + 9 : ℝ)) (-(1 / 60)) ∧
      D t = 0 := by
    refine ⟨(finite_crossings hd (by linarith) h k k).toFinset.filter fun t => t < 0, fun t => ?_⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : D t = 0 := sub_eq_zero.2 h1
      refine ⟨⟨?_, ?_⟩, h3⟩
      · by_contra hc
        exact hd.ne' ((hfar t (by linarith [not_le.1 hc])).symm.trans h3)
      · by_contra hc
        exact hd.ne' ((hnear t h2 (not_le.1 hc).le).symm.trans h3)
    · rintro ⟨h1, h2⟩
      exact ⟨sub_eq_zero.1 h2, by linarith [h1.2]⟩
  have hsimple : ∀ t ∈ Icc (-(n + 9 : ℝ)) (-(1 / 60)), D t = 0 → deriv D t ≠ 0 := fun t _ h0 => by
    rw [hDd]
    exact h k k t (sub_eq_zero.1 h0)
  have hxy : -(n + 9 : ℝ) ≤ -(1 / 60) := by linarith
  have hDx : D (-(n + 9 : ℝ)) = d := hfar _ (by linarith)
  have hDy : D (-(1 / 60)) = d := hnear _ (by norm_num) le_rfl
  have hsum := sum_sign_deriv_eq_zero hxy hDc.continuousOn hsimple (by rwa [hDx]) (by rwa [hDy]) hZ'
  -- the angle of the image seen from the slot
  obtain ⟨ℓ, hℓ, hℓ1, hℓ2, -⟩ := FurtherProofs.BookValue.exists_turning hw κ k
  have hpk : ∀ t : ℝ, ((k.val + d : ℝ) : ℂ) + t * I - k.val = d + t * I := fun t => by
    push_cast
    ring
  have hne : ∀ t : ℝ, ((k.val + d : ℝ) : ℂ) + t * I ≠ k.val := fun t e => by
    have h1 := congrArg Complex.re ((hpk t).symm.trans (sub_eq_zero.2 e))
    exact hd.ne' (by simpa using h1)
  let p : ℝ → {p : ℂ // p ≠ k.val} := fun t => ⟨((k.val + d : ℝ) : ℂ) + t * I, hne t⟩
  have hγk : ∀ t, γ t - k.val ≠ 0 := fun t e => hne t <| framedMonodromy_injective κ <| by
    rw [framedMonodromy_of_near κ hw (k := k) (p := (k.val : ℂ)) (by simp)]
    exact sub_eq_zero.1 e
  let φ : ℝ → ℝ := fun t => -(2 * Real.pi * ℓ (p t)) + Complex.arg (d + t * I)
  have hφ : Continuous φ := by
    refine (continuous_const.mul (ℓ.continuous.comp (by fun_prop))).neg.add ?_
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (.inl (by simpa using hd))) (by fun_prop)
  have hpolar : ∀ t, γ t - k.val = ‖γ t - k.val‖ * Complex.exp (φ t * I) := fun t => by
    have h0 : BordismPresentation.Model.unitDir (γ t - k.val) =
        Circle.exp (-(2 * Real.pi * ℓ (p t))) * BordismPresentation.Model.unitDir (d + t * I) := by
      rw [← hpk]
      exact hℓ (p t)
    have h1 : (BordismPresentation.Model.unitDir (γ t - k.val) : ℂ) =
        (Circle.exp (-(2 * Real.pi * ℓ (p t))) * BordismPresentation.Model.unitDir (d + t * I) :
          Circle) := by rw [h0]
    rw [Circle.coe_mul, BordismPresentation.Model.coe_unitDir (hγk t),
      BordismPresentation.Model.unitDir, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add,
      div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hγk t)))] at h1
    refine h1.trans ?_
    rw [mul_comm]
    congr 2
    simp only [φ]
    push_cast
    ring
  have hρ : ∀ t, 0 < ‖γ t - k.val‖ := fun t => norm_pos_iff.2 (hγk t)
  have hcount := AxisCrossings.sum_sign_eq_floor_sub (D := D) (L := fun t => (γ t).im)
    (ρ := fun t => ‖γ t - k.val‖) (φ := φ) hxy hφ.continuousOn (fun t _ => hρ t)
    (fun t _ => by
      have h1 := congrArg Complex.re (hpolar t)
      rwa [Complex.sub_re, Complex.natCast_re, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re] at h1)
    (fun t _ => by
      have h1 := congrArg Complex.im (hpolar t)
      rwa [Complex.sub_im, Complex.natCast_im, sub_zero, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im] at h1)
    hsimple (by rw [hDx]; exact hd.ne') (by rw [hDy]; exact hd.ne') hZ'
  have hfloor : ∀ (t : ℝ) (m : ℤ), t < 0 → ℓ (p t) = m → ⌊φ t / Real.pi - 1 / 2⌋ = -2 * m - 1 :=
    fun t m ht hm => by
      have h1 : Complex.arg (d + t * I) < 0 := Complex.arg_neg_iff.2 (by simpa using ht)
      have h2 : -(Real.pi / 2) < Complex.arg (d + t * I) :=
        (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (by simpa using hd)))).1
      rw [show φ t / Real.pi - 1 / 2 = ((-2 * m - 1 : ℤ) : ℝ) +
        (Complex.arg (d + t * I) / Real.pi + 1 / 2) by
          simp only [φ, hm]
          push_cast
          field_simp
          ring, Int.floor_intCast_add, add_eq_left, Int.floor_eq_zero_iff]
      have h3 : -(1 / 2) < Complex.arg (d + t * I) / Real.pi := by
        rw [lt_div_iff₀ hpi]
        linarith
      exact ⟨by linarith, by linarith [div_neg_of_neg_of_pos h1 hpi]⟩
  have h60 : ‖(p (-(1 / 60))).1 - k.val‖ ≤ 1 / 15 := by
    simp only [p]
    rw [hpk]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hd.le, Real.norm_of_nonpos (by norm_num)]
    linarith
  have h9 : (n + 9 : ℝ) ≤ ‖(p (-(n + 9 : ℝ))).1 + 9‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [p]
    rw [Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im,
      mul_one, zero_add, Complex.im_ofNat, add_zero, abs_neg]
    exact le_abs_self _
  rw [hfloor _ (κ k) (by norm_num) (hℓ2 _ h60),
    hfloor _ 0 (by linarith) (by rw [hℓ1 _ h9, Int.cast_zero])] at hcount
  have hZZ : Z = Z'.filter fun t => 0 < (γ t).im := by
    ext t
    rw [Finset.mem_filter, hZ, hZ']
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : D t = 0 := sub_eq_zero.2 h2
      refine ⟨⟨⟨?_, ?_⟩, h4⟩, h3⟩
      · by_contra hc
        exact hd.ne' ((hfar t (by linarith [not_le.1 hc])).symm.trans h4)
      · by_contra hc
        exact hd.ne' ((hnear t h1 (not_le.1 hc).le).symm.trans h4)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by linarith [h1.2], sub_eq_zero.1 h2, h3⟩
  have h2 : ∑ t ∈ Z', ((SignType.sign (γ t).im : ℤ) * SignType.sign (deriv D t) +
      SignType.sign (deriv D t)) = 2 * ∑ t ∈ Z, (SignType.sign (deriv γ t).re : ℤ) := by
    rw [hZZ, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hDd]
    rcases lt_trichotomy (γ t).im 0 with h3 | h3 | h3
    · rw [if_neg h3.not_gt, sign_neg h3]
      simp
    · exact absurd (Complex.ext (by simpa using ((hZ' t).1 ht).2) (by simpa using h3)) (hγk t)
    · rw [if_pos h3, sign_pos h3]
      simp only [SignType.coe_one]
      ring
  rw [Finset.sum_add_distrib, hsum, hcount] at h2
  change ∑ t ∈ Z, (SignType.sign (deriv γ t).re : ℤ) = κ k
  linarith

/-! ### The parameters of the crossings -/

/-- The parameter at which the slot `k` reaches the height `s`. -/
def riseTime (n : ℕ) (k : Fin n) (s : ℝ) : ℝ :=
  Real.arcsin (s / reach n k)

theorem sin_riseTime {k : Fin n} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Real.sin (riseTime n k s) = s / reach n k := by
  have h2 : s / reach n k ≤ 1 := (div_le_one (reach_pos k)).2 (by linarith [eight_le_reach k])
  exact Real.sin_arcsin (by linarith [div_nonneg h0 (reach_pos k).le]) h2

theorem reach_mul_sin_riseTime {k : Fin n} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    reach n k * Real.sin (riseTime n k s) = s := by
  rw [sin_riseTime h0 h1, mul_div_cancel₀ _ (reach_pos k).ne']

theorem riseTime_mem {k : Fin n} {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    riseTime n k s ∈ Ioo 0 (Real.pi / 2) := by
  have h2 : s / reach n k < 1 := (div_lt_one (reach_pos k)).2 (by linarith [eight_le_reach k])
  exact ⟨Real.arcsin_pos.2 (div_pos h0 (reach_pos k)), Real.arcsin_lt_pi_div_two.2 h2⟩

theorem lt_cos_riseTime {k : Fin n} {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    7 / 8 < Real.cos (riseTime n k s) := by
  have h2 := riseTime_mem (k := k) h0 h1
  have h3 := lt_abs_cos (u := riseTime n k s) (by
    rw [sin_riseTime h0.le h1, abs_of_pos (div_pos h0 (reach_pos k)), div_le_iff₀ (reach_pos k)]
    linarith [eight_le_reach k])
  rwa [abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [h2.1, Real.pi_pos]) h2.2.le)] at h3

theorem riseTime_lt {k : Fin n} {s t : ℝ} (h0 : 0 ≤ s) (h1 : t ≤ 1) (h : s < t) :
    riseTime n k s < riseTime n k t := by
  have h2 := reach_pos k
  have h3 : t / reach n k ≤ 1 := (div_le_one h2).2 (by linarith [eight_le_reach k])
  have h4 : 0 ≤ s / reach n k := by positivity
  have h5 : s / reach n k < t / reach n k := div_lt_div_of_pos_right h h2
  exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h5

/-- **The parameters of a crossing of the arcs.** -/
theorem crossing_param (hw : strandPerm w = 1) (hd : 0 < d) (hd' : d ≤ 1 / 30) {j k : Fin n}
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : underArc w κ (k.val + d) (-t) = j.val + s * I) :
    (s < 1 ∧ t < 1) ∧ margin n < Real.sin (riseTime n j s) ∧
      Real.sin (-riseTime n k t) < -margin n := by
  have hdj : (k.val : ℝ) + d ≠ j.val := fun he => by
    rcases lt_trichotomy k j with h1 | h1 | h1
    · have : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h1
      linarith
    · rw [h1] at he
      linarith
    · have : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h1
      linarith
  have hfix : underArc w κ (k.val + d) (-t) ≠ ((k.val + d : ℝ) : ℂ) + (-t : ℝ) * I := fun he =>
    hdj (by simpa using congrArg Complex.re (he.symm.trans h))
  have hfix' : pageFlow w κ 1 (j.val + s * I) ≠ j.val + s * I := fun he => by
    rw [underArc_eq_pageFlow] at h
    exact hdj (by simpa using congrArg Complex.re (pageFlow_injective 1 (h.trans he.symm)))
  have ht1 : t < 1 := by
    by_contra hc
    exact hfix (underArc_of_one_le (by rw [abs_neg]; exact (not_lt.1 hc).trans (le_abs_self t)))
  have hs1 : s < 1 := by
    by_contra hc
    refine hfix' (pageFlow_of_one_le ?_)
    rw [Complex.add_im, Complex.natCast_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    exact (not_lt.1 hc).trans (le_abs_self s)
  have hrise : ∀ (i : Fin n) (r : ℝ), 0 < r → r < 1 → 1 / 60 < r →
      margin n < Real.sin (riseTime n i r) := fun i r h0 h1 h2 => by
    refine lt_of_mul_lt_mul_left ?_ (reach_pos i).le
    rw [reach_mul_sin_riseTime h0.le h1.le]
    linarith [reach_mul_margin_le i]
  refine ⟨⟨hs1, ht1⟩, hrise j s hs hs1 ?_, ?_⟩
  · by_contra hc
    refine hfix' (pageFlow_one_of_near hw j ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    linarith
  · rw [Real.sin_neg, neg_lt_neg_iff]
    refine hrise k t ht ht1 ?_
    by_contra hc
    refine hfix (underArc_of_near hw k ((norm_add_le _ _).trans ?_))
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hd.le, Real.norm_of_nonpos (by linarith)]
    linarith

/-- The place of a crossing in the diagram. -/
theorem bridgePoint_crossing (hw : strandPerm w = 1) (hd : 0 < d) (hd' : d ≤ 1 / 30) {j k : Fin n}
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : underArc w κ (k.val + d) (-t) = j.val + s * I) :
    bridgePoint w κ d j (riseTime n j s) = planePoint n (j.val + s * I) ∧
      bridgePoint w κ d k (-riseTime n k t) = planePoint n (j.val + s * I) := by
  obtain ⟨⟨hs1, ht1⟩, h1, h2⟩ := crossing_param hw hd hd' hs ht h
  have h3 := lt_cos_riseTime (k := j) hs hs1.le
  have h4 := lt_cos_riseTime (k := k) ht ht1.le
  rw [← Real.cos_neg] at h4
  rw [bridgePoint_of_le j (by linarith), bridgePoint_of_le k (by linarith)]
  constructor
  · rw [slotPath_of_sin_nonneg j (by linarith [margin_pos (n := n)]), offset, side_of_le h1.le,
      reach_mul_sin_riseTime hs.le hs1.le, mul_zero, Complex.ofReal_zero, zero_add]
  · rw [slotPath_of_sin_le hw hd.le hd' k h2.le (by linarith), Real.sin_neg, mul_neg,
      reach_mul_sin_riseTime ht.le ht1.le, h]

/-! ### The writhe -/

/-- **The blackboard framing of the diagram in one-bridge position.** -/
theorem selfWrithe_bridge
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} (hw : strandPerm w = 1) (hd : 0 < d) (hd' : d ≤ 1 / 30)
    (h : ∀ (k j : Fin n) (s : ℝ), (underArc w κ (k.val + d) s).re = j.val →
      (deriv (underArc w κ (k.val + d)) s).re ≠ 0)
    (hK : ∀ k u, K k u = !₂[-(slotPath w κ d 1 k u).im,
      (n - (slotPath w κ d 1 k u).re) * flatCos (Real.cos u),
      (n - (slotPath w κ d 1 k u).re) * Real.sin u]) (hDK : D.IsProjectionOf K) {k : Fin n}
    (hD : D k = bridgePoint w κ d k) : D.selfWrithe k = κ k := by
  classical
  have hm := margin_pos (n := n)
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset ℝ, ∀ t, t ∈ Z ↔ t < 0 ∧
      (underArc w κ (k.val + d) t).re = k.val ∧ 0 < (underArc w κ (k.val + d) t).im := by
    refine ⟨(finite_crossings hd (by linarith) h k k).toFinset.filter fun t =>
      t < 0 ∧ 0 < (underArc w κ (k.val + d) t).im, fun t => ?_⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
    tauto
  -- the two parameters and the sign of a crossing
  have hcross : ∀ t ∈ Z, ∃ u v, D k u = planePoint n (underArc w κ (k.val + d) t) ∧
      D k v = planePoint n (underArc w κ (k.val + d) t) ∧ ¬SameParam k k u v ∧
      D.localWrithe (planePoint n (underArc w κ (k.val + d) t)) =
        (SignType.sign (deriv (underArc w κ (k.val + d)) t).re : ℤ) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := (hZ t).1 ht
    have h1' := neg_pos.2 h1
    have he : underArc w κ (k.val + d) (- -t) =
        k.val + ((underArc w κ (k.val + d) t).im : ℝ) * I := by
      rw [neg_neg]
      exact Complex.ext (by simpa using h2) (by simp)
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := crossing_param hw hd hd' h3 h1' he
    obtain ⟨h8, h9⟩ := bridgePoint_crossing hw hd hd' h3 h1' he
    have h10 := lt_cos_riseTime (k := k) h3 h4.le
    have h11 := lt_cos_riseTime (k := k) h1' h5.le
    rw [← he, neg_neg, ← hD] at h8 h9
    rw [← Real.cos_neg] at h11
    have h12 : reach n k * Real.sin (-riseTime n k (-t)) = t := by
      rw [Real.sin_neg, mul_neg, reach_mul_sin_riseTime h1'.le h5.le, neg_neg]
    set u := riseTime n k (underArc w κ (k.val + d) t).im
    set v := -riseTime n k (-t)
    have hne : ¬SameParam k k u v := fun ⟨_, m, h10⟩ => by
      rw [show u = v + m * (2 * Real.pi) by linarith, Real.sin_add_int_mul_two_pi] at h6
      linarith
    refine ⟨u, v, h8, h9, hne, ?_⟩
    have h13 := D.localWrithe_of_over (h8.trans h9.symm) hne
      (isOver_of_sin_pos hd.le hd' hK hDK (h8.trans h9.symm) hne (by linarith) (by linarith))
    rw [← h8, h13, hD, planeDet_deriv hw hd.le hd' h6 (by linarith) h7 (by linarith), h12]
    have h14 : 0 < reach n k * Real.cos u * (reach n k * Real.cos v) :=
      mul_pos (mul_pos (reach_pos k) (by linarith)) (mul_pos (reach_pos k) (by linarith))
    rcases lt_or_gt_of_ne (h k k t h2) with h15 | h15
    · rw [if_neg (mul_neg_of_pos_of_neg h14 h15).not_gt, sign_neg h15]
      simp
    · rw [if_pos (mul_pos h14 h15), sign_pos h15]
      simp
  have hset : {p | ∃ s t, D k s = p ∧ D k t = p ∧ ¬SameParam k k s t} =
      (fun t => planePoint n (underArc w κ (k.val + d) t)) '' (Z : Set ℝ) := by
    have key : ∀ s t, D k s = D k t → ¬SameParam k k s t → 0 < Real.sin s →
        ∃ r ∈ (Z : Set ℝ), planePoint n (underArc w κ (k.val + d) r) = D k t :=
      fun s t he hne hs => by
        rw [hD] at he ⊢
        obtain ⟨⟨h1, -⟩, ⟨h2, h3⟩, h4⟩ := far_of_bridgePoint_eq hw hd.le hd' he hne hs.le
        have h5 := slotPath_of_sin_le (κ := κ) hw hd.le hd' k h2.le (by linarith)
        rw [slotPath_of_sin_nonneg k hs.le, h5] at h4
        refine ⟨reach n k * Real.sin t, (hZ _).2 ⟨mul_neg_of_pos_of_neg (reach_pos k) (by linarith),
          ?_, ?_⟩, by rw [bridgePoint_of_le k (by linarith), h5]⟩
        · rw [← h4, Complex.add_re, Complex.natCast_re, offset_re, side_of_le h1.le, mul_zero,
            add_zero]
        · rw [← h4, Complex.add_im, Complex.natCast_im, zero_add, offset_im]
          exact mul_pos (reach_pos k) hs
    ext p
    constructor
    · rintro ⟨s, t, rfl, he, hne⟩
      rcases sin_pos_or_sin_pos hw hd.le hd' (hD ▸ he.symm) hne with h2 | h2
      · obtain ⟨r, hr, hr'⟩ := key s t he.symm hne h2.1
        exact ⟨r, hr, hr'.trans he⟩
      · exact key t s he (fun h3 => hne h3.symm) h2.2
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, v, hu, hv, hne, -⟩ := hcross t ht
      exact ⟨u, v, hu, hv, hne⟩
  have hinj : InjOn (fun t => planePoint n (underArc w κ (k.val + d) t)) (Z : Set ℝ) :=
    fun t _ t' _ he => (eq_of_underArc_eq (planePoint_injective he)).2
  rw [PlaneDiagram.selfWrithe, hset, finsum_mem_image hinj, finsum_mem_coe_finset,
    Finset.sum_congr rfl fun t ht => (hcross t ht).choose_spec.choose_spec.2.2.2,
    sum_sign_underArc hw hd hd' h k hZ]

end FurtherProofs.KuperbergHennings

end
