/-
The diagram of the closed braid in one-bridge position.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BridgeIsotopy

/-!
# The diagram in one-bridge position

The link over the page, made of the loops of the slots, is in general position when the images of
the lines below the slots are transverse to the vertical lines above the slots.  The crossings of
its diagram are the crossings of these arcs, and the vertical lines pass over.

## Main definitions

* `FurtherProofs.KuperbergHennings.planePoint n`: the page as a half of the plane of the diagram.
* `FurtherProofs.KuperbergHennings.bridgePoint w κ d k`: the component `k` of the diagram.

## Main results

* `FurtherProofs.KuperbergHennings.far_of_bridgePoint_eq`: the double points of the diagram.
* `FurtherProofs.KuperbergHennings.planeDet_deriv`: the two branches at a double point.
* `FurtherProofs.KuperbergHennings.exists_bridgeDiagram`: the diagram.
-/

open scoped ContDiff Topology Manifold
open Complex (I)
open Filter Set Braid Diagram
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {κ : Fin n → ℤ} {d : ℝ}

/-! ### The loops in the plane of the diagram -/

/-- The point of the plane of the diagram for the point `q` of the page: the page is seen from the
back. -/
def planePoint (n : ℕ) (q : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-q.im, n - q.re]

theorem planePoint_injective : Function.Injective (planePoint n) := fun p q h => by
  have hc := fun i : Fin 2 => congrFun (congrArg (WithLp.ofLp (p := 2)) h) i
  exact Complex.ext (sub_right_injective (hc 1)) (neg_injective (hc 0))

variable (w κ d) in
/-- **The component `k` of the diagram.**  Near the page it is the loop of the slot `k`. -/
def bridgePoint (k : Fin n) (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(slotPath w κ d 1 k u).im, (n - (slotPath w κ d 1 k u).re) * flatCos (Real.cos u)]

theorem bridgePoint_of_le (k : Fin n) {u : ℝ} (h : 3 / 4 ≤ Real.cos u) :
    bridgePoint w κ d k u = planePoint n (slotPath w κ d 1 k u) := by
  rw [bridgePoint, flatCos_of_le h, mul_one, planePoint]

theorem abs_flatCos_le (c : ℝ) : |flatCos c| ≤ 1 := by
  have h1 := smoothTransition.nonneg ((1 + 4 / 3 * c) / 2)
  have h2 := smoothTransition.le_one ((1 + 4 / 3 * c) / 2)
  rw [flatCos, abs_le]
  constructor <;> linarith

/-- Where the sine is small, the cosine is flattened. -/
theorem lt_abs_cos {u : ℝ} (h : |Real.sin u| ≤ 1 / 8) : 7 / 8 < |Real.cos u| := by
  have h1 := Real.sin_sq_add_cos_sq u
  have h2 : Real.sin u ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2
  rw [← abs_of_pos (show (0 : ℝ) < 7 / 8 by norm_num), ← sq_lt_sq]
  linarith

/-- The slots nearer to the axis move less, so the loops before the monodromy are nested. -/
theorem loop_ne_of_lt (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {j k : Fin n} (hjk : j < k) {u v : ℝ}
    (hx : reach n j * Real.sin u = reach n k * Real.sin v) :
    (n - (j.val + d * side n u)) * flatCos (Real.cos u) ≠
      (n - (k.val + d * side n v)) * flatCos (Real.cos v) := fun hy => by
  have h1 : 8 * reach n k ≤ reach n j := by
    rw [reach, reach, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : 7 / 8 < |Real.cos u| := by
    refine lt_abs_cos (le_of_mul_le_mul_left ?_ (reach_pos k))
    have h3 := congrArg abs hx
    rw [abs_mul, abs_mul, abs_of_pos (reach_pos j), abs_of_pos (reach_pos k)] at h3
    have h4 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Real.sin u))
    have h5 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one v) (reach_pos k).le
    linarith
  have h3 : |flatCos (Real.cos u)| = 1 := by
    rcases abs_cases (Real.cos u) with h4 | h4
    · rw [flatCos_of_le (by linarith), abs_one]
    · rw [← neg_neg (Real.cos u), flatCos_neg, flatCos_of_le (by linarith), abs_neg, abs_one]
  have h4 := side_mem (n := n) u
  have h5 := side_mem (n := n) v
  have h6 := mul_le_mul_of_nonneg_left h4.2 hd
  have h7 := mul_nonneg hd h5.1
  have h7' := mul_le_mul_of_nonneg_left h5.2 hd
  have h8 : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hjk
  have h9 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have h10 := congrArg abs hy
  rw [abs_mul, abs_mul, h3, mul_one, abs_of_pos (by linarith), abs_of_pos (by linarith)] at h10
  have h11 := mul_le_mul_of_nonneg_left (abs_flatCos_le (Real.cos v))
    (show 0 ≤ n - (k.val + d * side n v) by linarith)
  linarith

/-- **The loops before the monodromy do not cross.** -/
theorem sameParam_of_loop_eq (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {j k : Fin n} {u v : ℝ}
    (hx : reach n j * Real.sin u = reach n k * Real.sin v)
    (hy : (n - (j.val + d * side n u)) * flatCos (Real.cos u) =
      (n - (k.val + d * side n v)) * flatCos (Real.cos v)) : SameParam j k u v := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact absurd hy (loop_ne_of_lt hd hd' h hx)
  · have hs := mul_left_cancel₀ (reach_pos j).ne' hx
    have h1 : side n u = side n v := by rw [side, side, hs]
    have h2 := mul_le_mul_of_nonneg_left (side_mem (n := n) v).2 hd
    have h3 : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    rw [h1] at hy
    have h4 := mul_left_cancel₀ (by linarith) hy
    have h5 := cos_eq_and_sin_eq_of_cross (u := u) (v := v) monotone_flatCos flatCos_neg
      (fun c => flatCos_pos) one_pos one_pos (by rw [h4]) (by rw [hs])
    exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h5.1 h5.2⟩
  · exact absurd hy.symm (loop_ne_of_lt hd hd' h hx.symm)

/-- The place of a loop which the braid does not change. -/
theorem bridgePoint_of_eq {k : Fin n} {u : ℝ}
    (h : slotPath w κ d 1 k u = k.val + offset d k u) : bridgePoint w κ d k u =
      !₂[-(reach n k * Real.sin u), (n - (k.val + d * side n u)) * flatCos (Real.cos u)] := by
  rw [bridgePoint, h, Complex.add_im, Complex.natCast_im, zero_add, offset_im, Complex.add_re,
    Complex.natCast_re, offset_re]

/-! ### Double points -/

/-- Where the braid changes a loop, the loop is in the box and below the slot. -/
theorem far_of_slotPath_ne (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {k : Fin n}
    {u : ℝ} (h : slotPath w κ d 1 k u ≠ k.val + offset d k u) :
    Real.sin u < -(2 * margin n) ∧ 7 / 8 < Real.cos u ∧ |(slotPath w κ d 1 k u).im| < 1 ∧
      slotPath w κ d 1 k u = pageFlow w κ 1 (k.val + offset d k u) := by
  have h1 : Real.sin u < 0 := not_le.1 fun hs => h (slotPath_of_sin_nonneg k hs)
  have h2 : 0 < Real.cos u := not_le.1 fun hc => h (slotPath_of_cos_nonpos k hc)
  have h3 := slotPath_of_sin_nonpos (κ := κ) hw hd hd' k h1.le h2.le
  rw [h3] at h
  refine ⟨?_, ?_, ?_, h3⟩
  · by_contra hc
    exact h (pageFlow_one_of_near hw k (norm_offset_le hd hd' k
      (by rw [abs_of_neg h1]; linarith [not_lt.1 hc])))
  · have h4 : |Real.sin u| ≤ 1 / 8 := by
      by_contra hc
      refine h (pageFlow_of_one_le ?_)
      rw [Complex.add_im, Complex.natCast_im, zero_add]
      exact one_le_abs_offset_im d k (not_le.1 hc).le
    simpa only [abs_of_pos h2] using lt_abs_cos h4
  · by_contra hc
    rw [h3] at hc
    exact h (pageFlow_injective 1 (pageFlow_of_one_le (not_lt.1 hc)))

/-- Where another branch meets a branch which the braid changes, both are in the box. -/
theorem slotPath_eq_of_ne (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {j k : Fin n}
    {u v : ℝ} (h : bridgePoint w κ d j u = bridgePoint w κ d k v)
    (hv : slotPath w κ d 1 k v ≠ k.val + offset d k v) :
    7 / 8 < Real.cos u ∧ slotPath w κ d 1 j u = slotPath w κ d 1 k v := by
  obtain ⟨-, h1, h2, -⟩ := far_of_slotPath_ne hw hd hd' hv
  have hc := fun i : Fin 2 => congrFun (congrArg (WithLp.ofLp (p := 2)) h) i
  have him : (slotPath w κ d 1 j u).im = (slotPath w κ d 1 k v).im := neg_injective (hc 0)
  have hre : (n - (slotPath w κ d 1 j u).re) * flatCos (Real.cos u) =
      (n - (slotPath w κ d 1 k v).re) * flatCos (Real.cos v) := hc 1
  rw [flatCos_of_le (c := Real.cos v) (by linarith), mul_one] at hre
  have h3 := sub_pos.2 (re_slotPath_lt (w := w) (κ := κ) hd hd' 1 k v)
  have h4 : 0 < Real.cos u := by
    by_contra hcon
    have h5 := monotone_flatCos (not_lt.1 hcon)
    have h6 : flatCos 0 = 0 := by linarith [flatCos_neg 0, congrArg flatCos (neg_zero (G := ℝ))]
    rw [h6] at h5
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (sub_pos.2 (re_slotPath_lt (w := w) (κ := κ) hd hd' 1 j u)).le h5]
  have h5 : 7 / 8 < Real.cos u := by
    by_cases h6 : slotPath w κ d 1 j u = j.val + offset d j u
    · have h7 : |Real.sin u| ≤ 1 / 8 := by
        by_contra hcon
        have h8 := one_le_abs_offset_im d j (not_le.1 hcon).le
        rw [← him, h6, Complex.add_im, Complex.natCast_im, zero_add] at h2
        linarith
      simpa only [abs_of_pos h4] using lt_abs_cos h7
    · exact (far_of_slotPath_ne hw hd hd' h6).2.1
  rw [flatCos_of_le (by linarith), mul_one] at hre
  exact ⟨h5, Complex.ext (by linarith) him⟩

/-- Two different points of the diagram at the same place are not both on loops which the braid does
not change. -/
theorem slotPath_ne_or_slotPath_ne (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {j k : Fin n} {u v : ℝ}
    (h : bridgePoint w κ d j u = bridgePoint w κ d k v) (hne : ¬SameParam j k u v)
    (hu : slotPath w κ d 1 j u = j.val + offset d j u) :
    slotPath w κ d 1 k v ≠ k.val + offset d k v := fun hv => by
  rw [bridgePoint_of_eq hu, bridgePoint_of_eq hv] at h
  have hc := fun i : Fin 2 => congrFun (congrArg (WithLp.ofLp (p := 2)) h) i
  exact hne (sameParam_of_loop_eq hd hd' (neg_injective (hc 0)) (hc 1))

/-- Points of the loops in the box which are moved to the same place. -/
theorem sameParam_of_offset_eq (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {j k : Fin n} {u v : ℝ}
    (h : (j.val : ℂ) + offset d j u = k.val + offset d k v) (hu : 7 / 8 < Real.cos u)
    (hv : 7 / 8 < Real.cos v) : SameParam j k u v := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [Complex.add_re, Complex.add_re, Complex.natCast_re, Complex.natCast_re, offset_re,
    offset_re] at hre
  rw [Complex.add_im, Complex.add_im, Complex.natCast_im, Complex.natCast_im, zero_add, zero_add,
    offset_im, offset_im] at him
  exact sameParam_of_loop_eq hd hd' him (by
    rw [hre, flatCos_of_le (by linarith), flatCos_of_le (by linarith)])

/-- **The double points of the diagram.**  Where different points meet, the one is on the vertical
line above its slot and the other on the image of the line below its slot. -/
theorem far_of_bridgePoint_eq (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {j k : Fin n}
    {u v : ℝ} (h : bridgePoint w κ d j u = bridgePoint w κ d k v) (hne : ¬SameParam j k u v)
    (hu : 0 ≤ Real.sin u) :
    (margin n < Real.sin u ∧ 7 / 8 < Real.cos u) ∧ (Real.sin v < -margin n ∧ 7 / 8 < Real.cos v) ∧
      slotPath w κ d 1 j u = slotPath w κ d 1 k v := by
  have hm := margin_pos (n := n)
  have h0 := slotPath_of_sin_nonneg (w := w) (κ := κ) (d := d) j hu
  have h1 := slotPath_ne_or_slotPath_ne hd hd' h hne h0
  obtain ⟨h2, h3, -, h4⟩ := far_of_slotPath_ne hw hd hd' h1
  obtain ⟨h5, h6⟩ := slotPath_eq_of_ne hw hd hd' h h1
  refine ⟨⟨?_, h5⟩, ⟨by linarith, h3⟩, h6⟩
  by_contra hc
  have h7 := pageFlow_one_of_near (κ := κ) hw j (norm_offset_le hd hd' j (u := u)
    (by rw [abs_of_nonneg hu]; linarith [not_lt.1 hc]))
  rw [h4, h0, ← h7] at h6
  exact hne (sameParam_of_offset_eq hd hd' (pageFlow_injective 1 h6) h5 h3)

/-- Two different points of the diagram at the same place are on opposite sides of the page. -/
theorem sin_pos_or_sin_pos (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {j k : Fin n}
    {u v : ℝ} (h : bridgePoint w κ d j u = bridgePoint w κ d k v) (hne : ¬SameParam j k u v) :
    (0 < Real.sin u ∧ Real.sin v < 0) ∨ (Real.sin u < 0 ∧ 0 < Real.sin v) := by
  have hm := margin_pos (n := n)
  rcases le_or_gt 0 (Real.sin u) with hu | hu
  · have h1 := far_of_bridgePoint_eq hw hd hd' h hne hu
    exact .inl ⟨by linarith [h1.1.1], by linarith [h1.2.1.1]⟩
  rcases le_or_gt 0 (Real.sin v) with hv | hv
  · have h1 := far_of_bridgePoint_eq hw hd hd' h.symm (fun h2 => hne h2.symm) hv
    exact .inr ⟨by linarith [h1.2.1.1], by linarith [h1.1.1]⟩
  · have key : 7 / 8 < Real.cos u ∧ 7 / 8 < Real.cos v ∧
        slotPath w κ d 1 j u = slotPath w κ d 1 k v := by
      by_cases h1 : slotPath w κ d 1 j u = j.val + offset d j u
      · have h2 := slotPath_ne_or_slotPath_ne hd hd' h hne h1
        have h3 := slotPath_eq_of_ne hw hd hd' h h2
        exact ⟨h3.1, (far_of_slotPath_ne hw hd hd' h2).2.1, h3.2⟩
      · have h3 := slotPath_eq_of_ne hw hd hd' h.symm h1
        exact ⟨(far_of_slotPath_ne hw hd hd' h1).2.1, h3.1, h3.2.symm⟩
    obtain ⟨h1, h2, h3⟩ := key
    rw [slotPath_of_sin_nonpos hw hd hd' j hu.le (by linarith),
      slotPath_of_sin_nonpos hw hd hd' k hv.le (by linarith)] at h3
    exact absurd (sameParam_of_offset_eq hd hd' (pageFlow_injective 1 h3) h1 h2) hne

/-! ### The velocities of the diagram -/

theorem hasDerivAt_side (u : ℝ) : HasDerivAt (side n)
    (deriv smoothTransition ((1 - Real.sin u / margin n) / 2) * (-(Real.cos u / margin n) / 2)) u :=
  ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp u
    ((((Real.hasDerivAt_sin u).div_const _).const_sub 1).div_const 2)

/-- The velocity of the diagram where the braid does not change the loop. -/
theorem hasDerivAt_bridgePoint (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) (k : Fin n)
    {u : ℝ} (h : -(2 * margin n) < Real.sin u ∨ Real.cos u < 7 / 8) :
    HasDerivAt (bridgePoint w κ d k) !₂[-(reach n k * Real.cos u),
      -(d * (deriv smoothTransition ((1 - Real.sin u / margin n) / 2) *
          (-(Real.cos u / margin n) / 2))) * flatCos (Real.cos u) +
        (n - (k.val + d * side n u)) * (deriv flatCos (Real.cos u) * -Real.sin u)] u := by
  have h1 : bridgePoint w κ d k =ᶠ[𝓝 u] fun u =>
      !₂[-(reach n k * Real.sin u), (n - (k.val + d * side n u)) * flatCos (Real.cos u)] := by
    have h2 : ∀ᶠ v in 𝓝 u, -(2 * margin n) < Real.sin v ∨ Real.cos v < 7 / 8 := by
      rcases h with h | h
      · exact (Real.continuous_sin.continuousAt.eventually_const_lt h).mono fun v => .inl
      · exact (Real.continuous_cos.continuousAt.eventually_lt_const h).mono fun v => .inr
    filter_upwards [h2] with v hv
    refine bridgePoint_of_eq (by_contra fun h3 => ?_)
    have h4 := far_of_slotPath_ne hw hd hd' h3
    rcases hv with hv | hv <;> linarith [h4.1, h4.2.1]
  refine HasDerivAt.congr_of_eventuallyEq (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_) h1
  fin_cases i
  · exact ((Real.hasDerivAt_sin u).const_mul _).fun_neg
  · exact ((((hasDerivAt_side u).const_mul d).const_add _).const_sub _).fun_mul
      (hasDerivAt_flatCos_cos u)

/-- The loops in the box and below the slot. -/
theorem slotPath_of_sin_le (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) (k : Fin n)
    {u : ℝ} (h : Real.sin u ≤ -margin n) (hc : 0 ≤ Real.cos u) :
    slotPath w κ d 1 k u = underArc w κ (k.val + d) (reach n k * Real.sin u) := by
  rw [slotPath_of_sin_nonpos hw hd hd' k (by linarith [margin_pos (n := n)]) hc,
    underArc_eq_pageFlow, offset, side_of_ge h, mul_one]
  congr 1
  push_cast
  ring

/-- The velocity of the diagram on the image of the line below a slot. -/
theorem hasDerivAt_bridgePoint_of_lt (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30)
    (k : Fin n) {u : ℝ} (h : Real.sin u < -margin n) (hc : 3 / 4 < Real.cos u) :
    HasDerivAt (bridgePoint w κ d k)
      !₂[-(reach n k * Real.cos u * (deriv (underArc w κ (k.val + d)) (reach n k * Real.sin u)).im),
        -(reach n k * Real.cos u * (deriv (underArc w κ (k.val + d)) (reach n k * Real.sin u)).re)]
      u := by
  have h1 : bridgePoint w κ d k =ᶠ[𝓝 u] fun u =>
      planePoint n (underArc w κ (k.val + d) (reach n k * Real.sin u)) := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_lt_const h,
      Real.continuous_cos.continuousAt.eventually_const_lt hc] with v hv hv'
    rw [bridgePoint_of_le k hv'.le, slotPath_of_sin_le hw hd hd' k hv.le (by linarith)]
  have h2 := (((contDiff_underArc (w := w) (κ := κ) (k.val + d)).differentiable (by simp))
    (reach n k * Real.sin u)).hasDerivAt.scomp u ((Real.hasDerivAt_sin u).const_mul (reach n k))
  have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u h2
  have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h2
  simp only [Complex.imCLM_apply, Complex.reCLM_apply, Complex.smul_im, Complex.smul_re,
    smul_eq_mul] at h3 h4
  refine HasDerivAt.congr_of_eventuallyEq (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_) h1
  fin_cases i
  · exact h3.fun_neg
  · exact h4.const_sub _

/-- The velocity of the diagram on the vertical line above a slot. -/
theorem hasDerivAt_bridgePoint_of_gt (k : Fin n) {u : ℝ} (h : margin n < Real.sin u)
    (hc : 3 / 4 < Real.cos u) :
    HasDerivAt (bridgePoint w κ d k) !₂[-(reach n k * Real.cos u), 0] u := by
  have h1 : bridgePoint w κ d k =ᶠ[𝓝 u] fun u => !₂[-(reach n k * Real.sin u), n - k.val] := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_const_lt h,
      Real.continuous_cos.continuousAt.eventually_const_lt hc] with v hv hv'
    rw [bridgePoint_of_eq (slotPath_of_sin_nonneg k (by linarith [margin_pos (n := n)])),
      flatCos_of_le hv'.le, side_of_le hv.le, mul_zero, add_zero, mul_one]
  refine HasDerivAt.congr_of_eventuallyEq (Knot.hasDerivAt_euclidean_iff.2 fun i => ?_) h1
  fin_cases i
  · exact ((Real.hasDerivAt_sin u).const_mul _).fun_neg
  · exact hasDerivAt_const _ _

/-- The velocities of the two branches at a double point. -/
theorem planeDet_deriv (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {j k : Fin n}
    {u v : ℝ} (hu : margin n < Real.sin u) (hu' : 3 / 4 < Real.cos u) (hv : Real.sin v < -margin n)
    (hv' : 3 / 4 < Real.cos v) :
    planeDet (deriv (bridgePoint w κ d j) u) (deriv (bridgePoint w κ d k) v) =
      reach n j * Real.cos u * (reach n k * Real.cos v) *
        (deriv (underArc w κ (k.val + d)) (reach n k * Real.sin v)).re := by
  rw [(hasDerivAt_bridgePoint_of_gt j hu hu').deriv,
    (hasDerivAt_bridgePoint_of_lt hw hd hd' k hv hv').deriv]
  simp [planeDet]
  ring

/-- **The diagram is immersed.** -/
theorem deriv_bridgePoint_ne_zero (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30)
    (k : Fin n) (u : ℝ) : deriv (bridgePoint w κ d k) u ≠ 0 := fun h0 => by
  have hm := margin_pos (n := n)
  have hR := reach_pos k
  by_cases h : -(2 * margin n) < Real.sin u ∨ Real.cos u < 7 / 8
  · rw [(hasDerivAt_bridgePoint hw hd hd' k h).deriv] at h0
    have hc := fun i : Fin 2 => congrFun (congrArg (WithLp.ofLp (p := 2)) h0) i
    have h1 : reach n k * Real.cos u = 0 := neg_eq_zero.1 (hc 0)
    have h2 := (mul_eq_zero.1 h1).resolve_left hR.ne'
    have h3 : -(d * (deriv smoothTransition ((1 - Real.sin u / margin n) / 2) *
        (-(Real.cos u / margin n) / 2))) * flatCos (Real.cos u) +
        (n - (k.val + d * side n u)) * (deriv flatCos (Real.cos u) * -Real.sin u) = 0 := hc 1
    have h4 := mul_le_mul_of_nonneg_left (side_mem (n := n) u).2 hd
    have h5 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have h6 := Real.sin_sq_add_cos_sq u
    rw [h2, hasDerivAt_flatCos_zero.deriv, zero_div, neg_zero, zero_div, mul_zero, mul_zero,
      neg_zero, zero_mul, zero_add] at h3
    have h7 := (mul_eq_zero.1 h3).resolve_left (by linarith)
    have h8 : Real.sin u = 0 := by linarith
    rw [h2, h8] at h6
    norm_num at h6
  · push Not at h
    rw [(hasDerivAt_bridgePoint_of_lt hw hd hd' k (by linarith) (by linarith)).deriv] at h0
    have hc := fun i : Fin 2 => congrFun (congrArg (WithLp.ofLp (p := 2)) h0) i
    have h1 : reach n k * Real.cos u ≠ 0 := (mul_pos hR (by linarith)).ne'
    exact deriv_underArc_ne_zero _ _ (Complex.ext
      ((mul_eq_zero.1 (neg_eq_zero.1 (hc 1))).resolve_left h1)
      ((mul_eq_zero.1 (neg_eq_zero.1 (hc 0))).resolve_left h1))

/-! ### The diagram -/

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The diagram of the link in one-bridge position.** -/
theorem exists_bridgeDiagram (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30)
    (h : ∀ (k j : Fin n) (s : ℝ), (underArc w κ (k.val + d) s).re = j.val →
      (deriv (underArc w κ (k.val + d)) s).re ≠ 0)
    (hK : ∀ k u, K k u = !₂[-(slotPath w κ d 1 k u).im,
      (n - (slotPath w κ d 1 k u).re) * flatCos (Real.cos u),
      (n - (slotPath w κ d 1 k u).re) * Real.sin u]) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf K ∧ ∀ k, D k = bridgePoint w κ d k := by
  have hm := margin_pos (n := n)
  have hp : ∀ k u, vertProj (K k u) = bridgePoint w κ d k u := fun k u => by
    rw [hK]
    rfl
  have hv : ∀ k u, vertProj (deriv (K k) u) = deriv (bridgePoint w κ d k) u := fun k u => by
    rw [← deriv_vertProj_comp ((K.contDiff k).differentiable (by simp) u)]
    exact congrArg (fun f => deriv f u) (funext (hp k))
  have hq : ∀ j k u v, vertProj (K j u) = vertProj (K k v) →
      bridgePoint w κ d j u = bridgePoint w κ d k v := fun j k u v he => by rw [← hp, ← hp, he]
  have hdet : ∀ j k u v, bridgePoint w κ d j u = bridgePoint w κ d k v → ¬SameParam j k u v →
      0 ≤ Real.sin u → planeDet (vertProj (deriv (K j) u)) (vertProj (deriv (K k) v)) ≠ 0 :=
    fun j k u v he hne hu => by
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := far_of_bridgePoint_eq hw hd hd' he hne hu
      rw [hv, hv, planeDet_deriv hw hd hd' h1 (by linarith) h3 (by linarith)]
      refine mul_ne_zero (mul_ne_zero (mul_pos (reach_pos j) (by linarith)).ne'
        (mul_pos (reach_pos k) (by linarith)).ne') (h k j _ ?_)
      rw [← slotPath_of_sin_le hw hd hd' k h3.le (by linarith), ← h5, slotPath_of_sin_nonneg j hu,
        Complex.add_re, Complex.natCast_re, offset_re, side_of_le h1.le, mul_zero, add_zero]
  refine ⟨PlaneDiagram.ofLink K (fun k u h0 => ?_) (fun j k u v he hne => ?_)
    fun i j k s t u h1 h2 => ?_, PlaneDiagram.isProjectionOf_ofLink _ _ _ _, fun k => funext (hp k)⟩
  · rw [hv] at h0
    exact deriv_bridgePoint_ne_zero hw hd hd' k u h0
  · rcases le_total 0 (Real.sin u) with hu | hu
    · exact linearIndependent_of_planeDet_ne_zero (hdet j k u v (hq _ _ _ _ he) hne hu)
    · refine linearIndependent_of_planeDet_ne_zero ?_
      rw [planeDet_swap, neg_ne_zero]
      refine hdet k j v u (hq _ _ _ _ he).symm (fun h => hne h.symm) ?_
      rcases sin_pos_or_sin_pos hw hd hd' (hq _ _ _ _ he) hne with h1 | h1 <;> linarith [h1.1, h1.2]
  · by_contra hcon
    push Not at hcon
    have e1 := sin_pos_or_sin_pos hw hd hd' (hq _ _ _ _ h1) hcon.1
    have e2 := sin_pos_or_sin_pos hw hd hd' (hq _ _ _ _ h2) hcon.2.1
    have e3 := sin_pos_or_sin_pos hw hd hd' (hq _ _ _ _ (h1.trans h2)) hcon.2.2
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
      linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- At a crossing the vertical line above a slot passes over. -/
theorem isOver_of_sin_pos {D : PlaneDiagram n} (hd : 0 ≤ d) (hd' : d ≤ 1 / 30)
    (hK : ∀ k u, K k u = !₂[-(slotPath w κ d 1 k u).im,
      (n - (slotPath w κ d 1 k u).re) * flatCos (Real.cos u),
      (n - (slotPath w κ d 1 k u).re) * Real.sin u]) (hDK : D.IsProjectionOf K) {j k : Fin n}
    {u v : ℝ} (h : D j u = D k v) (hne : ¬SameParam j k u v) (hu : 0 < Real.sin u)
    (hv : Real.sin v < 0) : D.IsOver j u := by
  rw [hDK.2 j k u v h hne, hK, hK]
  exact (mul_neg_of_pos_of_neg (sub_pos.2 (re_slotPath_lt hd hd' 1 k v)) hv).trans
    (mul_pos (sub_pos.2 (re_slotPath_lt hd hd' 1 j u)) hu)

end FurtherProofs.KuperbergHennings

end
