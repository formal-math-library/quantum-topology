/-
A quotient map of space by the Klein four-group that is conformal transversely to the three rays.
-/
import Canon.InstantonFloer.Webs.Web
import Canon.Lemmas.InstantonFloer.Webs.VertexModel
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs

/-!
# The conformal corner map

The map `corner` is homogeneous of degree two and invariant under the even sign changes of the
three coordinates; it identifies the orbit space with space, carrying the three axes onto the rays
of `modelDirections`.  On the unit sphere it is the rational map `ζ ↦ (ζ² + ζ⁻²) / 2` in
stereographic coordinates, so that transversely to each ray it is the square of a coordinate.  In
this it differs from the polynomial invariants, through which it factors at the free points.

## Main results

* `GaugeAnalysis.WebAtlas.corner_eq_iff`, `GaugeAnalysis.WebAtlas.surjective_corner`: the orbit space.
* `GaugeAnalysis.WebAtlas.bijective_fderiv_corner`: a local diffeomorphism at free points.
* `GaugeAnalysis.WebAtlas.corner_mem_rays_iff`: the singular set.
-/

open scoped ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.VertexModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- The square of the norm. -/
def sq3 (x : E3) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

theorem norm_sq_eq (x : E3) : ‖x‖ ^ 2 = sq3 x := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq3]

theorem sq3_pos {x : E3} (hx : x ≠ 0) : 0 < sq3 x :=
  norm_sq_eq x ▸ pow_pos (norm_pos_iff.2 hx) 2

/-- The number `|x|² + x₀²`. -/
def cA (x : E3) : ℝ := sq3 x + x 0 ^ 2

/-- The number `x₁² - x₂²`. -/
def cB (x : E3) : ℝ := x 1 ^ 2 - x 2 ^ 2

/-- The number `x₁² + x₂²`. -/
def cq (x : E3) : ℝ := x 1 ^ 2 + x 2 ^ 2

/-- The common denominator of the corner map. -/
def cW (x : E3) : ℝ := cA x ^ 2 + cB x ^ 2

theorem cA_pos {x : E3} (hx : x ≠ 0) : 0 < cA x :=
  add_pos_of_pos_of_nonneg (sq3_pos hx) (sq_nonneg _)

theorem cW_pos {x : E3} (hx : x ≠ 0) : 0 < cW x :=
  add_pos_of_pos_of_nonneg (pow_pos (cA_pos hx) 2) (sq_nonneg _)

theorem abs_cB_le (x : E3) : |cB x| ≤ cq x :=
  abs_le.2 ⟨by simp only [cB, cq]; nlinarith [sq_nonneg (x 1)],
    by simp only [cB, cq]; nlinarith [sq_nonneg (x 2)]⟩

theorem cq_le_cA (x : E3) : cq x ≤ cA x := by
  simp only [cq, cA, sq3]; nlinarith [sq_nonneg (x 0)]

/-- The quotient map of space by the even sign changes of three axes. -/
def corner (x : E3) : E3 :=
  (sq3 x / cW x) •
    pt (2 * cA x * cB x) (-8 * ‖x‖ * (x 0 * x 1 * x 2)) (cW x - 2 * cq x ^ 2)

theorem corner_zero : corner 0 = 0 := by
  simp [corner, sq3]

theorem norm_corner (x : E3) : ‖corner x‖ = sq3 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [corner_zero, sq3]
  refine (sq_eq_sq₀ (norm_nonneg _) (sq3_pos hx).le).1 ?_
  rw [norm_sq_eq]
  have hr := norm_sq_eq x
  have hW := (cW_pos hx).ne'
  simp only [corner, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, sq3, pt_zero, pt_one, pt_two]
    at hr ⊢
  field_simp
  simp only [cW, cA, cB, cq, sq3] at *
  linear_combination
    (64 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 * (x 0 * x 1 * x 2) ^ 2) * hr

theorem continuous_corner : Continuous corner := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, corner_zero]
    refine squeeze_zero_norm (fun y => (norm_corner y).trans_le le_rfl) ?_
    have : Continuous sq3 := by unfold sq3; fun_prop
    simpa [sq3] using this.tendsto (0 : E3)
  · have hW : cW x ≠ 0 := (cW_pos hx).ne'
    unfold corner pt cW cA cB cq sq3 at *
    fun_prop (disch := assumption)

theorem contDiffAt_apply (k : Fin 3) (x : E3) : ContDiffAt ℝ ∞ (fun y : E3 => y k) x :=
  (contDiff_coord k).contDiffAt

theorem smoothNear_corner {x : E3} (hx : x ≠ 0) : SmoothNear corner x := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have hn : ContDiffAt ℝ ∞ (fun z : E3 => ‖z‖) y := contDiffAt_norm ℝ hy
  have c := fun k => contDiffAt_apply k y
  have hm : ContDiffAt ℝ ∞ sq3 y := (((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)
  have hA : ContDiffAt ℝ ∞ cA y := hm.add ((c 0).pow 2)
  have hB : ContDiffAt ℝ ∞ cB y := ((c 1).pow 2).sub ((c 2).pow 2)
  have hq : ContDiffAt ℝ ∞ cq y := ((c 1).pow 2).add ((c 2).pow 2)
  have hW : ContDiffAt ℝ ∞ cW y := (hA.pow 2).add (hB.pow 2)
  refine (hm.div hW (cW_pos hy).ne').smul (contDiffAt_euclidean.2 fun k => ?_)
  fin_cases k
  · exact (contDiffAt_const.mul hA).mul hB
  · exact (contDiffAt_const.mul hn).mul (((c 0).mul (c 1)).mul (c 2))
  · exact hW.sub (contDiffAt_const.mul (hq.pow 2))

theorem norm_signAct (s : Fin 3 → ℤˣ) (x : E3) : ‖(signAct s x : E3)‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq, norm_sq_eq]
  simp only [sq3, signAct_apply, mul_pow]
  simp only [pow_two, sign_mul_self', one_mul]

/-- The corner map is invariant. -/
theorem corner_signAct {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup (Finset.univ : Finset (Fin 3)))
    (x : E3) : corner (signAct s x) = corner x := by
  have hp : ((s 0 : ℤ) : ℝ) * (s 1 : ℤ) * (s 2 : ℤ) = 1 := by
    have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hs.2
    rw [Fin.prod_univ_three] at this
    simpa using this
  have e : signAct s x 0 * signAct s x 1 * signAct s x 2 = x 0 * x 1 * x 2 := by
    simp only [signAct_apply]
    linear_combination (x 0 * x 1 * x 2) * hp
  have hsq : ∀ k, signAct s x k ^ 2 = x k ^ 2 := fun k => by
    rw [signAct_apply, mul_pow, pow_two, sign_mul_self', one_mul]
  simp only [corner, e, norm_signAct, cA, cB, cq, cW, sq3, hsq]

/-! ### Recovering the invariants -/

/-- The number `√(1 - (p₀/|p|)²)`. -/
def inS (p : E3) : ℝ := √(1 - (p 0 / ‖p‖) ^ 2)

/-- The square of the coordinate `0` of a point over `p`. -/
def inX (p : E3) : ℝ :=
  ‖p‖ * (1 - √((1 - p 2 / ‖p‖) / (1 + inS p))) / (1 + √((1 - p 2 / ‖p‖) / (1 + inS p)))

/-- The difference of the squares of the coordinates `1` and `2` of a point over `p`. -/
def inB (p : E3) : ℝ := p 0 / ‖p‖ / (1 + inS p) * (‖p‖ + inX p)

/-- The invariants of the points over `p`. -/
def inverseInvariants (p : E3) : E3 :=
  pt (inX p - (‖p‖ - inX p + inB p) / 2) (inB p)
    (-p 1 * ((‖p‖ + inX p) ^ 2 * (2 / (1 + inS p))) / (8 * ‖p‖ * √‖p‖))

theorem one_add_inS_pos (p : E3) : 0 < 1 + inS p :=
  add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)

theorem inverseInvariants_corner {x : E3} (hx : x ≠ 0) :
    inverseInvariants (corner x) = invariants x := by
  have hA := cA_pos hx
  have hW := cW_pos hx
  have hm := sq3_pos hx
  have hnorm := norm_corner x
  have hrt : √(sq3 x) = ‖x‖ := by rw [← norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have ha : corner x 0 / ‖corner x‖ = 2 * cA x * cB x / cW x := by
    rw [hnorm]; simp [corner]; field_simp
  have hb : 1 - corner x 2 / ‖corner x‖ = 2 * cq x ^ 2 / cW x := by
    rw [hnorm]; simp [corner]; field_simp; ring
  have hBA : cB x ^ 2 ≤ cA x ^ 2 := sq_le_sq.2 (by
    rw [abs_of_pos hA]; exact (abs_cB_le x).trans (cq_le_cA x))
  have hS : inS (corner x) = (cA x ^ 2 - cB x ^ 2) / cW x := by
    rw [inS, ha]
    refine (Real.sqrt_eq_iff_eq_sq ?_ (div_nonneg (by linarith) hW.le)).2 ?_
    · rw [sub_nonneg, div_pow, div_le_one (pow_pos hW 2)]
      simp only [cW]
      nlinarith [sq_nonneg (cA x ^ 2 - cB x ^ 2)]
    · field_simp
      simp only [cW]
      ring
  have h1S : 1 + inS (corner x) = 2 * cA x ^ 2 / cW x := by
    rw [hS]; field_simp; simp only [cW]; ring
  have hσ : √((1 - corner x 2 / ‖corner x‖) / (1 + inS (corner x))) = cq x / cA x := by
    rw [hb, h1S, show 2 * cq x ^ 2 / cW x / (2 * cA x ^ 2 / cW x) = (cq x / cA x) ^ 2 by
      field_simp]
    exact Real.sqrt_sq (div_nonneg (by simp only [cq]; positivity) hA.le)
  have hX : inX (corner x) = x 0 ^ 2 := by
    rw [inX, hσ, hnorm]
    have : cA x + cq x ≠ 0 := ne_of_gt (by simp only [cq]; positivity)
    field_simp
    simp only [cA, cq, sq3]
    ring
  have hBv : inB (corner x) = cB x := by
    rw [inB, h1S, ha, hX, hnorm, show sq3 x + x 0 ^ 2 = cA x from rfl]
    field_simp
  refine coord_ext fun k => ?_
  fin_cases k
  · simp [inverseInvariants, invariants, hX, hBv, hnorm, cB, sq3]; ring
  · simp [inverseInvariants, invariants, hBv, cB]
  · simp only [inverseInvariants, invariants, hnorm, h1S, hX, hrt,
      show sq3 x + x 0 ^ 2 = cA x from rfl]
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp [corner]
    field_simp

/-- The fibres of the corner map are the orbits. -/
theorem corner_eq_iff (x y : E3) :
    corner x = corner y ↔ ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), y = signAct s x := by
  refine ⟨fun h => ?_, fun ⟨s, hs, e⟩ => e ▸ (corner_signAct hs x).symm⟩
  refine (invariants_eq_iff x y).1 ?_
  have hn : sq3 x = sq3 y := by rw [← norm_corner, h, norm_corner]
  by_cases hx : x = 0
  · have hy : y = 0 := by
      by_contra hy
      have := sq3_pos hy
      rw [← hn, hx] at this
      simp [sq3] at this
    rw [hx, hy]
  · have hy : y ≠ 0 := fun hy => by
      have := sq3_pos hx
      rw [hn, hy] at this
      simp [sq3] at this
    rw [← inverseInvariants_corner hx, h, inverseInvariants_corner hy]

theorem surjective_corner : Function.Surjective corner := by
  intro p
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, corner_zero⟩
  have hm : 0 < ‖p‖ := norm_pos_iff.2 hp
  set a := p 0 / ‖p‖ with ha
  set b := p 2 / ‖p‖ with hb
  have hsum : a ^ 2 + (p 1 / ‖p‖) ^ 2 + b ^ 2 = 1 := by
    have := norm_sq_eq p
    simp only [sq3] at this
    simp only [ha, hb]
    field_simp
    linarith
  set s := inS p with hs
  have hs2 : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (p 1 / ‖p‖), sq_nonneg b])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hbs : |b| ≤ s := by
    have : |b| ^ 2 ≤ s ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (p 1 / ‖p‖)]
    exact (sq_le_sq₀ (abs_nonneg _) hs0).1 this
  obtain ⟨hb1, hb2⟩ := abs_le.1 hbs
  set τ := a / (1 + s) with hτ
  set σ := √((1 - b) / (1 + s)) with hσ
  have hσ2 : σ ^ 2 = (1 - b) / (1 + s) := Real.sq_sqrt (div_nonneg (by nlinarith) (by linarith))
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hτ1 : 1 + τ ^ 2 = 2 / (1 + s) := by
    simp only [hτ]; field_simp; nlinarith
  have hτσ : |τ| ≤ σ := by
    refine (sq_le_sq₀ (abs_nonneg _) hσ0).1 ?_
    rw [sq_abs, hσ2]
    have : τ ^ 2 = (1 - s) / (1 + s) := by
      simp only [hτ]; field_simp; nlinarith
    rw [this]
    gcongr
  have hσ1 : σ ≤ 1 := by
    refine (sq_le_sq₀ hσ0 zero_le_one).1 ?_
    rw [hσ2, one_pow, div_le_one (by linarith)]
    linarith
  set X := ‖p‖ * (1 - σ) / (1 + σ) with hX
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg hm.le (by linarith)) (by linarith)
  set A := ‖p‖ + X with hA
  have hA0 : 0 < A := by linarith
  have hq : σ * A = ‖p‖ - X := by simp only [hA, hX]; field_simp; ring
  obtain ⟨hB1, hB2⟩ := abs_le.1 hτσ
  let w : E3 := pt (√X) (√((σ * A + τ * A) / 2)) (√((σ * A - τ * A) / 2))
  have w0 : w 0 ^ 2 = X := Real.sq_sqrt hX0
  have w1 : w 1 ^ 2 = (σ * A + τ * A) / 2 := Real.sq_sqrt (by nlinarith)
  have w2 : w 2 ^ 2 = (σ * A - τ * A) / 2 := Real.sq_sqrt (by nlinarith)
  have hwm : sq3 w = ‖p‖ := by simp only [sq3, w0, w1, w2]; linarith
  have hwA : cA w = A := by rw [cA, hwm, w0]
  have hwB : cB w = τ * A := by simp only [cB, w1, w2]; ring
  have hwq : cq w = σ * A := by simp only [cq, w1, w2]; ring
  have hwW : cW w = A ^ 2 * (2 / (1 + s)) := by rw [cW, hwA, hwB, ← hτ1]; ring
  have hw0 : w ≠ 0 := fun e => by rw [e] at hwm; simp [sq3] at hwm; exact hm.ne hwm
  have c0 : corner w 0 = p 0 := by
    simp only [corner, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pt_zero, hwm, hwA, hwB, hwW]
    simp only [hτ, ha]
    field_simp
  have c2 : corner w 2 = p 2 := by
    simp only [corner, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pt_two, hwm, hwq, hwW,
      mul_pow, hσ2]
    simp only [hb]
    field_simp
    ring
  have c1 : corner w 1 ^ 2 = p 1 ^ 2 := by
    have h1 := norm_sq_eq (corner w)
    have h2 := norm_sq_eq p
    rw [norm_corner, hwm] at h1
    simp only [sq3, c0, c2] at h1 h2
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 c1 with e | e
  · exact ⟨w, coord_ext fun k => by fin_cases k <;> simp [c0, c2, e]⟩
  · refine ⟨signAct (WebAtlas.flip 0) w, coord_ext fun k => ?_⟩
    have hne : signAct (WebAtlas.flip 0) w 0 = -w 0 ∧ signAct (WebAtlas.flip 0) w 1 = w 1 ∧
        signAct (WebAtlas.flip 0) w 2 = w 2 :=
      ⟨signAct_flip_self 0 w, signAct_flip_ne (by decide) w, signAct_flip_ne (by decide) w⟩
    have hsq : sq3 (signAct (WebAtlas.flip 0) w) = sq3 w := by
      simp only [sq3, hne, neg_sq]
    have key : ∀ x y : E3, cA y = cA x → cB y = cB x → cq y = cq x → sq3 y = sq3 x →
        ‖y‖ = ‖x‖ → y 0 * y 1 * y 2 = -(x 0 * x 1 * x 2) →
        corner y 0 = corner x 0 ∧ corner y 1 = -corner x 1 ∧ corner y 2 = corner x 2 := by
      intro x y h1 h2 h3 h4 h5 h6
      refine ⟨?_, ?_, ?_⟩ <;> simp [corner, cW, h1, h2, h3, h4, h5, h6]
    obtain ⟨f0, f1, f2⟩ := key w (signAct (WebAtlas.flip 0) w)
      (by simp only [cA, hsq, hne, neg_sq]) (by simp only [cB, hne]) (by simp only [cq, hne]) hsq
      (norm_signAct _ w) (by simp only [hne, neg_mul])
    fin_cases k
    · exact f0.trans c0
    · simp [f1, e]
    · exact f2.trans c2

/-- Where the invariants are smooth functions of the corner map. -/
def recoveryDomain : Set E3 := {p | p ≠ 0 ∧ |p 0| < ‖p‖ ∧ p 2 < ‖p‖}

theorem isOpen_recoveryDomain : IsOpen recoveryDomain :=
  isOpen_ne.inter ((isOpen_lt (by fun_prop) continuous_norm).inter
    (isOpen_lt (by fun_prop) continuous_norm))

theorem smoothNear_inverseInvariants {p : E3} (hp : p ∈ recoveryDomain) :
    SmoothNear inverseInvariants p := by
  filter_upwards [isOpen_recoveryDomain.mem_nhds hp] with y hy
  obtain ⟨hy0, hya, hyb⟩ := hy
  have hm : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hn : ContDiffAt ℝ ∞ (fun z : E3 => ‖z‖) y := contDiffAt_norm ℝ hy0
  have c := fun k => contDiffAt_apply k y
  have ha : 1 - (y 0 / ‖y‖) ^ 2 ≠ 0 := by
    have h1 : |y 0 / ‖y‖| < 1 := by rwa [abs_div, abs_norm, div_lt_one hm]
    have h2 := (sq_lt_one_iff_abs_lt_one (y 0 / ‖y‖)).2 h1
    linarith
  have hS : ContDiffAt ℝ ∞ inS y :=
    (contDiffAt_const.sub (((c 0).div hn hm.ne').pow 2)).sqrt ha
  have hσ : ContDiffAt ℝ ∞ (fun z : E3 => √((1 - z 2 / ‖z‖) / (1 + inS z))) y :=
    ((contDiffAt_const.sub ((c 2).div hn hm.ne')).div (contDiffAt_const.add hS)
      (one_add_inS_pos y).ne').sqrt (div_ne_zero (by
        rw [sub_ne_zero]; exact ne_of_gt ((div_lt_one hm).2 hyb)) (one_add_inS_pos y).ne')
  have hX : ContDiffAt ℝ ∞ inX y :=
    (hn.mul (contDiffAt_const.sub hσ)).div (contDiffAt_const.add hσ)
      (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
  have hB : ContDiffAt ℝ ∞ inB y :=
    (((c 0).div hn hm.ne').div (contDiffAt_const.add hS) (one_add_inS_pos y).ne').mul (hn.add hX)
  refine contDiffAt_euclidean.2 fun k => ?_
  fin_cases k
  · exact hX.sub (((hn.sub hX).add hB).div_const 2)
  · exact hB
  · refine ((c 1).neg.mul (((hn.add hX).pow 2).mul
      (contDiffAt_const.div (contDiffAt_const.add hS) (one_add_inS_pos y).ne'))).div
      ((contDiffAt_const.mul hn).mul (hn.sqrt hm.ne')) ?_
    positivity

theorem corner_mem_recoveryDomain {x : E3} (hx : IsFree (Finset.univ : Finset (Fin 3)) x) :
    corner x ∈ recoveryDomain := by
  have hf := isFree_iff.1 hx
  have hne : ∀ i j : Fin 3, i ≠ j → ¬ (x i = 0 ∧ x j = 0) := fun i j hij h =>
    hij (hf i (Finset.mem_univ _) j (Finset.mem_univ _) h.1 h.2)
  have hx0 : x ≠ 0 := fun h => hne 0 1 (by decide) (by simp [h])
  have hm := sq3_pos hx0
  have hW := cW_pos hx0
  have hA := cA_pos hx0
  have hq : 0 < cq x := by
    rcases (show 0 ≤ cq x by simp only [cq]; positivity).lt_or_eq with h | h
    · exact h
    · simp only [cq] at h
      exact absurd ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)],
        by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]⟩ (hne 1 2 (by decide))
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := norm_corner x
    rw [h, norm_zero] at this
    linarith
  · rw [norm_corner]
    have hBA : |cB x| < cA x := by
      rcases ((abs_cB_le x).trans (cq_le_cA x)).lt_or_eq with h | h
      · exact h
      · have hAq : cA x = cq x := le_antisymm (h ▸ abs_cB_le x) (cq_le_cA x)
        have h0 : x 0 = 0 := by simp only [cA, cq, sq3] at hAq; nlinarith [sq_nonneg (x 0)]
        have hBq : |cB x| = cq x := h.trans hAq
        rcases abs_choice (cB x) with e | e <;> rw [e] at hBq <;> simp only [cB, cq] at hBq
        · exact absurd ⟨h0, by nlinarith [sq_nonneg (x 2)]⟩ (hne 0 2 (by decide))
        · exact absurd ⟨h0, by nlinarith [sq_nonneg (x 1)]⟩ (hne 0 1 (by decide))
    simp only [corner, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pt_zero, abs_mul, abs_div,
      abs_of_pos hm, abs_of_pos hW, abs_of_pos hA, abs_two, div_mul_eq_mul_div]
    rw [div_lt_iff₀ hW]
    refine mul_lt_mul_of_pos_left ?_ hm
    simp only [cW, ← sq_abs (cB x)]
    nlinarith [mul_pos (sub_pos.2 hBA) (sub_pos.2 hBA)]
  · rw [norm_corner]
    simp only [corner, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pt_two, div_mul_eq_mul_div]
    rw [div_lt_iff₀ hW]
    nlinarith [mul_pos hm (mul_pos hq hq)]

/-- At a free point the corner map is a local diffeomorphism. -/
theorem isDiffeoAt_corner {x : E3} (hx : IsFree (Finset.univ : Finset (Fin 3)) x) :
    IsDiffeoAt corner x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact absurd (isFree_iff.1 hx 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) rfl rfl) (by decide)
  refine ⟨smoothNear_corner hx0, bijective_of_injective ?_⟩
  have hb : Function.Bijective (fderiv ℝ invariants x) := by
    have := vertexAtlas.bijective_mfderiv () x (mem_univ _) hx
    rwa [mfderiv_eq_fderiv] at this
  have e : (fun y => inverseInvariants (corner y)) =ᶠ[𝓝 x] invariants := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy using inverseInvariants_corner hy
  rw [← e.fderiv_eq, fderiv_fun_comp x
    (smoothNear_inverseInvariants (corner_mem_recoveryDomain hx)).differentiableAt
    (smoothNear_corner hx0).differentiableAt] at hb
  exact fun v w h => hb.1 (by simp [h])

theorem isProperMap_corner : IsProperMap corner := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_corner, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage continuous_corner)
    (isBounded_iff_forall_norm_le.2 ⟨|R| + 1, fun x hx => ?_⟩)
  have := hR _ hx
  rw [norm_corner, ← norm_sq_eq] at this
  nlinarith [norm_nonneg x, le_abs_self R, abs_nonneg R]

theorem isOpenMap_corner : IsOpenMap corner := by
  intro U hU
  rw [← (isProperMap_corner.isClosedMap.isQuotientMap continuous_corner
    surjective_corner).isOpen_preimage]
  have e : corner ⁻¹' (corner '' U) =
      ⋃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), signAct s ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion, exists_prop]
    refine ⟨fun ⟨u, hu, he⟩ => ?_, fun ⟨s, hs, hu⟩ => ⟨_, hu, corner_signAct hs x⟩⟩
    obtain ⟨s, hs, rfl⟩ := (corner_eq_iff x u).1 he.symm
    exact ⟨s, hs, hu⟩
  rw [e]
  exact isOpen_biUnion fun s _ => hU.preimage (continuous_signAct s)

/-! ### The singular rays -/

/-- The images of the three axes. -/
def modelDirections : Fin 3 → E3 := ![pt 0 0 1, pt 1 0 0, pt (-1) 0 0]

theorem corner_axis (k : Fin 3) (t : ℝ) :
    corner (t • EuclideanSpace.single k 1) = t ^ 2 • modelDirections k := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [corner_zero]
  fin_cases k <;>
    refine coord_ext fun l => ?_ <;>
    fin_cases l <;>
    simp [corner, modelDirections, cW, cA, cB, cq, sq3] <;>
    (try field_simp) <;> ring_nf <;> simp

/-- A point that is not free lies on one of the axes. -/
theorem exists_axis_of_not_isFree {x : E3} (h : ¬ IsFree (Finset.univ : Finset (Fin 3)) x) :
    ∃ k, x = x k • EuclideanSpace.single k 1 := by
  simp only [isFree_iff, Finset.mem_univ, forall_true_left, not_forall, exists_prop] at h
  obtain ⟨i, j, hi, hj, hij⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j :=
    (by decide : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j) i j
  refine ⟨k, coord_ext fun l => ?_⟩
  have : l = i ∨ l = j ∨ l = k :=
    (by decide : ∀ i j k l : Fin 3, i ≠ j → k ≠ i ∧ k ≠ j → l = i ∨ l = j ∨ l = k) i j k l hij hk
  rcases this with rfl | rfl | rfl
  · simp [hi, hk.1.symm]
  · simp [hj, hk.2.symm]
  · simp

theorem not_isFree_axis (k : Fin 3) (t : ℝ) :
    ¬ IsFree (Finset.univ : Finset (Fin 3)) (t • EuclideanSpace.single k 1) := by
  obtain ⟨i, j, hij, hik, hjk⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert k; decide
  exact fun h => hij (isFree_iff.1 h i (Finset.mem_univ _) j (Finset.mem_univ _)
    (by simp [hik]) (by simp [hjk]))

/-- The singular points go onto the three rays. -/
theorem corner_mem_rays_iff (x : E3) :
    corner x ∈ rays modelDirections ↔ ¬ IsFree (Finset.univ : Finset (Fin 3)) x := by
  refine ⟨fun ⟨k, t, ht, he⟩ hx => ?_, fun h => ?_⟩
  · rw [← Real.sq_sqrt ht, ← corner_axis] at he
    obtain ⟨s, -, e⟩ := (corner_eq_iff _ _).1 he.symm
    exact not_isFree_axis k (√t) ((isFree_signAct s).1 (e ▸ hx))
  · obtain ⟨k, hk⟩ := exists_axis_of_not_isFree h
    exact ⟨k, x k ^ 2, sq_nonneg _, by rw [← corner_axis, ← hk]⟩

end GaugeAnalysis.WebAtlas

end
