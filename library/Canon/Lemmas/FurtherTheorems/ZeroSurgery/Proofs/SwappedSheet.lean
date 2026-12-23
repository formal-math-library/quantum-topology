/-
A swapped fibre as a sheet of the piece.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SideFibres
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.SwapMap

/-!
# Swapped fibres as sheets

On the side of a piece the second of two sheets is a fibre of a map to the circle.  A new map that
is transverse to the first and, near the boundary, the old map flattened off its level, comes from
a sheet of the piece that is the old one near the edge: in a collar the angles of the two maps are
joined along a segment, on which they have one sign.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_sheet_of_fibre`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff
open Circle (phase)
open Canon Canon.Sutured Manifold3.DoubleSum Manifold3.JunkSwap

namespace FurtherTheorems.ZeroSurgery

/-! ### The angle of the flattened map -/

/-- The angle of the map flattened off its level, as a function of that of the map. -/
private def flatAngle (w t : ℝ) : ℝ := smoothTransition (riseWindow w t) - 1 / 2

variable {w t θ : ℝ}

private theorem flatAngle_mem (w t : ℝ) : flatAngle w t ∈ Icc (-1 / 2) (1 / 2 : ℝ) := by
  have h0 := smoothTransition.nonneg (riseWindow w t)
  have h1 := smoothTransition.le_one (riseWindow w t)
  constructor <;> rw [flatAngle] <;> linarith

private theorem exists_hasDerivAt_flatAngle (hw : 0 < w) :
    ∃ k > 0, HasDerivAt (flatAngle w) k 0 := by
  obtain ⟨L, hL, -, -, -, -, hpos⟩ := exists_hasFDerivAt_swapExponent hw false false
    (q := (0, 0)) rfl
  refine ⟨L (0, 1), hpos rfl, ?_⟩
  exact hL.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0))

private theorem flatAngle_zero (w : ℝ) : flatAngle w 0 = 0 := by
  rw [flatAngle, riseWindow_zero, Canon.smoothTransition_half, sub_self]

private theorem flatAngle_eq_zero (hw : 0 < w) (h : flatAngle w t = 0) : t = 0 := by
  refine (exp_swapExponent_eq_one_iff hw false false (0, t)).1 ?_
  show Circle.exp (2 * π * flatAngle w t) = 1
  rw [h, mul_zero, Circle.exp_zero]

private theorem monotone_flatAngle (hw : 0 < w) : Monotone (flatAngle w) := fun _ _ h =>
  sub_le_sub_right (smoothTransition.monotone (monotone_riseWindow hw h)) _

private theorem flatAngle_pos (hw : 0 < w) (h : 0 < t) : 0 < flatAngle w t :=
  lt_of_le_of_ne ((flatAngle_zero w).symm.le.trans (monotone_flatAngle hw h.le)) fun h0 =>
    h.ne' (flatAngle_eq_zero hw h0.symm)

private theorem flatAngle_neg (hw : 0 < w) (h : t < 0) : flatAngle w t < 0 :=
  lt_of_le_of_ne ((monotone_flatAngle hw h.le).trans (flatAngle_zero w).le) fun h0 =>
    h.ne (flatAngle_eq_zero hw h0)

/-- The two angles are less than half a turn apart. -/
private theorem abs_flatAngle_sub_lt (hw : 0 < w) (ht : t ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) :
    |flatAngle w t - t| < 1 / 2 := by
  obtain ⟨h1, h2⟩ := flatAngle_mem w t
  obtain ⟨h3, h4⟩ := ht
  rcases lt_trichotomy t 0 with h | rfl | h
  · have := flatAngle_neg hw h
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rw [flatAngle_zero, sub_zero, abs_zero]
    exact one_half_pos
  · have := flatAngle_pos hw h
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A map between the two is one just where the first is. -/
private theorem exp_blend_eq_one_iff (hw : 0 < w) (ht : t ∈ Ioc (-1 / 2 : ℝ) (1 / 2))
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Circle.exp (2 * π * (t + θ * (flatAngle w t - t))) = 1 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, flatAngle_zero]⟩
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq (s := t + θ * (flatAngle w t - t)) (t := 0) (by simpa)
  obtain ⟨h1, h2⟩ := flatAngle_mem w t
  obtain ⟨h3, h4⟩ := ht
  obtain ⟨h5, h6⟩ := hθ
  have hlt : |(n : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [hn0, Int.cast_zero, add_zero] at hn
  rcases lt_trichotomy t 0 with h | h | h
  · have h7 := flatAngle_neg hw h
    rcases le_total t (flatAngle w t) with h8 | h8
    · linarith [mul_le_of_le_one_left (sub_nonneg.2 h8) h6]
    · linarith [mul_nonpos_of_nonneg_of_nonpos h5 (sub_nonpos.2 h8)]
  · exact h
  · have h7 := flatAngle_pos hw h
    rcases le_total t (flatAngle w t) with h8 | h8
    · linarith [mul_nonneg h5 (sub_nonneg.2 h8)]
    · linarith [mul_le_of_le_one_left (sub_nonneg.2 h8) h6]

/-! ### The sheet -/

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]
  {P : Piece N} {φ ψ : N → ℂ} {s : M → N} {r : N → M} {f g q : C(M, Circle)}

/-- What holds near the boundary of the side holds up to a positive height. -/
private theorem exists_height (hm : IsSideModel P.height s r) {p : M → Prop}
    (h : ∀ y, (𝓡∂ 3).IsBoundaryPoint y → ∀ᶠ z in 𝓝 y, p z) :
    ∃ a > 0, ∀ x, 0 ≤ P.height x → P.height x < a → p (r x) := by
  have hO : IsOpen {y | ∀ᶠ z in 𝓝 y, p z} := isOpen_setOfPred_eventually_nhds
  obtain ⟨a, ha, hle⟩ := hO.isClosed_compl.isCompact.exists_forall_le'
    (f := fun y => P.height (s y))
    (P.continuous_height.comp hm.contMDiff.continuous).continuousOn (a := 0)
    fun y hy => (hm.mem_side y).lt_of_ne fun h0 => hy (h y ((hm.edge_iff y).1 h0.symm))
  refine ⟨a, ha, fun x hx hxa => ?_⟩
  by_contra hp
  have := hle (r x) fun hr => hp (show ∀ᶠ z in 𝓝 (r x), p z from hr).self_of_nhds
  rw [hm.apply_retract x hx] at this
  linarith

/-- Where an angle is zero, the sine of one between it and a function of it moves with its sine. -/
private theorem mvfderiv_sin_blend {T τ : N → ℝ} {F : ℝ → ℝ} {k : ℝ} {x : N}
    (hF : HasDerivAt F k 0) (hF0 : F 0 = 0) (hT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) T x)
    (hτ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) τ x) (h0 : T x = 0) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun z => Real.sin (2 * π * (T z + τ z * (F (T z) - T z)))) x v =
      (1 - τ x + τ x * k) * mvfderiv (𝓡 3) (fun z => Real.sin (2 * π * T z)) x v := by
  have hF' : HasDerivAt F k (T x) := h0.symm ▸ hF
  have hFT : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => F (T z)) x :=
    (hF'.hasFDerivAt.hasMFDerivAt.comp x hT.hasMFDerivAt).mdifferentiableAt
  have hsin : ∀ {G : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G x → G x = 0 →
      mvfderiv (𝓡 3) (fun z => Real.sin (2 * π * G z)) x v = 2 * π * mvfderiv (𝓡 3) G x v :=
    fun {G} hG hGx => mvfderiv_comp_real (a := fun u => Real.sin (2 * π * u)) (by
      have h := ((hasDerivAt_id (G x)).const_mul (2 * π)).sin
      simpa [hGx] using h) hG v
  have h1 := mvfderiv_comp_real hF' hT v
  have h2 := DFunLike.congr_fun (mvfderiv_fun_add hT (hτ.mul (hFT.sub hT))) v
  rw [mvfderiv_mul hτ (hFT.sub hT), mvfderiv_sub hFT hT] at h2
  have h3 : (fun z => F (T z)) x - T x = 0 := by simp [h0, hF0]
  rw [hsin (G := fun z => T z + τ z * (F (T z) - T z)) (hT.add (hτ.mul (hFT.sub hT)))
    (by rw [h0, hF0]; ring), hsin hT h0]
  refine (congrArg (2 * π * ·) h2).trans ?_
  simp [h1, h3]
  ring

/-- **A swapped fibre as a sheet.**  A map that is transverse to the first of two sheets and near
the boundary is the second one, flattened off its level, gives a sheet that is the second one near
the edge. -/
theorem exists_sheet_of_fibre (hm : IsSideModel P.height s r) (hp : P.IsTransversePair φ ψ)
    (hf : ∀ y, φ (s y) = f y) (hg : ∀ y, ψ (s y) = g y) (hw : 0 < w)
    (hq : Circle.IsTransversePair f q)
    (hedge : ∀ y, (𝓡∂ 3).IsBoundaryPoint y → ∀ᶠ z in 𝓝 y, q z = fstValue g w false z) :
    ∃ ψ' : N → ℂ, P.IsTransversePair φ ψ' ∧ (∀ x ∈ P.edge, ψ' =ᶠ[𝓝 x] ψ) ∧
      P.sheet ψ' = s '' {y | q y = 1} := by
  have hψ := hp.isSheet_right
  have hh := P.isCompactSide.contMDiff
  obtain ⟨a, ha, hqa⟩ := exists_height hm hedge
  -- the difference of the two angles in the collar
  let d : N → ℝ := fun x => Canon.turn (q (r x) * (starRingEnd ℂ) (ψ x))
  have hd : ∀ x, 0 ≤ P.height x → P.height x < a →
      d x = flatAngle w (Canon.turn (ψ x)) - Canon.turn (ψ x) ∧
        q (r x) = Circle.exp (2 * π * flatAngle w (Canon.turn (ψ x))) := by
    intro x hx hxa
    have h1 : q (r x) = Circle.exp (2 * π * flatAngle w (Canon.turn (ψ x))) := by
      rw [hqa x hx hxa, ← hm.apply_retract x hx, hg, hm.retract_apply]
      rfl
    have h2 : (q (r x) : ℂ) * (starRingEnd ℂ) (ψ x) = (Circle.exp
        (2 * π * (flatAngle w (Canon.turn (ψ x)) - Canon.turn (ψ x))) : ℂ) := by
      rw [mul_sub, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.coe_mul,
        Circle.coe_inv_eq_conj, exp_turn (hψ.norm_eq_one x hx), h1]
    refine ⟨turn_eq_of_abs_lt ?_ (abs_flatAngle_sub_lt hw (turn_mem_Ioc _)) ?_, h1⟩
    · rw [h2]
      exact Circle.coe_ne_zero _
    · rw [h2, Circle.norm_coe, Complex.ofReal_one, one_mul]
  -- the new map
  let τ : N → ℝ := fun x => smoothTransition (3 * P.height x / a - 1)
  let ψ' : N → ℂ := fun x =>
    if P.height x < a then ψ x * Circle.exp (2 * π * (τ x * d x)) else q (r x)
  have hτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ := smoothTransition.contDiff.contMDiff.comp
    (((contDiff_const.mul contDiff_id).div_const a).sub contDiff_const |>.contMDiff.comp hh)
  have hτ01 : ∀ x, τ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hlow : ∀ x, P.height x < a / 3 → ψ' x = ψ x := fun x hx => by
    have h0 : τ x = 0 := smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one ha]
      linarith)
    simp only [ψ', if_pos (show P.height x < a by linarith), h0, zero_mul, mul_zero,
      Circle.exp_zero, Circle.coe_one, mul_one]
  have hmid : ∀ x, 0 ≤ P.height x → P.height x < a → ψ' x = Circle.exp (2 * π * (Canon.turn (ψ x) +
      τ x * (flatAngle w (Canon.turn (ψ x)) - Canon.turn (ψ x)))) := fun x hx hxa => by
    simp only [ψ', if_pos hxa, (hd x hx hxa).1, mul_add, Circle.exp_add, Circle.coe_mul,
      exp_turn (hψ.norm_eq_one x hx)]
  have hhigh : ∀ x, 2 * a / 3 ≤ P.height x → ψ' x = q (r x) := fun x hx => by
    rcases lt_or_ge (P.height x) a with hxa | hxa
    · have h1 : τ x = 1 := smoothTransition.one_of_one_le (by
        rw [le_sub_iff_add_le, le_div_iff₀ ha]
        linarith)
      have h0 : 0 ≤ P.height x := by linarith
      rw [hmid x h0 hxa, (hd x h0 hxa).2, h1, one_mul, add_sub_cancel]
    · exact if_neg hxa.not_gt
  have hone : ∀ x, 0 ≤ P.height x → (ψ' x = 1 ↔ q (r x) = 1) := fun x hx => by
    rcases lt_or_ge (P.height x) a with hxa | hxa
    · have h1 := exp_blend_eq_one_iff hw (turn_mem_Ioc (ψ x)) (right_mem_Icc.2 zero_le_one)
      rw [one_mul, add_sub_cancel] at h1
      rw [hmid x hx hxa, (hd x hx hxa).2, Circle.coe_eq_one, h1,
        exp_blend_eq_one_iff hw (turn_mem_Ioc (ψ x)) (hτ01 x)]
    · rw [hhigh x (by linarith), Circle.coe_eq_one]
  have hsheet : P.sheet ψ' = s '' {y | q y = 1} := by
    ext x
    constructor
    · exact fun hx => ⟨r x, (hone x hx.1).1 hx.2, hm.apply_retract x hx.1⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hm.mem_side y, (hone _ (hm.mem_side y)).2 (by rwa [hm.retract_apply])⟩
  have hnear : ∀ x ∈ P.edge, ψ' =ᶠ[𝓝 x] ψ := fun x hx => by
    filter_upwards [(isOpen_lt P.continuous_height continuous_const).mem_nhds
      (show P.height x < a / 3 by rw [show P.height x = 0 from hx]; positivity)] with z hz
      using hlow z hz
  have hqr : ∀ x, 0 < P.height x → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z => (q (r z) : ℂ)) x :=
    fun x hx => (hq.contMDiff_right.contMDiffAt).comp x (hm.contMDiffOn_retract.contMDiffAt
      (mem_of_superset ((isOpen_lt continuous_const P.continuous_height).mem_nhds hx)
        fun z (hz : 0 < P.height z) => hz.le))
  have hmul : ∀ {u v : N → ℂ} {x : N}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ u x →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ v x → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z => u z * v z) x :=
    fun {u v x} hu hv => (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt
      (f := fun z => (u z, v z)) (hu.prodMk_space hv)
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ' := fun x => by
    rcases lt_or_ge (P.height x) (a / 3) with h1 | h1
    · refine (hψ.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt P.continuous_height continuous_const).mem_nhds h1] with z hz
        using hlow z hz
    have h0 : 0 < P.height x := by linarith
    rcases lt_or_ge (P.height x) a with h2 | h2
    · have hdx : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ d x := by
        refine ContDiffAt.comp_contMDiffAt (f := fun z => (q (r z) : ℂ) * (starRingEnd ℂ) (ψ z))
          (contDiffAt_turn ?_) (hmul (hqr x h0) ?_)
        · refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, mul_ne_zero (Circle.coe_ne_zero _)
            ((map_ne_zero _).2 (norm_ne_zero_iff.1 (by
              rw [hψ.norm_eq_one x h0.le]
              exact one_ne_zero)))⟩
          have h3 := abs_flatAngle_sub_lt hw (turn_mem_Ioc (ψ x))
          have h4 : d x = 1 / 2 := (congrArg (· / (2 * π)) h).trans (by field_simp)
          rw [← (hd x h0.le h2).1, h4, abs_of_pos one_half_pos] at h3
          exact h3.false
        · exact Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp x (hψ.contMDiff x)
      have he : ContDiff ℝ ∞ fun u : ℝ => (Circle.exp (2 * π * u) : ℂ) := by
        simp only [Circle.coe_exp]
        exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp
      refine (hmul (hψ.contMDiff x) (he.contDiffAt.comp_contMDiffAt (f := fun z => τ z * d z)
        ((hτ x).mul hdx))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt P.continuous_height continuous_const).mem_nhds h2] with z hz
        using if_pos hz
    · refine (hqr x h0).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const P.continuous_height).mem_nhds
        (show 2 * a / 3 < P.height x by linarith)] with z (hz : 2 * a / 3 < P.height z)
        using hhigh z hz.le
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (ψ' z).im := Complex.imCLM.contMDiff.comp hsmooth
  -- inside the piece the new map moves with one of the two maps
  have hvec : ∀ x, 0 < P.height x → ψ' x = 1 →
      (ψ x = 1 ∧ ∃ c > 0, ∀ v, mvfderiv (𝓡 3) (fun z => (ψ' z).im) x v =
        c * mvfderiv (𝓡 3) (fun z => (ψ z).im) x v) ∨
      (q (r x) = 1 ∧ ∀ V, Circle.angularSpeed (𝓡∂ 3) q (r x) V =
        mvfderiv (𝓡 3) (fun z => (ψ' z).im) x (mfderiv (𝓡∂ 3) (𝓡 3) s (r x) V)) := by
    intro x h0 hx
    rcases lt_or_ge (P.height x) a with h1 | h1
    · left
      obtain ⟨k, hk, hF⟩ := exists_hasDerivAt_flatAngle hw
      have ht : Canon.turn (ψ x) = 0 := by
        rwa [hmid x h0.le h1, Circle.coe_eq_one,
          exp_blend_eq_one_iff hw (turn_mem_Ioc (ψ x)) (hτ01 x)] at hx
      have hx1 : ψ x = 1 := by
        rw [← exp_turn (hψ.norm_eq_one x h0.le), ht, mul_zero, Circle.exp_zero, Circle.coe_one]
      have hev : ∀ᶠ z in 𝓝 x, 0 < P.height z ∧ P.height z < a :=
        ((isOpen_lt continuous_const P.continuous_height).inter
          (isOpen_lt P.continuous_height continuous_const)).mem_nhds ⟨h0, h1⟩
      refine ⟨hx1, 1 - τ x + τ x * k, ?_, fun v => ?_⟩
      · obtain ⟨h2, h3⟩ := hτ01 x
        rcases h2.eq_or_lt with h | h
        · rw [← h]
          norm_num
        · have := mul_pos h hk
          linarith
      · have e1 : (fun z => (ψ' z).im) =ᶠ[𝓝 x] fun z => Real.sin (2 * π * (Canon.turn (ψ z) +
            τ z * (flatAngle w (Canon.turn (ψ z)) - Canon.turn (ψ z)))) := hev.mono fun z hz => by
          simp only [hmid z hz.1.le hz.2, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        have e2 : (fun z => (ψ z).im) =ᶠ[𝓝 x] fun z => Real.sin (2 * π * Canon.turn (ψ z)) :=
          hev.mono fun z hz => by
            show (ψ z).im = _
            conv_lhs => rw [← exp_turn (hψ.norm_eq_one z hz.1.le), Circle.coe_exp,
              Complex.exp_ofReal_mul_I_im]
        have h := mvfderiv_sin_blend (T := fun z => Canon.turn (ψ z)) hF (flatAngle_zero w)
          ((ContDiffAt.comp_contMDiffAt (f := ψ) (contDiffAt_turn (by simp [hx1]))
            (hψ.contMDiff x)).mdifferentiableAt (by simp)) ((hτ x).mdifferentiableAt (by simp)) ht v
        rw [mvfderiv, mvfderiv, e1.mfderiv_eq, e2.mfderiv_eq]
        exact h
    · right
      have h2 := hone x h0.le |>.1 hx
      refine ⟨h2, fun V => ?_⟩
      have h4 : 2 * a / 3 < P.height (s (r x)) := by
        rw [hm.apply_retract x h0.le]
        linarith
      have h5 : ∀ᶠ z in 𝓝 (r x), ψ' (s z) = q z := by
        filter_upwards [(isOpen_lt continuous_const (P.continuous_height.comp
          hm.contMDiff.continuous)).mem_nhds h4] with z hz
        rw [hhigh (s z) (le_of_lt hz), hm.retract_apply]
      have h3 := angularSpeed_eq_mvfderiv (χ := ψ') hm (him.contMDiffAt (x := s (r x))) h5 h2 V
      rwa [hm.apply_retract x h0.le] at h3
  have hside : ∀ x, P.height x = 0 → ψ' x = ψ x := fun x hx => (hnear x hx).self_of_nhds
  have hnew : P.IsSheet ψ' := by
    refine ⟨hsmooth, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_,
      fun x hx => ?_⟩
    · rcases lt_or_ge (P.height x) a with h | h
      · rw [hmid x hx h, Circle.norm_coe]
      · rw [hhigh x (by linarith), Circle.norm_coe]
    · rcases hx.eq_or_lt with h0 | h0
      · rw [(show (fun y => (ψ' y).im) =ᶠ[𝓝 x] fun y => (ψ y).im from
          (hnear x h0.symm).mono fun y hy => by simp only [hy]).mfderiv_eq]
        exact hψ.regular x hx (hside x h0.symm ▸ h1)
      rcases hvec x h0 h1 with ⟨h2, c, hc, h3⟩ | ⟨h2, h3⟩
      · obtain ⟨v, hv⟩ := exists_vector_ne_zero (hψ.regular x hx h2)
        exact mfderiv_ne_zero_of_vector (v := v) (by
          rw [h3]
          exact mul_ne_zero hc.ne' hv)
      · obtain ⟨V, -, hV, -⟩ := hq.exists_pos_right _ h2
        exact mfderiv_ne_zero_of_vector ((h3 V).symm.trans_ne hV.ne')
    · rw [(show (fun y => (P.height y, (ψ' y).im)) =ᶠ[𝓝 x] fun y => (P.height y, (ψ y).im) from
        (hnear x hx).mono fun y hy => by simp only [hy]).mfderiv_eq]
      exact hψ.transverse x hx (hside x hx ▸ h1)
    · rw [(show (fun y => (P.height y, P.sign y, (ψ' y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.sign y, (ψ y).im) from
        (hnear x hx).mono fun y hy => by simp only [hy]).mfderiv_eq]
      exact hψ.transverse_sutures x hx hs (hside x hx ▸ h1)
    · rw [hside x (P.filled_subset hx).1]
      exact hψ.ne_one_of_filled x hx
  refine ⟨ψ', ⟨hp.isSheet_left, hnew, fun x hx => ?_, fun x hx => ?_⟩, hnear, hsheet⟩
  · rcases hx.1.1.eq_or_lt with h0 | h0
    · rw [(show (fun y => ((φ y).im, (ψ' y).im)) =ᶠ[𝓝 x] fun y => ((φ y).im, (ψ y).im) from
        (hnear x h0.symm).mono fun y hy => by simp only [hy]).mfderiv_eq]
      exact hp.regular x ⟨hx.1, hx.1.1, hside x h0.symm ▸ hx.2.2⟩
    have h1 := (hp.isSheet_left.contMDiff_im x).mdifferentiableAt (by simp)
    have h2 := (him x).mdifferentiableAt (by simp)
    rcases hvec x h0 hx.2.2 with ⟨h3, c, hc, h4⟩ | ⟨h3, h4⟩
    · have h5 := hp.regular x ⟨hx.1, hx.1.1, h3⟩
      have h6 := (hψ.contMDiff_im x).mdifferentiableAt (by simp)
      obtain ⟨v, hv1, hv2⟩ := exists_pair_vector h1 h6 h5 1 0
      obtain ⟨u, -, hu⟩ := exists_pair_vector h1 h6 h5 0 1
      exact surjective_pair_of_vectors h1 h2 (v := v) (w := u) (by rw [hv1]; exact one_ne_zero)
        (by rw [h4, hv2, mul_zero]) (by rw [h4, hu, mul_one]; exact hc.ne')
    · have h5 : f (r x) = 1 := by
        rw [← Circle.coe_eq_one, ← hf, hm.apply_retract x h0.le, hx.1.2]
      obtain ⟨V, -, hV, hV0⟩ := hq.exists_pos_left _ h5
      obtain ⟨W, -, hW, -⟩ := hq.exists_pos_right _ h3
      have h6 := angularSpeed_eq_mvfderiv (χ := φ) hm (hp.isSheet_left.contMDiff_im _)
        (Eventually.of_forall hf) h5 V
      rw [hm.apply_retract x h0.le] at h6
      exact surjective_pair_of_vectors h1 h2 (h6.symm.trans_ne hV.ne')
        ((h4 V).symm.trans (hV0 h3)) ((h4 W).symm.trans_ne hW.ne')
  · rw [(show (fun y => (((φ y).im, (ψ' y).im), P.height y)) =ᶠ[𝓝 x]
      fun y => (((φ y).im, (ψ y).im), P.height y) from
      (hnear x hx.1.1).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact hp.transverse x ⟨hx.1, hx.1.1, hside x hx.1.1 ▸ hx.2.2⟩

end FurtherTheorems.ZeroSurgery

end
