/-
The straight sheet about a strand with turning fields is a turned product.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Retract
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Lanes
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Powers
import Canon.Lemmas.Lasagna.TwoHandle.Twist.TurnAngle

/-!
# The straight sheet as a turned product

In the coordinates of the strand the straight sheet is the lane `-1`.  A linear bijection of the
plane winds the circle once, one way or the other, so the vectors of the coordinates that turn `n`
times in the disc have an angle which changes by `± n` turns; the straight sheet with `p` turns
inside and `q` outside is therefore the product whose strand turns `± (p - q)` times.

## Main results

* `Lasagna.TwistModel.exists_winding`: the angle of a linear bijection on the circle.
* `Lasagna.TwistModel.exists_straight_turns`: the straight sheet as a turned product.
-/

open scoped Manifold ContDiff Topology Real
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

universe v w

/-- A linear bijection of the plane has on the circle an angle gaining or losing one turn in a
turn. -/
theorem exists_winding (B : ℂ →ₗ[ℝ] ℂ) (hB : Injective B) :
    ∃ (σ : ℤ) (χ : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧ Continuous χ ∧
      (∀ φ : ℝ, ∃ c : ℝ, 0 < c ∧
        B (Complex.exp (φ * Complex.I)) = (c : ℂ) * Complex.exp (χ φ * Complex.I)) ∧
      ∀ (φ : ℝ) (j : ℤ), χ (φ + 2 * π * j) = χ φ + σ * (2 * π * j) := by
  set α : ℂ := (B 1 - Complex.I * B Complex.I) / 2 with hα
  set β : ℂ := (B 1 + Complex.I * B Complex.I) / 2 with hβ
  have hB' : ∀ z : ℂ, B z = α * z + β * starRingEnd ℂ z := fun z => by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by
      apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rw [show (starRingEnd ℂ) z = (z.re : ℂ) - (z.im : ℂ) * Complex.I by
      apply Complex.ext <;> simp, hα, hβ]
    conv_rhs => enter [1, 2]; rw [← Complex.re_add_im z]
    linear_combination ((z.im : ℂ) * B Complex.I) * Complex.I_sq
  have hconj : ∀ φ : ℝ, starRingEnd ℂ (Complex.exp (φ * Complex.I)) =
      Complex.exp ((-φ : ℝ) * Complex.I) := fun φ => by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
      mul_neg, neg_mul]
  have hne : ‖α‖ ≠ ‖β‖ := fun e => by
    rcases eq_or_ne β 0 with h0 | h0
    · rw [h0, norm_zero, norm_eq_zero] at e
      exact one_ne_zero (hB (show B 1 = B 0 by rw [hB', e, h0]; simp))
    set φ : ℝ := -Complex.arg (-α / β) / 2 with hφ
    have hn : ‖-α / β‖ = 1 := by
      rw [norm_div, norm_neg, e, div_self (norm_ne_zero_iff.2 h0)]
    have hw := Complex.norm_mul_exp_arg_mul_I (-α / β)
    rw [hn, Complex.ofReal_one, one_mul] at hw
    have hsplit : Complex.exp ((-φ : ℝ) * Complex.I) = -α / β * Complex.exp (φ * Complex.I) := by
      rw [← hw, ← Complex.exp_add, hφ]
      push_cast
      congr 1
      ring
    refine Complex.exp_ne_zero ((φ : ℂ) * Complex.I)
      (hB (show B _ = B 0 by rw [hB', hconj, hsplit, map_zero]; field_simp; ring))
  -- the larger part gives the turn, the smaller one less than half a turn
  have key : ∀ (σ : ℤ) (γ δ : ℂ), ‖δ‖ < ‖γ‖ →
      (∀ φ : ℝ, B (Complex.exp (φ * Complex.I)) = γ * Complex.exp ((σ * φ : ℝ) * Complex.I) +
        δ * Complex.exp ((-(σ * φ) : ℝ) * Complex.I)) → (σ = 1 ∨ σ = -1) →
      ∃ (σ : ℤ) (χ : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧ Continuous χ ∧
        (∀ φ : ℝ, ∃ c : ℝ, 0 < c ∧
          B (Complex.exp (φ * Complex.I)) = (c : ℂ) * Complex.exp (χ φ * Complex.I)) ∧
        ∀ (φ : ℝ) (j : ℤ), χ (φ + 2 * π * j) = χ φ + σ * (2 * π * j) := by
    intro σ γ δ hlt heq hσ
    have hγ : γ ≠ 0 := fun h => by
      rw [h, norm_zero] at hlt
      exact (norm_nonneg δ).not_gt hlt
    set K : ℝ → ℂ := fun φ => 1 + δ / γ * Complex.exp ((-(2 * (σ * φ)) : ℝ) * Complex.I) with hK
    have hKre : ∀ φ, 0 < (K φ).re := fun φ => by
      have h : ‖δ / γ * Complex.exp ((-(2 * (σ * φ)) : ℝ) * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div,
          div_lt_one (norm_pos_iff.2 hγ)]
        exact hlt
      have := abs_le.1 (Complex.abs_re_le_norm
        (δ / γ * Complex.exp ((-(2 * (σ * φ)) : ℝ) * Complex.I)))
      simp only [hK, Complex.add_re, Complex.one_re]
      linarith
    have hKc : Continuous fun φ => Complex.arg (K φ) := by
      refine continuous_iff_continuousAt.2 fun φ => ?_
      exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hKre φ)))).comp
        (by fun_prop : Continuous K).continuousAt
    refine ⟨σ, fun φ => Complex.arg γ + σ * φ + Complex.arg (K φ), hσ,
      (continuous_const.add (continuous_const.mul continuous_id)).add hKc,
      fun φ => ⟨‖γ‖ * ‖K φ‖, mul_pos (norm_pos_iff.2 hγ) (norm_pos_iff.2 fun h => ?_), ?_⟩,
      fun φ j => ?_⟩
    · have := hKre φ
      rw [h, Complex.zero_re] at this
      exact lt_irrefl _ this
    · have e : B (Complex.exp (φ * Complex.I)) =
          γ * Complex.exp ((σ * φ : ℝ) * Complex.I) * K φ := by
        rw [heq, hK]
        simp only [mul_add, mul_one]
        congr 1
        field_simp
        rw [mul_assoc, ← Complex.exp_add]
        push_cast
        congr 1
        ring_nf
      rw [e]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I γ, ← Complex.norm_mul_exp_arg_mul_I (K φ)]
      push_cast
      simp only [add_mul, Complex.exp_add]
      ring
    · have : K (φ + 2 * π * j) = K φ := by
        simp only [hK]
        congr 2
        rw [show ((-(2 * (σ * (φ + 2 * π * j))) : ℝ) : ℂ) * Complex.I =
            ((-(2 * (σ * φ)) : ℝ) : ℂ) * Complex.I +
              ((-(2 * σ * j) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only [this]
      ring
  rcases hne.lt_or_gt with h | h
  · refine key (-1) β α h (fun φ => ?_) (Or.inr rfl)
    rw [hB', hconj, add_comm]
    norm_num
  · refine key 1 α β h (fun φ => ?_) (Or.inl rfl)
    rw [hB', hconj]
    norm_num

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Theory.{v} R N}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ}

theorem sliceRadius_lanePoint {r : ℝ} (hr : r ≤ 1) (d t x : ℝ) :
    sliceRadius (lanePoint r d t x) = r := by
  rw [sliceRadius, norm_lanePoint (by linarith), root_of_le (by nlinarith),
    Real.sqrt_sq (by linarith)]
  ring

/-- **The straight sheet as a turned product.** -/
theorem exists_straight_turns (A : Theory.{v} R N) (T : Knot.Tube L) (hΦ : IsPairChart a Φ) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ (p q : ℤ)
      (D E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      IsPieces T (cutPieces a Φ (fun y => y.2 ^ 3 + 1)
        (fingerField Φ (fun y => y.2 ^ 3 + 1) p q)) D →
      IsTwisted T (Pi.single a (σ * (p - q))) E → ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
        cabledValue A D (fun _ => d) (fun _ => v) = cabledValue A E (fun _ => d) (fun _ => v) := by
  classical
  set M : ℂ →L[ℝ] ℂ := fderiv ℝ Φ (-1 : ℝ)
  let e : ℂ ≃ₗ[ℝ] ℂ := LinearMap.equivOfDetNeZero (M : ℂ →ₗ[ℝ] ℂ) (hΦ.det_ne _)
  have he : ∀ z, M (e.symm z) = z := e.apply_symm_apply
  have hlane : e.symm Complex.I = laneVec Φ (-1) :=
    e.injective ((e.apply_symm_apply _).trans (fderiv_laneVec hΦ.det_ne (-1)).symm)
  -- the code of the vector at the argument `φ`, turned to the standard circle
  let S : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => Complex.I * starRingEnd ℂ ⟨3 * z.re, z.im⟩
      map_add' := fun x y => by apply Complex.ext <;> simp [mul_add, add_comm]
      map_smul' := fun c x => by apply Complex.ext <;> simp [mul_left_comm] }
  let B : ℂ →ₗ[ℝ] ℂ := S ∘ₗ e.symm.toLinearMap ∘ₗ (LinearMap.mulLeft ℝ Complex.I)
  have hBi : Injective B := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    simp only [B, S, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_eq_zero,
      Complex.I_ne_zero, false_or, map_eq_zero] at hz
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hz
    have h : e.symm (Complex.I * z) = 0 :=
      Complex.ext (by simpa using h1) (by simpa using h2)
    simpa [Complex.I_ne_zero] using h
  obtain ⟨σ, χ, hσ, hχ, hcode, hper⟩ := exists_winding B hBi
  refine ⟨-σ, by rcases hσ with rfl | rfl <;> simp, fun p q D E hD hE d v => ?_⟩
  set n := -σ * (p - q) with hn
  set N' : Slice → ℂ × ℂ := fun y => ((0 : ℂ), e.symm (turnVec n (sliceRadius y))) with hN'
  set F : Slice → ℝ := fun y => y.2 ^ 3 + 1 with hF
  have hFs : IsSheet F := by
    have h := isSheet_bumpSheet 2 (s := 1) (by simp)
    rwa [show bumpSheet 2 1 = F from funext fun y => (fingerStage_join _ _).2.2] at h
  have hN's : ContDiff ℝ ∞ N' := contDiff_const.prodMk
    (e.symm.toContinuousLinearEquiv.contDiff.comp
      ((contDiff_turnVec n).comp contDiff_sliceRadius))
  have hFe : ∀ y, windowFun y = 0 → F =ᶠ[𝓝 y] fun z => z.2 ^ 3 + 1 :=
    fun _ _ => EventuallyEq.rfl
  have hlast : ∀ y, windowFun y = 0 → N' y = ((0 : ℂ), laneVec Φ (-1)) := fun y h => by
    simp only [hN', turnVec_of_edge n h, hlane]
  have hx : ∀ y, F y = 0 ↔ y.2 = -1 := fun y => by
    constructor
    · intro h
      have h' : (y.2 + 1) * (y.2 ^ 2 - y.2 + 1) = 0 := by
        simp only [hF] at h
        linear_combination h
      exact eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.1 h').resolve_right (by nlinarith [sq_nonneg (y.2 - 1 / 2)]))
    · intro h
      simp only [hF, h]
      norm_num
  have hdF : ∀ y v, fderiv ℝ F y v = 3 * y.2 ^ 2 * v.2 := fun y v =>
    fderiv_of_eventuallyEq_snd (f := fun x => x ^ 3 + 1) EventuallyEq.rfl
      ((hasDerivAt_pow 3 y.2).add_const 1 |>.congr_deriv (by norm_num)) v
  -- the angle of the turning vectors, which on the edges is that of the field
  set φ : Slice → ℝ := fun y => 2 * π * n * turnProfile (sliceRadius y) with hφ
  have hangle : ∀ y ∈ window F, ∃ c : ℝ, 0 < c ∧
      code F y (N' y) = c • angleDir (χ (φ y)) := fun y hy => by
    obtain ⟨c, hc, h⟩ := hcode (φ y)
    refine ⟨c, hc, ?_⟩
    have hB : B (Complex.exp (φ y * Complex.I)) = Complex.I * starRingEnd ℂ
        (code F y (N' y)) := by
      rw [code_apply, hdF, (hx y).1 hy.1]
      simp only [B, S, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.mulLeft_apply, hN', hφ, turnVec]
      norm_num [proj, height]
    rw [hB] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h1 h2
    apply Complex.ext <;> simp [angleDir, h1, h2]
  obtain ⟨c₀, hc₀, hc₀e⟩ := hcode 0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, χ 0 = laneAngle 3 (laneVec Φ (-1)) + 2 * π * j := by
    have hv : laneVec Φ (-1) ≠ 0 := fun h => Complex.I_ne_zero
      ((fderiv_laneVec hΦ.det_ne (-1)).symm.trans (by rw [h, map_zero]))
    obtain ⟨c, hc, h⟩ := exists_eq_smul_angleDir three_ne_zero hv 0
    refine exists_eq_add_of_smul_angleDir hc₀ hc ?_
    rw [show laneAngle 3 (laneVec Φ (-1)) = laneAngle 3 (laneVec Φ (-1)) + 2 * π * (0 : ℤ) by simp,
      ← h]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, B, S, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply, mul_one,
      LinearEquiv.coe_coe, hlane] at hc₀e
    have h1 := congrArg Complex.re hc₀e
    have h2 := congrArg Complex.im hc₀e
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h1 h2
    apply Complex.ext <;> simp [angleDir, h1, h2]
  set θ : Slice → ℝ := fun y => χ (φ y) + 2 * π * (p - j : ℤ) with hθ
  have hθa : HasAngle F N' θ := by
    refine ⟨((hχ.comp (continuous_const.mul
      (contDiff_turnProfile.continuous.comp contDiff_sliceRadius.continuous))).add
        continuous_const).continuousOn, fun y hy => ?_⟩
    obtain ⟨c, hc, h⟩ := hangle y hy
    refine ⟨c, hc, ?_⟩
    rw [h, hθ, angleDir, angleDir]
    simp only [show 2 * π * ((p - j : ℤ) : ℝ) = (p - j : ℤ) * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hθe : ∀ y, windowFun y = 0 → θ y = fingerAngle Φ p q y := fun y h => by
    simp only [hθ, hφ, fingerAngle]
    rcases norm_sq_eq_of_windowFun_eq_zero h with u | u
    · rw [sliceRadius, u, root_of_le (by norm_num), Real.sqrt_one, turnProfile_eq_one (by norm_num),
        fall_eq_one (by norm_num) (by norm_num), mul_one,
        show (2 * π * (n : ℝ)) = 0 + 2 * π * n by ring, hper, hn]
      have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      push_cast
      linear_combination hj - 2 * π * (p - q : ℝ) * hσ2
    · rw [sliceRadius, u, root_of_le (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), turnProfile_eq_zero (by norm_num), mul_zero,
        fall_eq_zero (by norm_num) (by norm_num)]
      push_cast
      linear_combination hj
  -- the product is the straight sheet with the turning vectors
  have hE' : IsPieces T (cutPieces a Φ F N') E := by
    have hP := isValid_sheetPieces hΦ hFs hN's hθa.isTransverse
    have hinner : ∀ b, (b = a ∧ innerLane a b = (none, -1)) ∨
        ∃ h : b ≠ a, innerLane a b = (some ⟨b, h⟩, 0) := fun b => by
      by_cases h : b = a
      · exact Or.inl ⟨h, by simp [innerLane, laneIndex, h]⟩
      · exact Or.inr ⟨h, by simp [innerLane, laneIndex, h]⟩
    refine (image_lanes (T := T) (Jr := Icc (1 / 2 : ℝ) 1) (lane := innerLane a) hP
      subset_rfl (fun r _ i y _ => ?_) (fun b => ?_) (fun b r _ w _ => ?_)
      (R := id) differentiable_id (γ := fun b _ => b.point)
      (V := fun b r => turnVec ((Pi.single a n : Strand k → ℤ) b) r)
      (fun b => contDiff_const) (fun b r _ => Eventually.of_forall fun s t => ?_)
      (fun b r hr t => ?_)).elim fun h1 h23 => ?_
    rotate_left
    rotate_left
    rotate_left
    rotate_left
    rotate_left
    · obtain ⟨h2, h3⟩ := h23
      simp only [image_id', id_eq, tangentMap_id, Prod.map_id] at h1 h2 h3
      obtain ⟨hf, hv⟩ := hE.surface_eq
      have hw : ∀ i, {y ∈ window (cutPieces a Φ F N' i).fn | 2 - ‖y.1‖ ∈ Icc (1 / 2 : ℝ) 1} =
          window (cutPieces a Φ F N' i).fn := fun i => sep_eq_self_iff_mem_true.2 fun y hy => by
        obtain ⟨a1, a2⟩ := windowFun_nonneg_iff.1 hy.2
        exact ⟨by linarith, by linarith⟩
      simp only [hw] at h1 h2 h3
      exact ⟨hE.1, (hE.2.1.trans (Set.ext fun x => mem_strandCylinders_iff)).trans h1.symm,
        hf.trans h2.symm, hv.trans h3.symm⟩
    · cases i with
      | none =>
        refine ((hx y).trans ⟨fun h => ⟨a, by simp [innerLane, laneIndex, h]⟩, ?_⟩)
        rintro ⟨b, hb⟩
        rcases hinner b with ⟨-, h⟩ | ⟨h', h⟩ <;> rw [h] at hb <;> simp at hb
        exact hb.symm
      | some c =>
        refine ⟨fun h => ⟨c.1, ?_⟩, ?_⟩
        · rw [show y.2 = 0 from h]
          simp [innerLane, laneIndex, c.2]
        rintro ⟨b, hb⟩
        rcases hinner b with ⟨-, h⟩ | ⟨h', h⟩ <;> rw [h] at hb <;> simp at hb
        exact hb.2.symm
    · rcases hinner b with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h] <;> rfl
    · rcases hinner b with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
      · show (∀ v, fderiv ℝ F (w, -1) (v, 0) = 0) ∧
          0 < b.direction * b.direction * fderiv ℝ F (w, -1) (0, 1)
        simp only [hdF]
        rcases b.direction_eq with hd | hd <;> norm_num [hd]
      · rcases b.direction_eq with hd | hd <;>
          simp [cutPieces, strandPiece, fderiv_snd, hd]
    · show s • tubeFun T b.1 (t, _) = _
      rcases hinner b with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
      · simp [cutPieces, hΦ.apply_neg_one]
      · simp [cutPieces, strandPiece]
    · have hr2 : r < 2 := by linarith [hr.2]
      have hr0 : 0 < r := by linarith [hr.1]
      have hz : ∀ (P : Piece m), P.IsValid → ∀ (x : ℝ) (u : ℂ),
          fderiv ℝ (sheetMap T P.idx P.dir P.coord) (lift (lanePoint r P.dir t x)) ((0 : ℂ), u) =
            r • fderiv ℝ (tubeFun T P.idx) (t, P.coord x) ((0 : ℝ), fderiv ℝ P.coord x u) :=
        fun P hP x u => by
          have h := fderiv_sheetMap_lanePoint (T := T) hP.dir_eq hP.contDiff_coord hr0 hr2 t x
            ((0 : ℝ), u)
          simp at h
          exact h
      rw [fderiv_id, ContinuousLinearMap.id_apply]
      rcases hinner b with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
      · show fderiv ℝ _ _ (N' _) = _
        refine (hz _ (hP none) (-1) _).trans ?_
        simp only [cutPieces, hN', sliceRadius_lanePoint hr.2, Pi.single_eq_same]
        rw [show ∀ z, fderiv ℝ Φ ((-1 : ℝ) : ℂ) (e.symm z) = z from he, Complex.ofReal_neg,
          Complex.ofReal_one, hΦ.apply_neg_one]
      · refine (hz _ (hP (some ⟨b, h'⟩)) 0 _).trans ?_
        simp [cutPieces, strandPiece, fderiv_strand_coord, sliceRadius_lanePoint hr.2,
          Pi.single_eq_of_ne h']
  refine (cabledValue_eq_of_isIsotopicRel (isIsotopicRel_of_angle
    (isValid_sheetPieces hΦ hFs (contDiff_sheetField contDiff_const hFs.contDiff
      (contDiff_fingerAngle Φ p q))
      (hasAngle_fingerField hΦ hFs (fun _ _ => EventuallyEq.rfl) p q).isTransverse)
    (isValid_sheetPieces hΦ hFs hN's hθa.isTransverse)
    (fun i => by cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩) (disjoint_cutPieces hΦ) hD hE'
    (θ := fun i => i.elim (fingerAngle Φ p q) fun _ => strandAngle 0)
    (θ' := fun i => i.elim θ fun _ => strandAngle 0) (fun i => ?_) (fun i => ?_)
    fun i y hy hw => ?_) _ _).symm
  · cases i
    exacts [hasAngle_fingerField hΦ hFs (fun _ _ => EventuallyEq.rfl) p q,
      hasAngle_strandPiece _ _]
  · cases i
    exacts [hθa, hasAngle_strandPiece _ _]
  · cases i
    exacts [⟨((sheetField_edge hw :) : sheetField (fun _ => laneVec Φ (-1)) F (fingerAngle Φ p q) y =
      _).trans (hlast y hw).symm, (hθe y hw).symm⟩, ⟨rfl, rfl⟩]

end Lasagna.TwistModel

end
