/-
The number of full turns of a framing, of period one and of period `2π`.
-/
import Canon.Lemmas.Analysis.GaussLinking.ArcLinking
import Canon.Lemmas.Braid.AngularForm
import Canon.Lemmas.Knot.FramedTwist
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Framing.RelativeTurns
import Canon.Published3.Knot.RelativeTurns

/-!
# Turns of a framing around another, two definitions

`Canon.IsTurnedBy γ v k W` says that the field `W` along a closed curve of period one is the field
`v` turned by an angle that gains `k` full turns in a period, exactly and in a given frame.  The
official `Published3.IsTurnedBy γ v w k` counts, for any two framings of a closed curve of period
`2π`, the full turns that the second makes around the first.  The first is a normal form of the
second: a framing `w` makes `k` turns around `v` exactly when it can be deformed, through framings,
to a field of the first kind.

## Main results

* `Published3.Links.RelativeTurns.isTurnedBy_of_homotopy`: the number of turns is kept when a
  framing is deformed.
* `Published3.Links.RelativeTurns.isTurnedBy`: a field of the first kind makes `k` turns.
* `Published3.Links.RelativeTurns.isTurnedBy_iff`: the two notions agree up to deformation.
-/

noncomputable section

open Function Real Knot
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace Published3.Links.RelativeTurns

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {T x y : E} {γ v w w' W : ℝ → E} {k : ℤ} {θ : ℝ}

/-! ### The plane normal to a vector -/

/-- The cross product of independent vectors does not vanish. -/
theorem inner_cross_pos (h : LinearIndependent ℝ ![T, x]) : 0 < ⟪cross T x, cross T x⟫_ℝ := by
  refine real_inner_self_pos.2 fun h0 => h.ne_zero 0 ?_
  have h1 := cross_cross_self T x
  rw [h0, show cross T (0 : E) = 0 by ext i; fin_cases i <;> simp [cross]] at h1
  have h2 := (LinearIndependent.pair_iff.1 h ⟪T, x⟫_ℝ (-⟪T, T⟫_ℝ) (by rw [h1]; module)).2
  exact inner_self_eq_zero.1 (neg_eq_zero.1 h2)

/-- The part of `y` normal to `T` as a complex number, the positive real axis being the direction
of `x` and the positive imaginary axis that of `T × x`. -/
def coord (T x y : E) : ℂ :=
  ⟨⟪y, cross (cross T x) T⟫_ℝ, ⟪y, cross T x⟫_ℝ * ‖T‖⟩

/-- A vector in the frame `T`, `x`, `T × x`. -/
theorem frame_expansion (T x y : E) :
    ⟪cross T x, cross T x⟫_ℝ • y = ⟪y, cross (cross T x) T⟫_ℝ • x +
      ⟪y, cross T x⟫_ℝ • cross T x + ⟪y, cross x (cross T x)⟫_ℝ • T := by
  simp only [inner_eq_three]
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The coordinate in the normal plane is linear and vanishes along the axis. -/
theorem coord_add_smul (T x : E) (a b c : ℝ) (hT : ‖T‖ ≠ 0) :
    coord T x (a • x + b • ‖T‖⁻¹ • cross T x + c • T) =
      (⟪cross T x, cross T x⟫_ℝ : ℂ) * (a + b * Complex.I) := by
  have h1 : ⟪x, cross (cross T x) T⟫_ℝ = ⟪cross T x, cross T x⟫_ℝ := by
    simp only [inner_eq_three]
    simp [cross]
    ring
  have h2 : ⟪T, cross (cross T x) T⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_right]
  have h3 : ⟪cross T x, cross (cross T x) T⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left]
  have h4 : ⟪x, cross T x⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_right]
  have h5 : ⟪T, cross T x⟫_ℝ = 0 := by rw [real_inner_comm, inner_cross_left]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    simp only [coord, inner_add_left, inner_smul_left, h1, h2, h3]
    simp [mul_comm]
  · rw [Complex.im_ofReal_mul]
    simp only [coord, inner_add_left, inner_smul_left, h4, h5]
    simp
    field_simp

/-- The angle from one vector to another is the argument of the coordinate. -/
theorem isAngleAbout_iff (h : LinearIndependent ℝ ![T, x]) :
    IsAngleAbout T x y θ ↔ ∃ ρ : ℝ, 0 < ρ ∧ coord T x y = ρ * Complex.exp (θ * Complex.I) := by
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne_zero 0)
  have hD := inner_cross_pos h
  constructor
  · rintro ⟨-, r, c, hr, hy⟩
    rw [← cross_eq_crossProduct, smul_add, smul_smul, smul_smul] at hy
    refine ⟨_, mul_pos hr hD, ?_⟩
    rw [hy, coord_add_smul T x _ _ _ hn, Complex.exp_mul_I]
    push_cast
    ring
  · rintro ⟨ρ, hρ, hc⟩
    have h1 : ⟪y, cross (cross T x) T⟫_ℝ = ρ * cos θ := (congrArg Complex.re hc).trans (by
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re])
    have h2 : ⟪y, cross T x⟫_ℝ * ‖T‖ = ρ * sin θ := (congrArg Complex.im hc).trans (by
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im])
    have he := congrArg (fun z => (⟪cross T x, cross T x⟫_ℝ)⁻¹ • z) (frame_expansion T x y)
    have h2' : ⟪y, cross T x⟫_ℝ = ρ * sin θ * ‖T‖⁻¹ := by rw [← h2, mul_inv_cancel_right₀ hn]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hD.ne', one_smul, h1, h2'] at he
    refine ⟨h, ρ / ⟪cross T x, cross T x⟫_ℝ, (⟪cross T x, cross T x⟫_ℝ)⁻¹ *
      ⟪y, cross x (cross T x)⟫_ℝ, div_pos hρ hD, he.trans ?_⟩
    rw [← cross_eq_crossProduct]
    module

/-- The coordinate of a vector that is not a multiple of the axis does not vanish. -/
theorem coord_ne_zero (h : LinearIndependent ℝ ![T, x]) (hy : LinearIndependent ℝ ![T, y]) :
    coord T x y ≠ 0 := fun h0 => by
  have h1 : ⟪y, cross (cross T x) T⟫_ℝ = 0 := congrArg Complex.re h0
  have h2 : ⟪y, cross T x⟫_ℝ * ‖T‖ = 0 := congrArg Complex.im h0
  have he := frame_expansion T x y
  rw [h1, (mul_eq_zero.1 h2).resolve_right (norm_ne_zero_iff.2 (h.ne_zero 0)), zero_smul,
    zero_smul, zero_add, zero_add] at he
  exact (inner_cross_pos h).ne' (neg_eq_zero.1 (LinearIndependent.pair_iff.1 hy
    ⟪y, cross x (cross T x)⟫_ℝ (-⟪cross T x, cross T x⟫_ℝ)
      (by rw [neg_smul, he, add_neg_cancel])).2)

/-- The cross product is continuous. -/
theorem continuous_cross : Continuous fun p : E × E => cross p.1 p.2 :=
  (contDiff_cross (m := 0) contDiff_fst contDiff_snd).continuous

/-- The coordinate depends continuously on the three vectors. -/
theorem continuous_coord {X : Type*} [TopologicalSpace X] {f g h : X → E} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun p => coord (f p) (g p) (h p) := by
  have hx : Continuous fun p => cross (f p) (g p) := continuous_cross.comp (hf.prodMk hg)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((hh.inner (continuous_cross.comp (hx.prodMk hf))).prodMk ((hh.inner hx).mul hf.norm))

/-! ### Deformations of framings -/

/-- A field that stays in the half planes of another one makes as many turns. -/
theorem isTurnedBy_of_re_pos (hγ : Continuous (deriv γ)) (hγp : Periodic (deriv γ) (2 * π))
    (hv : Continuous v) (hvp : Periodic v (2 * π)) (hw : Continuous w) (hwp : Periodic w (2 * π))
    (hw' : Continuous w') (hwp' : Periodic w' (2 * π)) (h : Published3.IsTurnedBy γ v w k)
    (hpos : ∀ t, 0 < (coord (deriv γ t) (v t) (w' t) * conj (coord (deriv γ t) (v t) (w t))).re) :
    Published3.IsTurnedBy γ v w' k := by
  obtain ⟨θ, hθ, hk, hvw⟩ := h
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℂ, ∀ t, q t =
    coord (deriv γ t) (v t) (w' t) * conj (coord (deriv γ t) (v t) (w t)) := ⟨_, fun _ => rfl⟩
  have hqc : Continuous q := ((continuous_coord hγ hv hw').mul
    (Complex.continuous_conj.comp (continuous_coord hγ hv hw))).congr fun t => (hq t).symm
  have hq0 : ∀ t, 0 < (q t).re := fun t => hq t ▸ hpos t
  refine ⟨fun t => θ t + (q t).arg, hθ.add (continuous_iff_continuousAt.2 fun t =>
    (Complex.continuousAt_arg (.inl (hq0 t))).comp hqc.continuousAt), fun t => ?_, fun t => ?_⟩
  · simp only [hk t, hq, hγp t, hvp t, hwp t, hwp' t]
    ring
  · have hli := (hvw t).1
    obtain ⟨ρ, hρ, hz⟩ := (isAngleAbout_iff hli).1 (hvw t)
    have hn : 0 < ‖q t‖ := norm_pos_iff.2 fun h0 => (hq0 t).ne' (by rw [h0, Complex.zero_re])
    refine (isAngleAbout_iff hli).2 ⟨‖q t‖ / ρ, div_pos hn hρ, ?_⟩
    have h1 := (Complex.norm_mul_exp_arg_mul_I (q t)).trans (hq t)
    have h2 : Complex.exp (θ t * Complex.I) * conj (Complex.exp (θ t * Complex.I)) = 1 := by
      rw [Complex.mul_conj', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
    have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    rw [hz, map_mul, Complex.conj_ofReal] at h1
    push_cast
    rw [add_mul, Complex.exp_add, div_mul_eq_mul_div, eq_div_iff hρ']
    linear_combination (-Complex.exp (θ t * Complex.I)) * h1 -
      coord (deriv γ t) (v t) (w' t) * ρ * h2

/-- **The number of turns is kept when a framing is deformed.**  In a continuous family of fields
that are nowhere tangent to a closed curve all fields make the same number of turns around a given
one. -/
theorem isTurnedBy_of_homotopy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {F : X → ℝ → E} (hγ : Continuous (deriv γ)) (hγp : Periodic (deriv γ) (2 * π))
    (hv : Continuous v) (hvp : Periodic v (2 * π)) (hF : Continuous (uncurry F))
    (hFp : ∀ u, Periodic (F u) (2 * π)) (hli : ∀ t, LinearIndependent ℝ ![deriv γ t, v t])
    (hF' : ∀ u t, LinearIndependent ℝ ![deriv γ t, F u t]) (u u' : X)
    (h : Published3.IsTurnedBy γ v (F u) k) : Published3.IsTurnedBy γ v (F u') k := by
  refine PreconnectedSpace.induction₂' (fun u u' => Published3.IsTurnedBy γ v (F u) k →
    Published3.IsTurnedBy γ v (F u') k) (fun u => ?_) ⟨fun a b c hab hbc h => hbc (hab h)⟩ u u' h
  have hc : ∀ u, Continuous (F u) := fun u => hF.comp (Continuous.prodMk_right u)
  -- nearby fields lie in the half planes of the given one
  obtain ⟨R, hR⟩ : ∃ R : X → ℝ → ℝ, ∀ u' t, R u' t = (coord (deriv γ t) (v t) (F u' t) *
    conj (coord (deriv γ t) (v t) (F u t))).re := ⟨_, fun _ _ => rfl⟩
  have hRc : Continuous (uncurry R) :=
    (Complex.continuous_re.comp ((continuous_coord (hγ.comp continuous_snd)
      (hv.comp continuous_snd) hF).mul (Complex.continuous_conj.comp
        (continuous_coord hγ hv (hc u) |>.comp continuous_snd)))).congr fun p => (hR p.1 p.2).symm
  have hR0 : ∀ t, 0 < R u t := fun t => by
    rw [hR, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (coord_ne_zero (hli t) (hF' u t))
  have hev : ∀ᶠ u' in 𝓝 u, ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), 0 < R u' t :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      hRc.continuousAt.eventually (lt_mem_nhds (hR0 t))
  filter_upwards [hev] with u' hu'
  have hpos : ∀ t, 0 < R u' t := fun t => by
    have hp : Periodic (R u') (2 * π) := fun t => by simp only [hR, hγp t, hvp t, hFp u t, hFp u' t]
    obtain ⟨s, hs, hts⟩ := hp.exists_mem_Ico₀ two_pi_pos t
    exact (hu' s ⟨hs.1, hs.2.le⟩).trans_eq hts.symm
  refine ⟨fun h => isTurnedBy_of_re_pos hγ hγp hv hvp (hc u) (hFp u) (hc u') (hFp u') h
      fun t => ?_,
    fun h => isTurnedBy_of_re_pos hγ hγp hv hvp (hc u') (hFp u') (hc u) (hFp u) h fun t => ?_⟩
  · rw [← hR]
    exact hpos t
  · have := hpos t
    rw [hR, ← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm] at this
    exact this

/-- A vector, another one and the quarter turn of the second about the first are a positive
frame. -/
theorem triple_normalQuarter_pos (h : LinearIndependent ℝ ![T, x]) :
    0 < Canon.GaussIntegral.triple T x (normalQuarter T x) := by
  have hn : 0 < ‖T‖ := norm_pos_iff.2 (h.ne_zero 0)
  have he : Canon.GaussIntegral.triple T x (normalQuarter T x) =
      ‖T‖⁻¹ * ⟪cross T x, cross T x⟫_ℝ := by
    simp only [inner_eq_three, Canon.GaussIntegral.triple_def]
    simp [normalQuarter, cross]
    ring
  rw [he]
  exact mul_pos (inv_pos.2 hn) (inner_cross_pos h)

/-- **Turned fields turn.**  If the vectors of a framing are turned, each in a positive frame, by an
angle that gains `k` full turns in a period, then the turned field makes `k` full turns around the
framing. -/
theorem isTurnedBy_of_frame {φ : ℝ → ℝ} (hγ : Continuous (deriv γ))
    (hγp : Periodic (deriv γ) (2 * π)) (hv : Continuous v) (hvp : Periodic v (2 * π))
    (h : ∀ t, LinearIndependent ℝ ![deriv γ t, v t]) (hφ : Continuous φ)
    (hφp : ∀ t, φ (t + 2 * π) = φ t + k * (2 * π)) (hw : Continuous w)
    (hwp : Periodic w (2 * π))
    (hpos : ∀ t, 0 < Canon.GaussIntegral.triple (deriv γ t) (v t) (w t)) :
    Published3.IsTurnedBy γ v (fun t => cos (φ t) • v t + sin (φ t) • w t) k := by
  -- the second vector of the frame is deformed to the quarter turn of the first
  obtain ⟨F, hF⟩ : ∃ F : unitInterval → ℝ → E, ∀ u t, F u t = cos (φ t) • v t +
      sin (φ t) • ((1 - (u : ℝ)) • normalQuarter (deriv γ t) (v t) + (u : ℝ) • w t) :=
    ⟨_, fun _ _ => rfl⟩
  have h0 : Published3.IsTurnedBy γ v (F 0) k :=
    ⟨φ, hφ, hφp, fun t => ⟨h t, 1, 0, one_pos, by
      simp [hF, normalQuarter, cross_eq_crossProduct]⟩⟩
  have h1 : Published3.IsTurnedBy γ v (F 1) k := by
    refine isTurnedBy_of_homotopy hγ hγp hv hvp ?_ (fun u t => ?_) h (fun u t => ?_) 0 1 h0
    · have hq : Continuous fun t => normalQuarter (deriv γ t) (v t) :=
        (hγ.norm.inv₀ fun t => norm_ne_zero_iff.2 ((h t).ne_zero 0)).smul
          (continuous_cross.comp (hγ.prodMk hv))
      have hu : Continuous fun p : unitInterval × ℝ => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((((continuous_cos.comp hφ).smul hv).comp continuous_snd).add
        (((continuous_sin.comp hφ).comp continuous_snd).smul
        (((continuous_const.sub hu).smul (hq.comp continuous_snd)).add
          (hu.smul (hw.comp continuous_snd))))).congr fun p => (hF p.1 p.2).symm
    · simp only [hF, hφp, hγp t, hvp t, hwp t, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    · refine (LinearIndependent.pair_iff' ((h t).ne_zero 0)).2 fun a ha => ?_
      refine Canon.turn_ne_smul (b := v t) ?_ (φ t) a ((hF u t).symm.trans ha.symm)
      rw [Canon.triple_add_smul]
      exact convex_Ioi (0 : ℝ) (triple_normalQuarter_pos (h t)) (hpos t) (sub_nonneg.2 u.2.2) u.2.1
        (sub_add_cancel 1 _)
  have h2 : F 1 = fun t => cos (φ t) • v t + sin (φ t) • w t := funext fun t => by simp [hF]
  rwa [← h2]

/-- The angle from one framing to another is a smooth function that gains a whole number of
turns. -/
theorem exists_smooth_angle (hγ : ContDiff ℝ ∞ (deriv γ)) (hγp : Periodic (deriv γ) (2 * π))
    (hv : ContDiff ℝ ∞ v) (hvp : Periodic v (2 * π)) (hw : ContDiff ℝ ∞ w)
    (hwp : Periodic w (2 * π)) (h : ∀ t, LinearIndependent ℝ ![deriv γ t, v t])
    (h' : ∀ t, LinearIndependent ℝ ![deriv γ t, w t]) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ (∀ t, θ (t + 2 * π) = θ t + k * (2 * π)) ∧
      ∀ t, IsAngleAbout (deriv γ t) (v t) (w t) (θ t) := by
  have hx := contDiff_cross hγ hv
  have hpos : ∀ t, 0 < (coord (deriv γ t) (v t) (w t)).re ^ 2 +
      (coord (deriv γ t) (v t) (w t)).im ^ 2 := fun t => by
    rw [sq, sq, ← Complex.normSq_apply]
    exact Complex.normSq_pos.2 (coord_ne_zero (h t) (h' t))
  obtain ⟨θ, k, hθ, hk, hpolar⟩ := Link.AngularForm.exists_polar_angle
    (hw.inner ℝ (contDiff_cross hx hγ))
    ((hw.inner ℝ hx).mul (hγ.norm ℝ fun t => (h t).ne_zero 0))
    (fun t => by simp only [hγp t, hvp t, hwp t]) (fun t => by simp only [hγp t, hvp t, hwp t])
    hpos
  refine ⟨θ, k, hθ, hk, fun t => (isAngleAbout_iff (h t)).2 ⟨_, sqrt_pos.2 (hpos t), ?_⟩⟩
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact (hpolar t).1
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact (hpolar t).2

/-- The number of turns is determined by the framings. -/
theorem isTurnedBy_unique {l : ℤ} (h : Published3.IsTurnedBy γ v w k)
    (h' : Published3.IsTurnedBy γ v w l) : k = l := by
  obtain ⟨θ, hθ, hk, hw⟩ := h
  obtain ⟨φ, hφ, hl, hw'⟩ := h'
  have hm : ∀ t, ∃ m : ℤ, θ t - φ t = 2 * π * m := fun t => by
    obtain ⟨ρ, hρ, hz⟩ := (isAngleAbout_iff (hw t).1).1 (hw t)
    obtain ⟨σ, hσ, hz'⟩ := (isAngleAbout_iff (hw t).1).1 (hw' t)
    have e := hz.symm.trans hz'
    have hn := congrArg norm e
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_of_nonneg hρ.le, Complex.norm_of_nonneg hσ.le, mul_one, mul_one] at hn
    rw [hn] at e
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hσ.ne') e)
    refine ⟨m, ?_⟩
    have h1 : (((θ t - φ t : ℝ) : ℂ) - (2 * π * m : ℝ)) * Complex.I = 0 := by
      push_cast
      linear_combination hm
    have h2 := (mul_eq_zero.1 h1).resolve_right Complex.I_ne_zero
    exact_mod_cast sub_eq_zero.1 h2
  have h := GaussLinking.eq_of_continuous_of_forall_exists_int (hθ.sub hφ) two_pi_pos hm
    (0 + 2 * π) 0
  simp only [Pi.sub_apply, hk, hl] at h
  have h' : ((k : ℝ) - l) * (2 * π) = 0 := by linear_combination h
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right two_pi_pos.ne')

/-! ### Curves of period one -/

/-- The quarter turn about an axis depends on its direction alone. -/
theorem inv_norm_smul_cross_smul {a : ℝ} (ha : 0 < a) :
    ‖a • T‖⁻¹ • cross (a • T) x = normalQuarter T x := by
  have h : cross (a • T) x = a • cross T x := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [normalQuarter, h, norm_smul, Real.norm_of_nonneg ha.le, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

/-- A function of period one has period `2π` after the change of parameter. -/
theorem periodic_comp {Y : Type*} {f : ℝ → Y} (hf : Periodic f 1) :
    Periodic (fun t => f ((2 * π)⁻¹ * t)) (2 * π) := fun t => by
  simp only [mul_add, inv_mul_cancel₀ two_pi_pos.ne', hf _]

/-- The velocity after the change of parameter has period `2π`. -/
theorem periodic_deriv_comp (hγp : Periodic γ 1) :
    Periodic (deriv fun t => γ ((2 * π)⁻¹ * t)) (2 * π) := fun t => by
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · t) (funext (periodic_comp hγp))

/-- A framing of a curve of period one is nowhere tangent to it after the change of parameter. -/
theorem linearIndependent_comp (hreg : ∀ t, deriv γ t ≠ 0) (hv : Canon.IsFraming γ v) (t : ℝ) :
    LinearIndependent ℝ ![deriv (fun t => γ ((2 * π)⁻¹ * t)) t, v ((2 * π)⁻¹ * t)] := by
  have hp : (2 * π)⁻¹ ≠ 0 := by positivity
  rw [deriv_comp_mul_left]
  refine (LinearIndependent.pair_iff' (smul_ne_zero hp (hreg _))).2 fun a ha => ?_
  exact hv.ne_smul_deriv _ (a * (2 * π)⁻¹) (by rw [← ha, smul_smul])

variable (hγ : ContDiff ℝ ∞ γ) (hγp : Periodic γ 1) (hreg : ∀ t, deriv γ t ≠ 0)

include hγ hγp hreg

/-- **Turned fields turn.**  A framing `v` of a closed curve, turned by an angle that gains `k` full
turns in a period, makes `k` full turns around `v`. -/
theorem isTurnedBy (hv : Canon.IsFraming γ v) (h : Canon.IsTurnedBy γ v k W) :
    Published3.IsTurnedBy (fun t => γ ((2 * π)⁻¹ * t)) (fun t => v ((2 * π)⁻¹ * t))
      (fun t => W ((2 * π)⁻¹ * t)) k := by
  obtain ⟨φ, v', hφ, hφp, hv', hv'p, hpos, rfl⟩ := h
  have hs : ContDiff ℝ ∞ fun t : ℝ => (2 * π)⁻¹ * t := contDiff_const.mul contDiff_id
  refine isTurnedBy_of_frame (φ := fun t => φ ((2 * π)⁻¹ * t))
    (w := fun t => v' ((2 * π)⁻¹ * t)) (contDiff_infty_iff_deriv.1 (hγ.comp hs)).2.continuous
    (periodic_deriv_comp hγp) (hv.smooth.comp hs).continuous (periodic_comp hv.periodic)
    (linearIndependent_comp hreg hv) (hφ.comp hs).continuous (fun t => ?_)
    (hv'.comp hs).continuous (periodic_comp hv'p) fun t => ?_
  · simp only [mul_add, inv_mul_cancel₀ two_pi_pos.ne', hφp]
  · have hp : 0 < (2 * π)⁻¹ := by positivity
    have := mul_pos hp (hpos ((2 * π)⁻¹ * t))
    rw [deriv_comp_mul_left]
    simp only [Canon.GaussIntegral.triple_def, PiLp.smul_apply, smul_eq_mul] at this ⊢
    linarith

/-- **The two counts of turns agree.**  A framing `w` of a closed curve makes `k` full turns around
the framing `v` exactly when `w` can be deformed through framings to `v` turned by an angle that
gains `k` full turns in a period. -/
theorem isTurnedBy_iff (hv : Canon.IsFraming γ v) (hw : Canon.IsFraming γ w) :
    Published3.IsTurnedBy (fun t => γ ((2 * π)⁻¹ * t)) (fun t => v ((2 * π)⁻¹ * t))
      (fun t => w ((2 * π)⁻¹ * t)) k ↔
      ∃ W, Canon.IsTurnedBy γ v k W ∧ Canon.AreFramingsHomotopic γ W w := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => (2 * π)⁻¹ * t := contDiff_const.mul contDiff_id
  have hd : ContDiff ℝ ∞ (deriv fun t => γ ((2 * π)⁻¹ * t)) :=
    (contDiff_infty_iff_deriv.1 (hγ.comp hs)).2
  constructor
  · intro h
    obtain ⟨θ, l, hθ, hl, hvw⟩ := exists_smooth_angle (v := fun t => v ((2 * π)⁻¹ * t))
      (w := fun t => w ((2 * π)⁻¹ * t)) hd (periodic_deriv_comp hγp) (hv.smooth.comp hs)
      (periodic_comp hv.periodic) (hw.smooth.comp hs) (periodic_comp hw.periodic)
      (linearIndependent_comp hreg hv) (linearIndependent_comp hreg hw)
    obtain rfl : l = k := isTurnedBy_unique ⟨θ, hθ.continuous, hl, hvw⟩ h
    have hli : ∀ t, LinearIndependent ℝ ![deriv γ t, v t] := fun t =>
      (LinearIndependent.pair_iff' (hreg t)).2 fun a ha => hv.ne_smul_deriv t a ha.symm
    have hd' : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
    have hdp : Periodic (deriv γ) 1 := fun t => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · t) (funext hγp)
    have hφ : ContDiff ℝ ∞ fun t => θ (2 * π * t) := hθ.comp (contDiff_const.mul contDiff_id)
    have hφp : ∀ t, θ (2 * π * (t + 1)) = θ (2 * π * t) + l * (2 * π) := fun t => by
      rw [mul_add, mul_one, hl]
    have hq : ContDiff ℝ ∞ fun t => normalQuarter (deriv γ t) (v t) :=
      ((hd'.norm ℝ hreg).inv fun t => norm_ne_zero_iff.2 (hreg t)).smul
        (contDiff_cross hd' hv.smooth)
    have hqp : Periodic (fun t => normalQuarter (deriv γ t) (v t)) 1 := fun t => by
      simp only [hdp t, hv.periodic t]
    have hpos := fun t => triple_normalQuarter_pos (hli t)
    have hW : Canon.IsTurnedBy γ v l fun t => cos (θ (2 * π * t)) • v t +
        sin (θ (2 * π * t)) • normalQuarter (deriv γ t) (v t) :=
      ⟨_, _, hφ, hφp, hq, hqp, hpos, rfl⟩
    refine ⟨_, hW, Canon.areFramingsHomotopic_of_segment ⟨(hφ.cos.smul hv.smooth).add
      (hφ.sin.smul hq), fun t => ?_, fun t c => Canon.turn_ne_smul (hpos t) _ c⟩ hw
      fun s hs t c he => ?_⟩
    · simp only [hφp, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, hdp t, hv.periodic t]
    · have ht := hvw (2 * π * t)
      simp only [deriv_comp_mul_left, inv_mul_cancel_left₀ two_pi_pos.ne'] at ht
      obtain ⟨-, r, b, hr, e⟩ := ht
      have hr' : 0 < 1 - s + s * r := by
        rcases hs.1.eq_or_lt with rfl | h0
        · simp
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h0 hr)
      rw [← cross_eq_crossProduct, inv_norm_smul_cross_smul (by positivity)] at e
      rw [e] at he
      refine Canon.turn_ne_smul (hpos t) (θ (2 * π * t))
        ((1 - s + s * r)⁻¹ * (c - s * b * (2 * π)⁻¹)) ?_
      rw [mul_smul, eq_inv_smul_iff₀ hr'.ne', sub_smul, ← he]
      module
  · rintro ⟨W, hW, F, hF, hf, rfl, rfl⟩
    exact isTurnedBy_of_homotopy (F := fun u t => F u ((2 * π)⁻¹ * t)) hd.continuous
      (periodic_deriv_comp hγp) (hv.smooth.comp hs).continuous (periodic_comp hv.periodic)
      (hF.comp (contDiff_fst.prodMk (hs.comp contDiff_snd))).continuous
      (fun u => periodic_comp (hf u).periodic) (linearIndependent_comp hreg hv)
      (fun u => linearIndependent_comp hreg (hf u)) 0 1 (isTurnedBy hγ hγp hreg hv hW)

end Published3.Links.RelativeTurns
