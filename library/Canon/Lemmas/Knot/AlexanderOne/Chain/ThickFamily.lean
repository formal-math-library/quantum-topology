/-
Thick families of framed curves and their perturbations.
-/
import Canon.Lemmas.Knot.AlexanderOne.FramedCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Thick families of framed curves

A thick family is a smooth family of closed curves `Γ s` of `ℝ³` with fields `W s`, constant in
`s` outside the unit interval, such that every offset `Γ s + a • W s` with `|a| ≤ 1` is immersed
and transverse to `W s`.  A deformation of framed curves gives, for every small factor of the
field, a thick family that ends at a round circle around a prescribed axis.  Read in a time `c`
by `moveTime` and shifted by a small perturbation where that time moves, it is a movie whose
offsets are still immersed and transverse to the field.

## Main definitions

* `Knot.AlexanderOne.Chain.IsThickFamily`
* `Knot.AlexanderOne.Chain.moveTime`, `Knot.AlexanderOne.Chain.moveWeight`
* `Knot.AlexanderOne.Chain.movieCurve`, `Knot.AlexanderOne.Chain.branch`,
  `Knot.AlexanderOne.Chain.movingBranch`

## Main results

* `Knot.AlexanderOne.Chain.eventually_exists_thickFamily`
* `Knot.AlexanderOne.Chain.eventually_cross_branch_ne_zero`
-/

open scoped ContDiff InnerProductSpace Topology
open Set Real Function Filter

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- The cross product is additive in its first factor. -/
theorem cross_add_left (x y z : EuclideanSpace ℝ (Fin 3)) :
    cross (x + y) z = cross x z + cross y z := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The cross product is homogeneous in both factors. -/
theorem cross_smul_smul (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    cross (a • x) (b • y) = (a * b) • cross x y := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The velocity of a slice of a smooth family. -/
theorem hasDerivAt_slice {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (h : ContDiff ℝ ∞ (uncurry Γ))
    (s t : ℝ) : HasDerivAt (Γ s) (fderiv ℝ (uncurry Γ) (s, t) (0, 1)) t :=
  (h.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (s, u)) t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

/-- The velocities of a smooth family depend smoothly on both parameters. -/
theorem contDiff_deriv_slice {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : ContDiff ℝ ∞ (uncurry Γ)) : ContDiff ℝ ∞ (uncurry fun s t => deriv (Γ s) t) := by
  have e : (uncurry fun s t => deriv (Γ s) t) = fun p : ℝ × ℝ => fderiv ℝ (uncurry Γ) p (0, 1) :=
    funext fun p => (hasDerivAt_slice h p.1 p.2).deriv
  rw [e]
  exact (h.fderiv_right le_rfl).clm_apply contDiff_const

/-- The velocity of a closed curve is periodic. -/
theorem periodic_deriv {f : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ} (h : Periodic f T) :
    Periodic (deriv f) T := fun t => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun g => deriv g t) (funext h)

/-- A smooth family of closed curves with fields, constant outside the unit interval, whose
offsets `Γ s + a • W s`, `|a| ≤ 1`, are immersed and transverse to the field. -/
structure IsThickFamily (Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The curves depend smoothly on both parameters. -/
  contDiff_curve : ContDiff ℝ ∞ (uncurry Γ)
  /-- The fields depend smoothly on both parameters. -/
  contDiff_field : ContDiff ℝ ∞ (uncurry W)
  /-- The curves are closed. -/
  periodic_curve : ∀ s, Periodic (Γ s) (2 * π)
  /-- The fields are periodic. -/
  periodic_field : ∀ s, Periodic (W s) (2 * π)
  /-- The family is constant before time zero. -/
  eq_zero_of_le : ∀ s ≤ 0, Γ s = Γ 0 ∧ W s = W 0
  /-- The family is constant after time one. -/
  eq_one_of_ge : ∀ s, 1 ≤ s → Γ s = Γ 1 ∧ W s = W 1
  /-- The offsets are immersed and transverse to the field. -/
  cross_ne_zero : ∀ s t a : ℝ, |a| ≤ 1 →
    cross (deriv (Γ s) t + a • deriv (W s) t) (W s t) ≠ 0

/-- On a closed bounded set, a nowhere vanishing continuous map stays away from zero when a small
multiple of another continuous map is added. -/
theorem eventually_forall_add_smul_ne_zero {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f g : X → EuclideanSpace ℝ (Fin 3)} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) (h0 : ∀ x ∈ K, f x ≠ 0) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ a ∈ Icc (-1 : ℝ) 1, f x + (e * a) • g x ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
  have hδ : 0 < ‖f x₀‖ := norm_pos_iff.2 (h0 x₀ hx₀)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀)
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), |e| * M < ‖f x₀‖ := by
    have : Tendsto (fun e : ℝ => |e| * M) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mul_const M)
    exact this.eventually_lt_const hδ
  filter_upwards [hev] with e he x hx a ha h
  have h1 : ‖f x‖ = ‖(e * a) • g x‖ := by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg]
  have h2 : ‖(e * a) • g x‖ ≤ |e| * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |e| * |a| * ‖g x‖ ≤ |e| * 1 * M := by
          gcongr
          · exact abs_le.2 ha
          · exact hM x hx
      _ = |e| * M := by ring
  have h3 : ‖f x₀‖ ≤ ‖f x‖ := hmin hx
  linarith

/-- Real numbers are represented modulo `2π` in one period. -/
theorem exists_mem_Icc_of_periodic (t : ℝ) :
    ∃ t' ∈ Icc (0 : ℝ) (2 * π), ∀ (g : ℝ → EuclideanSpace ℝ (Fin 3)),
      Periodic g (2 * π) → g t' = g t := by
  obtain ⟨t', ht', k, hk⟩ : ∃ t' ∈ Icc (0 : ℝ) (2 * π), ∃ k : ℤ, t = t' + k * (2 * π) := by
    refine ⟨toIcoMod (by positivity : (0 : ℝ) < 2 * π) 0 t,
      Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico (by positivity : (0 : ℝ) < 2 * π) 0 t),
      toIcoDiv (by positivity : (0 : ℝ) < 2 * π) 0 t, ?_⟩
    simp [← zsmul_eq_mul]
  exact ⟨t', ht', fun g hg => by rw [hk]; exact (hg.int_mul k t').symm⟩

/-- The horizontal circle of radius one about the axis through `o`. -/
def axisCircle (o : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  o + circleCurve 1 t

/-- **Thick families.** A deformation of framed curves between a curve and the round circle with
the vertical field gives, for every small factor of the field, thick families from that curve to
the circle about any axis. -/
theorem eventually_exists_thickFamily {b ν : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFramedHomotopic (circleCurve 1) (fun _ => vert) b ν) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ o, ∃ Γ W, IsThickFamily Γ W ∧
      Γ 0 = b ∧ W 0 = ε • ν ∧ Γ 1 = axisCircle o ∧ W 1 = fun _ => vert := by
  obtain ⟨Γ, W, hF, h0, h1⟩ := h.symm
  have hd : Continuous fun p : ℝ × ℝ => deriv (Γ p.1) p.2 :=
    (contDiff_deriv_slice hF.contDiff_curve).continuous
  have hdW : Continuous fun p : ℝ × ℝ => deriv (W p.1) p.2 :=
    (contDiff_deriv_slice hF.contDiff_field).continuous
  have hWc : Continuous fun p : ℝ × ℝ => W p.1 p.2 := hF.contDiff_field.continuous
  have hcr : ∀ {f g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, Continuous f → Continuous g →
      Continuous fun p => cross (f p) (g p) := fun hf hg =>
    (contDiff_cross (m := 0) (contDiff_zero.2 hf) (contDiff_zero.2 hg)).continuous
  have key := eventually_forall_add_smul_ne_zero
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)))
    (hcr hd hWc).continuousOn (hcr hdW hWc).continuousOn (fun p _ => hF.cross_ne_zero p.1 p.2)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds key] with ε hε hsmall o
  set ρ : ℝ → ℝ := fun s => smoothTransition (2 * s - 1)
  set k : ℝ → ℝ := fun s => (1 - ρ s) * ε + ρ s
  set G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s t => Γ (2 * s) t + ρ s • o
  set H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s t => k s • W (2 * s) t
  have hρ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ p.1 :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hk : ContDiff ℝ ∞ fun p : ℝ × ℝ => k p.1 :=
    ((contDiff_const.sub hρ).mul contDiff_const).add hρ
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (2 * p.1, p.2) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hkpos : ∀ s, 0 < k s := fun s => by
    have ha := smoothTransition.nonneg (2 * s - 1)
    have hb := smoothTransition.le_one (2 * s - 1)
    show 0 < (1 - ρ s) * ε + ρ s
    rcases hb.eq_or_lt with e | e
    · simp [ρ, e]
    · have : 0 < (1 - ρ s) * ε := mul_pos (sub_pos.2 e) hε
      linarith
  have hlo : ∀ s ≤ 0, G s = b ∧ H s = ε • ν := fun s hs => by
    obtain ⟨e1, e2⟩ := h0 (2 * s) (by linarith)
    have : ρ s = 0 := smoothTransition.zero_of_nonpos (by linarith)
    constructor <;> funext t <;> simp [G, H, k, this, e1, e2]
  have hhi : ∀ s, 1 ≤ s → G s = axisCircle o ∧ H s = fun _ => vert := fun s hs => by
    obtain ⟨e1, e2⟩ := h1 (2 * s) (by linarith)
    have : ρ s = 1 := smoothTransition.one_of_one_le (by linarith)
    constructor <;> funext t <;> simp [G, H, k, this, e1, e2, axisCircle, add_comm]
  refine ⟨G, H, ⟨(hF.contDiff_curve.comp h2).add (hρ.smul contDiff_const),
    hk.smul (hF.contDiff_field.comp h2), fun s t => ?_, fun s t => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s t a ha => ?_⟩, (hlo 0 le_rfl).1, (hlo 0 le_rfl).2, (hhi 1 le_rfl).1,
    (hhi 1 le_rfl).2⟩
  · simp [G, hF.periodic_curve (2 * s) t]
  · simp [H, hF.periodic_field (2 * s) t]
  · exact ⟨(hlo s hs).1.trans (hlo 0 le_rfl).1.symm, (hlo s hs).2.trans (hlo 0 le_rfl).2.symm⟩
  · exact ⟨(hhi s hs).1.trans (hhi 1 le_rfl).1.symm, (hhi s hs).2.trans (hhi 1 le_rfl).2.symm⟩
  · have hG' : deriv (G s) t = deriv (Γ (2 * s)) t := deriv_add_const _
    have hH' : deriv (H s) t = k s • deriv (W (2 * s)) t := by
      have hd := (hasDerivAt_slice hF.contDiff_field (2 * s) t).const_smul (k s)
      rw [(hasDerivAt_slice hF.contDiff_field (2 * s) t).deriv]
      exact hd.deriv
    rw [hG', hH', cross_add_left, smul_smul]
    show cross _ (k s • W (2 * s) t) + cross _ (k s • W (2 * s) t) ≠ 0
    rw [show cross (deriv (Γ (2 * s)) t) (k s • W (2 * s) t) =
        k s • cross (deriv (Γ (2 * s)) t) (W (2 * s) t) by
      simpa using cross_smul_smul 1 (k s) (deriv (Γ (2 * s)) t) (W (2 * s) t),
      cross_smul_smul, show a * k s * k s = k s * (k s * a) by ring, mul_smul, ← smul_add]
    refine smul_ne_zero (hkpos s).ne' ?_
    rcases le_total (2 * s) 1 with hs | hs
    · have hρ0 : ρ s = 0 := smoothTransition.zero_of_nonpos (by linarith)
      obtain ⟨t', ht', hper⟩ := exists_mem_Icc_of_periodic t
      have hp1 := hper _ (periodic_deriv (hF.periodic_curve (max (2 * s) 0)))
      have hp2 := hper _ (periodic_deriv (hF.periodic_field (max (2 * s) 0)))
      have hp3 := hper _ (hF.periodic_field (max (2 * s) 0))
      have he : Γ (2 * s) = Γ (max (2 * s) 0) ∧ W (2 * s) = W (max (2 * s) 0) := by
        rcases le_total (2 * s) 0 with h' | h'
        · rw [max_eq_right h', (h0 _ h').1, (h0 _ h').2, (h0 0 le_rfl).1, (h0 0 le_rfl).2]
          exact ⟨rfl, rfl⟩
        · rw [max_eq_left h']; exact ⟨rfl, rfl⟩
      rw [he.1, he.2, show k s = ε by simp [k, hρ0]]
      have := hsmall (max (2 * s) 0, t') ⟨⟨le_max_right _ _, max_le hs zero_le_one⟩, ht'⟩ a
        (abs_le.1 ha)
      simpa only [hp1, hp2, hp3] using this
    · obtain ⟨e1, e2⟩ := h1 (2 * s) hs
      rw [e1, e2]
      have h00 : cross (0 : EuclideanSpace ℝ (Fin 3)) vert = 0 := by
        ext i
        fin_cases i <;> simp [cross]
      simpa [h00] using cross_deriv_circleCurve_ne_zero one_pos one_ne_zero t

/-! ### Movies -/

/-- The parameter of a family at the time `c`: zero from `-1/8` on, one up to `-3/8`. -/
def moveTime (c : ℝ) : ℝ := smoothTransition (-1 / 2 - 4 * c)

/-- The weight of the perturbation at the time `c`: positive exactly between `-3/8` and
`-1/8`. -/
def moveWeight (c : ℝ) : ℝ := expNegInvGlue (c + 3 / 8) * expNegInvGlue (-1 / 8 - c)

/-- The parameter of a family depends smoothly on time. -/
theorem contDiff_moveTime : ContDiff ℝ ∞ moveTime :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- The family has not moved after `-1/8`. -/
theorem moveTime_of_ge {c : ℝ} (h : -1 / 8 ≤ c) : moveTime c = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The family has ended before `-3/8`. -/
theorem moveTime_of_le {c : ℝ} (h : c ≤ -3 / 8) : moveTime c = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The weight depends smoothly on time. -/
theorem contDiff_moveWeight : ContDiff ℝ ∞ moveWeight :=
  (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The weight vanishes after `-1/8`. -/
theorem moveWeight_of_ge {c : ℝ} (h : -1 / 8 ≤ c) : moveWeight c = 0 := by
  simp [moveWeight, expNegInvGlue.zero_of_nonpos (show -1 / 8 - c ≤ 0 by linarith)]

/-- The weight vanishes before `-3/8`. -/
theorem moveWeight_of_le {c : ℝ} (h : c ≤ -3 / 8) : moveWeight c = 0 := by
  simp [moveWeight, expNegInvGlue.zero_of_nonpos (show c + 3 / 8 ≤ 0 by linarith)]

/-- The weight is positive while the family moves. -/
theorem moveWeight_pos {c : ℝ} (h : c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8)) : 0 < moveWeight c :=
  mul_pos (expNegInvGlue.pos_of_pos (by linarith [h.1]))
    (expNegInvGlue.pos_of_pos (by linarith [h.2]))

/-- The curves of a movie: the family at the parameter of time `c`, moved by `τ` in the three
directions constant, cosine and sine of the angle. -/
def movieCurve (Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (τ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Γ (moveTime c) t + moveWeight c • (τ 0 + cos t • τ 1 + sin t • τ 2)

/-- The branch with offset `a`: the movie moved `a` times along its field. -/
def branch (Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (τ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (a c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  movieCurve Γ τ c t + a • W (moveTime c) t

/-- The branch with an offset that depends on the time. -/
def movingBranch (Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (τ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (a : ℝ → ℝ) (c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  branch Γ W τ (a c) c t

variable {Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {τ : Fin 3 → EuclideanSpace ℝ (Fin 3)}
  {a c : ℝ}

/-- Branches are smooth in time and angle. -/
theorem contDiff_branch (hΓ : ContDiff ℝ ∞ (uncurry Γ)) (hW : ContDiff ℝ ∞ (uncurry W)) :
    ContDiff ℝ ∞ (uncurry (branch Γ W τ a)) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (moveTime p.1, p.2) :=
    (contDiff_moveTime.comp contDiff_fst).prodMk contDiff_snd
  exact ((hΓ.comp hs).add ((contDiff_moveWeight.comp contDiff_fst).smul
    ((contDiff_const.add ((contDiff_cos.comp contDiff_snd).smul contDiff_const)).add
      ((contDiff_sin.comp contDiff_snd).smul contDiff_const)))).add
    ((hW.comp hs).const_smul a)

/-- Branches with a smooth offset are smooth in time and angle. -/
theorem contDiff_movingBranch (hΓ : ContDiff ℝ ∞ (uncurry Γ)) (hW : ContDiff ℝ ∞ (uncurry W))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (uncurry (movingBranch Γ W τ f)) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (moveTime p.1, p.2) :=
    (contDiff_moveTime.comp contDiff_fst).prodMk contDiff_snd
  exact ((hΓ.comp hs).add ((contDiff_moveWeight.comp contDiff_fst).smul
    ((contDiff_const.add ((contDiff_cos.comp contDiff_snd).smul contDiff_const)).add
      ((contDiff_sin.comp contDiff_snd).smul contDiff_const)))).add
    ((hf.comp contDiff_fst).smul (hW.comp hs))

/-- Branches are closed curves at every time. -/
theorem periodic_branch (h : IsThickFamily Γ W) (a c : ℝ) :
    Periodic (branch Γ W τ a c) (2 * π) := fun t => by
  simp only [branch, movieCurve, h.periodic_curve (moveTime c) t, h.periodic_field (moveTime c) t,
    cos_add_two_pi, sin_add_two_pi]

/-- After `-1/8` a branch is the offset of the first curve. -/
theorem branch_of_ge (hc : -1 / 8 ≤ c) (t : ℝ) :
    branch Γ W τ a c t = Γ 0 t + a • W 0 t := by
  simp [branch, movieCurve, moveTime_of_ge hc, moveWeight_of_ge hc]

/-- Before `-3/8` a branch is the offset of the last curve. -/
theorem branch_of_le (hc : c ≤ -3 / 8) (t : ℝ) :
    branch Γ W τ a c t = Γ 1 t + a • W 1 t := by
  simp [branch, movieCurve, moveTime_of_le hc, moveWeight_of_le hc]

/-- The velocity of a branch in the angle. -/
theorem deriv_branch (h : IsThickFamily Γ W) (t : ℝ) :
    deriv (branch Γ W τ a c) t = deriv (Γ (moveTime c)) t +
      moveWeight c • ((-sin t) • τ 1 + cos t • τ 2) + a • deriv (W (moveTime c)) t := by
  have hd := ((hasDerivAt_slice h.contDiff_curve (moveTime c) t).add
    (((((hasDerivAt_cos t).smul_const (τ 1)).const_add (τ 0)).add
      ((hasDerivAt_sin t).smul_const (τ 2))).const_smul (moveWeight c))).add
    ((hasDerivAt_slice h.contDiff_field (moveTime c) t).const_smul a)
  rw [show branch Γ W τ a c = _ from rfl]
  erw [hd.deriv]
  rw [(hasDerivAt_slice h.contDiff_curve _ _).deriv, (hasDerivAt_slice h.contDiff_field _ _).deriv]

/-- **Small perturbations keep a movie thick.** -/
theorem eventually_cross_branch_ne_zero (h : IsThickFamily Γ W) :
    ∀ᶠ τ in 𝓝 (0 : Fin 3 → EuclideanSpace ℝ (Fin 3)), ∀ c t a : ℝ, |a| ≤ 1 →
      cross (deriv (branch Γ W τ a c) t) (W (moveTime c) t) ≠ 0 := by
  set F : (Fin 3 → EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 3) := fun q =>
    cross (deriv (Γ (moveTime q.2.1)) q.2.2.1 +
      moveWeight q.2.1 • ((-sin q.2.2.1) • q.1 1 + cos q.2.2.1 • q.1 2) +
      q.2.2.2 • deriv (W (moveTime q.2.1)) q.2.2.1) (W (moveTime q.2.1) q.2.2.1) with hF
  have hFc : Continuous F := by
    have hs : Continuous fun q : (Fin 3 → EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ × ℝ) =>
        (moveTime q.2.1, q.2.2.1) :=
      ((contDiff_moveTime.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have h1 : Continuous fun q : (Fin 3 → EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ × ℝ) =>
        deriv (Γ (moveTime q.2.1)) q.2.2.1 :=
      (contDiff_deriv_slice h.contDiff_curve).continuous.comp hs
    have h2 : Continuous fun q : (Fin 3 → EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ × ℝ) =>
        deriv (W (moveTime q.2.1)) q.2.2.1 :=
      (contDiff_deriv_slice h.contDiff_field).continuous.comp hs
    have h3 : Continuous fun q : (Fin 3 → EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ × ℝ) =>
        W (moveTime q.2.1) q.2.2.1 :=
      h.contDiff_field.continuous.comp hs
    have h4 : Continuous fun q : (Fin 3 → EuclideanSpace ℝ (Fin 3)) × (ℝ × ℝ × ℝ) =>
        deriv (Γ (moveTime q.2.1)) q.2.2.1 +
        moveWeight q.2.1 • ((-sin q.2.2.1) • q.1 1 + cos q.2.2.1 • q.1 2) +
        q.2.2.2 • deriv (W (moveTime q.2.1)) q.2.2.1 := by
      refine (h1.add ((contDiff_moveWeight.continuous.comp ?_).fun_smul ?_)).add
        (Continuous.fun_smul ?_ h2) <;> fun_prop
    exact (contDiff_cross (m := 0) (contDiff_zero.2 h4) (contDiff_zero.2 h3)).continuous
  have hK : IsCompact (Icc (-1 : ℝ) 0 ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hev : ∀ p ∈ Icc (-1 : ℝ) 0 ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (-1 : ℝ) 1),
      ∀ᶠ q in 𝓝 ((0 : Fin 3 → EuclideanSpace ℝ (Fin 3)), p), F q ≠ 0 := fun p hp =>
    hFc.continuousAt.eventually_ne (by
      simpa [hF] using h.cross_ne_zero (moveTime p.1) p.2.1 p.2.2 (abs_le.2 hp.2.2))
  filter_upwards [hK.eventually_forall_of_forall_eventually (P := fun τ p => F (τ, p) ≠ 0) hev]
    with τ hτ c t a ha
  obtain ⟨t', ht', hper⟩ := exists_mem_Icc_of_periodic t
  have key : cross (deriv (branch Γ W τ a c) t') (W (moveTime c) t') ≠ 0 := by
    rcases le_or_gt 0 c with hc | hc
    · have := h.cross_ne_zero 0 t' a ha
      rw [deriv_branch h]
      simpa [moveTime_of_ge (show -1 / 8 ≤ c by linarith),
        moveWeight_of_ge (show -1 / 8 ≤ c by linarith)] using this
    · rcases le_or_gt c (-1) with hc1 | hc1
      · have := h.cross_ne_zero 1 t' a ha
        rw [deriv_branch h]
        simpa [moveTime_of_le (show c ≤ -3 / 8 by linarith),
          moveWeight_of_le (show c ≤ -3 / 8 by linarith)] using this
      · rw [deriv_branch h]
        exact hτ (c, t', a) ⟨⟨hc1.le, hc.le⟩, ht', abs_le.1 ha⟩
  rwa [hper _ (periodic_deriv (periodic_branch h a c)), hper _ (h.periodic_field _)] at key

end Knot.AlexanderOne.Chain
