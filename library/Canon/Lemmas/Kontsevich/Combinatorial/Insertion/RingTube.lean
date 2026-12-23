/-
A small tilted ring round a descending strand of a link is a meridian of it.
-/
import Canon.Lemmas.Braid.ClosedBraidTube
import Canon.Lemmas.Knot.DiscCircle
import Canon.Lemmas.Manifold3.SlamDunk.HasMeridian
import Canon.Lemmas.Kontsevich.Link.Picture

/-!
# A tilted ring round a descending strand

Let the curve `γ` descend at the parameter `0`.  The ring `θ ↦ γ (-a sin θ) +
(a cos θ + a², -a sin θ, 0)` has one highest and one lowest point, both to the right of the
strand, and crosses it twice in the projection to the plane of `x` and `z`.  It is the circle of
radius `a` in a disc through `γ 0` of a tube of the link that turns positively, so it is a
meridian of the component.

## Main definitions

* `Kontsevich.Insertion.ringPoint`: the ring.

## Main results

* `Kontsevich.Insertion.exists_hasMeridian_ringPoint`: for arbitrarily small `a` the ring is a
  meridian.
-/

open scoped Manifold ContDiff
open Knot

noncomputable section

namespace Kontsevich.Insertion

/-- The point at the angle `θ` of the tilted ring of size `a` round the curve `γ` at its
parameter `0`. -/
def ringPoint (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (a θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  γ (-(a * Real.sin θ)) + !₂[a * Real.cos θ + a ^ 2, -(a * Real.sin θ), 0]

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}

/-- The standard disc bundle of a curve turns positively. -/
theorem det_fderiv_discMap_pos (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (h0 : deriv γ t ≠ 0)
    (hv : ∀ r : ℝ, v ≠ r • deriv γ t) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
      fderiv ℝ (NormalFrame.discMap γ v) (t, 0) (Manifold3.realComplexBasis i) := by
  set w := NormalFrame.crossRight v (deriv γ t) with hw
  have hne : w ≠ 0 := fun h => one_ne_zero
    (NormalFrame.eq_zero_of_combination_eq_zero h0 hv (α := 0) (x := 0) (y := 1)
      (by simp [← hw, h])).2.2
  have hco : ∀ i, w i = crossProduct (fun i => deriv γ t i) (fun i => v i) i := fun i => rfl
  have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    by_contra h
    have h0 := sq_nonneg (w 0)
    have h1 := sq_nonneg (w 1)
    have h2 := sq_nonneg (w 2)
    refine hne (PiLp.ext fun i => ?_)
    fin_cases i <;> simp <;> exact sq_eq_zero_iff.1 (by linarith)
  refine hpos.trans_eq ?_
  rw [(NormalFrame.hasFDerivAt_discMap_zero hγ v t).fderiv, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, ← hw]
  rw [hco 0, hco 1, hco 2, cross_apply]
  simp
  ring

/-- The frame of the standard disc bundle of a curve at a parameter. -/
def frameAt (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv γ t) +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight v +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
      (NormalFrame.crossRight v (deriv γ t))

/-- The frame moves smoothly along a smooth curve. -/
theorem contDiff_frameAt (hγ : ContDiff ℝ ∞ γ) (q : ℝ × ℂ) :
    ContDiff ℝ ∞ fun t => frameAt γ v t q := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have e : (fun t => frameAt γ v t q) = fun t => q.1 • deriv γ t + q.2.re • v +
      q.2.im • NormalFrame.crossRight v (deriv γ t) := funext fun t => by simp [frameAt]
  rw [e]
  have hc : ContDiff ℝ ∞ fun t => NormalFrame.crossRight v (deriv γ t) :=
    (NormalFrame.crossRight v).contDiff.comp hd
  exact ((hd.const_smul q.1).add contDiff_const).add (hc.const_smul q.2.im)

/-- The disc bundle of a curve that drops along it over the imaginary part of the disc and leans
with the two vectors `P`, `Q` of the frame. -/
def tiltedDisc (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) (P Q : ℝ × ℂ)
    (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  γ (p.1 - p.2.im) + (p.2.re + ‖p.2‖ ^ 2) • frameAt γ v p.1 P + p.2.im • frameAt γ v p.1 Q

/-- The tilted disc bundle is smooth. -/
theorem contDiff_tiltedDisc (hγ : ContDiff ℝ ∞ γ) (P Q : ℝ × ℂ) :
    ContDiff ℝ ∞ (tiltedDisc γ v P Q) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re + ‖p.2‖ ^ 2 :=
    (Complex.reCLM.contDiff.comp contDiff_snd).add (contDiff_snd.norm_sq ℝ)
  have hf : ∀ q, ContDiff ℝ ∞ fun p : ℝ × ℂ => frameAt γ v p.1 q := fun q =>
    (contDiff_frameAt hγ q).comp contDiff_fst
  exact ((hγ.comp (contDiff_fst.sub him)).add (hre.smul (hf P))).add (him.smul (hf Q))

/-- How the tilted disc bundle changes the frame. -/
def tiltMap (P Q : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ - Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
      ((1, 0) : ℝ × ℂ) +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight P +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight Q

/-- The velocity of the curve is the first vector of the frame. -/
theorem frameAt_one_zero (t : ℝ) : frameAt γ v t (1, 0) = deriv γ t := by simp [frameAt]

/-- The differential of the tilted disc bundle along the curve. -/
theorem hasFDerivAt_tiltedDisc (hγ : ContDiff ℝ ∞ γ) (P Q : ℝ × ℂ) (t : ℝ) :
    HasFDerivAt (tiltedDisc γ v P Q) ((frameAt γ v t).comp (tiltMap P Q)) (t, 0) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => γ (p.1 - p.2.im))
      ((fderiv ℝ γ t).comp
        (ContinuousLinearMap.fst ℝ ℝ ℂ - Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
      (t, 0) := by
    refine HasFDerivAt.comp ((t, 0) : ℝ × ℂ) (g := γ) (f := fun p : ℝ × ℂ => p.1 - p.2.im) ?_
      (hasFDerivAt_fst.sub him)
    simpa using (hγ.differentiable (by simp) t).hasFDerivAt
  have hre : HasFDerivAt (fun p : ℝ × ℂ => p.2.re + ‖p.2‖ ^ 2)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) := by
    have ha := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℂ))).norm_sq
    refine ((Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).add ha).congr_fderiv
      (ContinuousLinearMap.ext fun p => ?_)
    simp
  have hc : ∀ q, DifferentiableAt ℝ (fun p : ℝ × ℂ => frameAt γ v p.1 q) (t, 0) := fun q =>
    (((contDiff_frameAt hγ q).comp contDiff_fst).differentiable (by simp)).differentiableAt
  refine ((h1.add (hre.smul (hc P).hasFDerivAt)).add (him.smul (hc Q).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun p => ?_)
  have e1 := frameAt_one_zero (γ := γ) (v := v) t
  simp only [tiltMap, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, e1]
  simp [fderiv_eq_smul_deriv]

/-- A curve that descends at `0` has a tilted disc bundle that turns positively there, whose
discs at `0` are horizontal up to a drop along the curve. -/
theorem exists_tiltedDiscMap (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hreg : ∀ t, deriv γ t ≠ 0) (hv : ∀ r t : ℝ, v ≠ r • deriv γ t) (hz : deriv γ 0 2 < 0) :
    ∃ Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Φ ∧
      (∀ t z, Φ (t + 2 * Real.pi, z) = Φ (t, z)) ∧ (∀ t, Φ (t, 0) = γ t) ∧
      (∀ t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ Φ (t, 0)) ∧
      (0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
        fderiv ℝ Φ (0, 0) (Manifold3.realComplexBasis i)) ∧
      ∀ z : ℂ, Φ (0, z) = γ (-z.im) + !₂[z.re + ‖z‖ ^ 2, -z.im, 0] := by
  have hframe : ∀ t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = frameAt γ v t := fun t => by
    obtain ⟨e, he⟩ := NormalFrame.exists_equiv_fderiv_discMap hγ (hreg t) fun r => hv r t
    exact ⟨e, he.trans (NormalFrame.hasFDerivAt_discMap_zero hγ v t).fderiv⟩
  obtain ⟨e₀, he₀⟩ := hframe 0
  obtain ⟨P, hP⟩ : ∃ P, frameAt γ v 0 P = !₂[(1 : ℝ), 0, 0] :=
    ⟨e₀.symm _, by rw [← he₀]; exact e₀.apply_symm_apply _⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, frameAt γ v 0 Q = !₂[(0 : ℝ), -1, 0] :=
    ⟨e₀.symm _, by rw [← he₀]; exact e₀.apply_symm_apply _⟩
  have hval : ∀ p, frameAt γ v 0 (tiltMap P Q p) = (p.1 - p.2.im) • deriv γ 0 +
      p.2.re • !₂[(1 : ℝ), 0, 0] + p.2.im • !₂[(0 : ℝ), -1, 0] := fun p => by
    simp only [tiltMap, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, frameAt_one_zero, hP, hQ]
    rfl
  have hNinj : Function.Injective (tiltMap P Q) := by
    refine (injective_iff_map_eq_zero (tiltMap P Q)).2 fun p hp => ?_
    have key := hval p
    rw [hp, map_zero] at key
    have k0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) key
    have k1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) key
    have k2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) key
    simp at k0 k1 k2
    have e1 : p.1 - p.2.im = 0 := k2.resolve_right hz.ne
    rw [e1] at k0 k1
    simp at k0 k1
    have him : p.2.im = 0 := k1
    exact Prod.ext (by simpa [him] using e1) (Complex.ext k0.symm him)
  refine ⟨tiltedDisc γ v P Q, contDiff_tiltedDisc hγ P Q, fun t z => ?_,
    fun t => by simp [tiltedDisc], fun t => ?_, ?_, fun z => ?_⟩
  · have hd : deriv γ (t + 2 * Real.pi) = deriv γ t := by
      rw [← deriv_comp_add_const, show (fun x => γ (x + 2 * Real.pi)) = γ from funext hper]
    simp only [tiltedDisc, frameAt, hd, show t + 2 * Real.pi - z.im = t - z.im + 2 * Real.pi by ring,
      hper (t - z.im)]
  · obtain ⟨e, he⟩ := hframe t
    refine ⟨((LinearEquiv.ofBijective (tiltMap P Q : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
      ⟨hNinj, LinearMap.surjective_of_injective hNinj⟩).toContinuousLinearEquiv).trans e, ?_⟩
    rw [(hasFDerivAt_tiltedDisc hγ P Q t).fderiv, ← he]
    rfl
  · rw [(hasFDerivAt_tiltedDisc hγ P Q 0).fderiv, Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, ContinuousLinearMap.comp_apply, hval]
    simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two]
    linarith
  · simp only [tiltedDisc, hP, hQ, zero_sub]
    ext i
    fin_cases i <;> simp

/-- **A small tilted ring is a meridian.**  If the component `i` descends at the parameter `0`,
arbitrarily small tilted rings round it are meridians of it. -/
theorem exists_hasMeridian_ringPoint {k : ℕ} (M : Link3 k) (i : Fin k)
    (hz : deriv (M i) 0 2 < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a, 0 < a ∧ a ≤ δ ∧ ∃ L : Link3 (k + 1), Link.HasMeridian M i L ∧
      ∀ θ, L (Fin.last k) θ = ringPoint (M i) a θ := by
  classical
  choose v hv using fun c => NormalFrame.exists_forall_ne_smul_deriv (M.contDiff c)
  obtain ⟨Ψ, hΨ, hΨp, hΨc, hΨi, hΨd, hΨ0⟩ := exists_tiltedDiscMap (M.contDiff i) (M.periodic i)
    (M.deriv_ne_zero i) (hv i) hz
  let Φ : Fin k → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun c =>
    if c = i then Ψ else NormalFrame.discMap (M c) (v c)
  have hall : ∀ c, ContDiff ℝ ∞ (Φ c) ∧ (∀ t z, Φ c (t + 2 * Real.pi, z) = Φ c (t, z)) ∧
      (∀ t, Φ c (t, 0) = M c t) ∧
      (∀ t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ c) (t, 0)) ∧
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun m =>
        fderiv ℝ (Φ c) (0, 0) (Manifold3.realComplexBasis m) := fun c => by
    by_cases hc : c = i
    · subst hc
      simp only [Φ, if_pos]
      exact ⟨hΨ, hΨp, hΨc, hΨi, hΨd⟩
    · simp only [Φ, if_neg hc]
      exact ⟨NormalFrame.contDiff_discMap (M.contDiff c) (v c),
        NormalFrame.discMap_add_two_pi (M.periodic c) (v c),
        NormalFrame.discMap_zero (M c) (v c),
        fun t => NormalFrame.exists_equiv_fderiv_discMap (M.contDiff c) (M.deriv_ne_zero c t)
          fun r => hv c r t,
        det_fderiv_discMap_pos (M.contDiff c) (M.deriv_ne_zero c 0) fun r => hv c r 0⟩
  obtain ⟨ρ, hρ, hρz⟩ : ∃ ρ > 0, ∀ s, |s| ≤ ρ → deriv (M i) s 2 < 0 := by
    have hc : Continuous fun s => deriv (M i) s 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp
        (contDiff_infty_iff_deriv.1 (M.contDiff i)).2.continuous
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_lt_const hz)
    exact ⟨ρ / 2, half_pos hρ, fun s hs => h (by simp; linarith)⟩
  obtain ⟨ε, hε, hεδ, T, hT⟩ := Tube.exists_eq_comp_univBall M Φ (fun c => (hall c).1)
    (fun c => (hall c).2.1) (fun c => (hall c).2.2.1) (fun c => (hall c).2.2.2.1)
    (lt_min hδ hρ)
  set a := ε / √5 with ha
  have h5 : (1 : ℝ) ≤ √5 := by simp
  have ha0 : 0 < a := by positivity
  have haε : a ≤ min δ ρ := le_trans (div_le_self hε.le h5) hεδ
  have hTi : ∀ θ : ℝ, T i (0, Complex.exp (θ * Complex.I) / 2) = ringPoint (M i) a θ := by
    intro θ
    set z := OpenPartialHomeomorph.univBall (0 : ℂ) ε (Complex.exp (θ * Complex.I) / 2) with hzdef
    have hze : z = (a : ℂ) * Complex.exp (θ * Complex.I) := by
      rw [hzdef, univBall_zero_apply hε, norm_div, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_ofNat, show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 2 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num), Complex.real_smul, ha]
      push_cast
      field_simp
    rw [hT, show Φ i = Ψ from if_pos rfl, hΨ0, ← hzdef, hze]
    simp [ringPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, abs_of_pos ha0,
      Complex.norm_exp_ofReal_mul_I]
  have hring : ContDiff ℝ ∞ (ringPoint (M i) a) := by
    refine ((M.contDiff i).comp ?_).add (contDiff_euclidean.2 fun m => ?_)
    · fun_prop
    · fin_cases m <;> simp <;> fun_prop
  have hder : ∀ θ, deriv (ringPoint (M i) a) θ ≠ 0 := by
    intro θ h
    have hs : HasDerivAt (fun θ => -(a * Real.sin θ)) (-(a * Real.cos θ)) θ :=
      ((Real.hasDerivAt_sin θ).const_mul a).neg
    have hγ := (((M.contDiff i).differentiable (by simp) (-(a * Real.sin θ))).hasDerivAt.scomp θ hs)
    have hd := (hring.differentiable (by simp) θ).hasDerivAt
    rw [h] at hd
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ hd
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ hd
    have g2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ hγ
    have g0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ hγ).add
      (((Real.hasDerivAt_cos θ).const_mul a).add_const (a ^ 2))
    have e2 := (g2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp [ringPoint])).unique h2
    have e0 := (g0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp [ringPoint])).unique h0
    simp at e2 e0
    rcases e2 with (e | e) | e2
    · exact ha0.ne' e
    · rw [e] at e0
      simp [ha0.ne'] at e0
      nlinarith [Real.sin_sq_add_cos_sq θ]
    · refine (hρz _ ?_).ne e2
      rw [abs_neg, abs_mul, abs_of_pos ha0]
      exact le_trans (mul_le_of_le_one_right ha0.le (Real.abs_sin_le_one θ))
        (haε.trans (min_le_right _ _))
  have hne : ∀ θ : ℝ, Complex.exp (θ * Complex.I) / 2 ≠ 0 := fun θ =>
    div_ne_zero (Complex.exp_ne_zero _) two_ne_zero
  let L : Link3 (k + 1) := Link.ofContDiff
    (Fin.snoc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) (fun c => M c) (ringPoint (M i) a))
    (fun c => by
      induction c using Fin.lastCases <;> simp [hring, M.contDiff])
    (fun c t => by
      induction c using Fin.lastCases
      · simp [ringPoint]
      · simp [M.periodic _ t])
    (fun c t => by
      induction c using Fin.lastCases <;> simp [hder, M.deriv_ne_zero])
    (fun c c' s t h => by
      induction c using Fin.lastCases with
      | last =>
        induction c' using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, ← hTi] at h
          obtain ⟨-, hw, -⟩ := T.injective h
          have hw' : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := by
            simpa using hw
          obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw'
          refine ⟨rfl, n, ?_⟩
          have := congrArg Complex.im hn
          simp at this
          linarith
        | cast c' =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, ← hTi, ← T.core] at h
          exact absurd (T.injective h).2.1 (hne s)
      | cast c =>
        induction c' using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, ← hTi, ← T.core] at h
          exact absurd (T.injective h).2.1.symm (hne t)
        | cast c' =>
          simp only [Fin.snoc_castSucc] at h
          obtain ⟨hc, n, hn⟩ := M.injective h
          exact ⟨congrArg Fin.castSucc hc, n, hn⟩)
  have hlast : ∀ θ, L (Fin.last k) θ = ringPoint (M i) a θ := fun θ =>
    congrFun (Fin.snoc_last (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) _ _) θ
  refine ⟨a, ha0, haε.trans (min_le_left _ _), L, ⟨fun c t => ?_, T.toSphere, ?_, fun θ => ?_⟩,
    hlast⟩
  · exact congrFun (Fin.snoc_castSucc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) _ _ _) t
  · refine Tube.preservesOrientation_toSphere T fun c => ⟨(0, 0), ?_⟩
    rw [show (T c : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) = _ from funext (hT c)]
    exact Tube.preservesAt_comp_univBall
      (((hall c).1.differentiable (by simp)).differentiableAt) hε (hall c).2.2.2.2
  · rw [hlast, ← hTi]
    rfl

end Kontsevich.Insertion
