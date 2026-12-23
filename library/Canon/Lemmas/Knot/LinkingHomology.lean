/-
The Gauss linking integral with a closed curve as a homomorphism on the fundamental group of the
complement of the curve.
-/
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Analysis.GaussLinking.Integrality
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Linking with a closed curve as a homomorphism

Let `K` be a closed continuously differentiable curve of period `2π` in Euclidean 3-space.  The
solid angle under which `K` is seen, taken modulo `4π`, is a continuous map from the complement of
`K` to the circle `AddCircle (4π)` (`Knot.solidAngleMap`).  The winding number of this map along
loops is a homomorphism from the fundamental group of the complement to the integers
(`Knot.linkingHom`).

* `Knot.toAdd_linkingHom_mul`: on the class of a continuously differentiable loop `γ` the
  homomorphism takes the value `linkingIntegral K γ / (4π)`, the linking number of `K` and `γ`.
* `Knot.linkingIntegral_eq_zsmul_of_abelianization_eq`: if, in the abelianised fundamental group
  of the complement of `K`, the class of a loop `γ` is the `k`-th power of the class of a loop
  `δ`, then `linkingIntegral K γ = k * linkingIntegral K δ`.  So the Gauss linking integral with
  `K` only depends on the homology class of a loop in the complement of `K`.

* `Knot.linkingIntegral_core_meridian`: for an embedding of the solid torus, given by a map of
  `ℝ × ℂ` that is periodic in the first variable, the core `s ↦ F (s, 0)` and the meridian
  `θ ↦ F (0, e^{iθ})` have Gauss linking integral `4π` or `-4π`, according to the sign of the
  determinant of the frame of the solid torus.

Nothing here depends on the definitions of links, tubes or linking numbers, so that the results
can be used to test them.
-/

open scoped unitInterval

noncomputable section

namespace Knot

/-- The solid angle under which a closed curve `K` of period `2π` is seen from the points of its
complement, modulo `4π`, as a continuous map to the circle `AddCircle (4π)`. -/
def solidAngleMap {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) :
    C(↥(Set.range K)ᶜ, AddCircle (4 * Real.pi)) where
  toFun x := GaussLinking.solidAngle (2 * Real.pi) (fun u => coords3 (K u)) (coords3 x.1)
  continuous_toFun := by
    have h := GaussLinking.continuousOn_solidAngle (K := fun u => coords3 (K u))
      (T := 2 * Real.pi) (coords3.contDiff.comp hK) (fun u => congrArg coords3 (hp u))
    refine h.comp_continuous (coords3.continuous.comp continuous_subtype_val) fun x u heq => ?_
    exact x.2 ⟨u, coords3_injective heq⟩

/-- The linking homomorphism of a closed curve `K` of period `2π`: the class of a loop in the
complement of `K` is sent to the winding number, along the loop, of the solid angle of `K` modulo
`4π`.  On continuously differentiable loops this is the Gauss linking integral divided by `4π`
(`Knot.toAdd_linkingHom_mul`). -/
def linkingHom {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) (b : ↥(Set.range K)ᶜ) :
    FundamentalGroup ↥(Set.range K)ᶜ b →* Multiplicative ℤ :=
  haveI : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  (AddCircle.fundamentalGroupEquiv (4 * Real.pi) _).toMonoidHom.comp
    (FundamentalGroup.map (solidAngleMap hK hp) b)

/-- **The linking homomorphism on a differentiable loop.** Let `K` be a closed continuously
differentiable curve of period `2π`, and let the loop `p` in the complement of `K` be the curve
`s ↦ γ (2πs)` for a continuously differentiable curve `γ`.  Then the value of the linking
homomorphism of `K` on the class of `p`, times `4π`, is the Gauss linking integral of `K` and
`γ`. -/
theorem toAdd_linkingHom_mul {K γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ) (hne : ∀ u t, K u ≠ γ t)
    {b : ↥(Set.range K)ᶜ} (p : Path b b)
    (hpγ : ∀ s : I, (p s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) :
    ((Multiplicative.toAdd (linkingHom hK hp b
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) : ℤ) : ℝ) * (4 * Real.pi)
      = linkingIntegral K γ := by
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  have hK' : ContDiff ℝ 1 fun u => coords3 (K u) := coords3.contDiff.comp hK
  have hγ' : ContDiff ℝ 1 fun t => coords3 (γ t) := coords3.contDiff.comp hγ
  have hp' : Function.Periodic (fun u => coords3 (K u)) (2 * Real.pi) := fun u =>
    congrArg coords3 (hp u)
  have hne' : ∀ u t, coords3 (K u) ≠ coords3 (γ t) := fun u t h =>
    hne u t (coords3_injective h)
  have hKc := GaussLinking.continuous_gaussIntegrand_of_contDiff hK' hγ' hne'
  -- the integral over `[0, 2π] × [0, v]`, a lift of the solid angle along `γ`
  set Φ : ℝ → ℝ := fun v => ∫ u in (0:ℝ)..2 * Real.pi, ∫ t in (0:ℝ)..v,
    GaussLinking.gaussIntegrand (deriv (fun u => coords3 (K u)) u)
      (deriv (fun t => coords3 (γ t)) t) (coords3 (K u) - coords3 (γ t)) with hΦ
  have hΦc : Continuous Φ := by
    have h1 : Continuous (Function.uncurry fun (v : ℝ) (u : ℝ) => ∫ t in (0:ℝ)..v,
        GaussLinking.gaussIntegrand (deriv (fun u => coords3 (K u)) u)
          (deriv (fun t => coords3 (γ t)) t) (coords3 (K u) - coords3 (γ t))) := by
      have h2 := intervalIntegral.continuous_parametric_primitive_of_continuous
        (μ := MeasureTheory.volume) (f := fun (u : ℝ) (t : ℝ) => GaussLinking.gaussIntegrand
          (deriv (fun u => coords3 (K u)) u) (deriv (fun t => coords3 (γ t)) t)
          (coords3 (K u) - coords3 (γ t))) (a₀ := 0) hKc
      exact h2.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have hinc : ∀ v, (Φ v : AddCircle (4 * Real.pi)) =
      GaussLinking.solidAngle (2 * Real.pi) (fun u => coords3 (K u)) (coords3 (γ v))
        - GaussLinking.solidAngle (2 * Real.pi) (fun u => coords3 (K u)) (coords3 (γ 0)) :=
    fun v => GaussLinking.coe_integral_gaussIntegrand_eq_solidAngle_sub hK' hγ' hp' hne' 0 v
  obtain ⟨c₀, hc₀⟩ := QuotientAddGroup.mk_surjective
    (GaussLinking.solidAngle (2 * Real.pi) (fun u => coords3 (K u)) (coords3 (γ 0)))
  -- the lift of the image loop in the circle
  let Γ : C(I, ℝ) := ⟨fun s => c₀ + Φ (2 * Real.pi * s), by fun_prop⟩
  have hΓ : ∀ s : I, ((Γ s : ℝ) : AddCircle (4 * Real.pi)) =
      (p.map (solidAngleMap hK hp).continuous) s := by
    intro s
    show ((c₀ + Φ (2 * Real.pi * s) : ℝ) : AddCircle (4 * Real.pi)) =
      GaussLinking.solidAngle (2 * Real.pi) (fun u => coords3 (K u)) (coords3 (p s).1)
    rw [AddCircle.coe_add, hinc, hpγ s]
    have : (c₀ : AddCircle (4 * Real.pi)) =
        GaussLinking.solidAngle (2 * Real.pi) (fun u => coords3 (K u)) (coords3 (γ 0)) := hc₀
    rw [this]
    abel
  -- read off the winding number from the lift
  set k : ℤ := Multiplicative.toAdd (linkingHom hK hp b
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) with hk
  have hval : AddCircle.fundamentalGroupEquiv (4 * Real.pi) _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (p.map (solidAngleMap hK hp).continuous))) = Multiplicative.ofAdd k := rfl
  have h1 := (AddCircle.fundamentalGroupEquiv_apply_eq_iff (4 * Real.pi)
    (p.map (solidAngleMap hK hp).continuous) Γ hΓ k).1 hval
  have h2 : Γ 1 - Γ 0 = Φ (2 * Real.pi) := by
    show c₀ + Φ (2 * Real.pi * ((1 : I) : ℝ)) - (c₀ + Φ (2 * Real.pi * ((0 : I) : ℝ))) = _
    simp [hΦ0]
  have h3 : linkingIntegral K γ = Φ (2 * Real.pi) := rfl
  rw [h3, ← h2, h1]
  ring

/-- **The Gauss linking integral only depends on the homology class.** Let `K` be a closed
continuously differentiable curve of period `2π`, and let `p`, `q` be loops in the complement of
`K`, with the same base point, that are the curves `s ↦ γ (2πs)` and `s ↦ δ (2πs)` for
continuously differentiable curves `γ`, `δ`.  If the class of `p` in the abelianised fundamental
group of the complement is the `k`-th power of the class of `q`, then the Gauss linking integral
of `K` and `γ` is `k` times that of `K` and `δ`. -/
theorem linkingIntegral_eq_zsmul_of_abelianization_eq {K γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ)
    (hδ : ContDiff ℝ 1 δ) (hneγ : ∀ u t, K u ≠ γ t) (hneδ : ∀ u t, K u ≠ δ t)
    {b : ↥(Set.range K)ᶜ} (p q : Path b b)
    (hpγ : ∀ s : I, (p s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s))
    (hqδ : ∀ s : I, (q s : EuclideanSpace ℝ (Fin 3)) = δ (2 * Real.pi * s)) {k : ℤ}
    (h : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) ^ k) :
    linkingIntegral K γ = k * linkingIntegral K δ := by
  have h' := congrArg (Abelianization.lift (linkingHom hK hp b)) h
  rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of] at h'
  have h'' := congrArg (fun z : Multiplicative ℤ => ((Multiplicative.toAdd z : ℤ) : ℝ)) h'
  simp only [toAdd_zpow, smul_eq_mul, Int.cast_mul] at h''
  rw [← toAdd_linkingHom_mul hK hp hγ hneγ p hpγ, ← toAdd_linkingHom_mul hK hp hδ hneδ q hqδ,
    h'']
  ring

/-! ### The meridian of a solid torus -/

/-- The Gauss linking integral of a curve with a constant curve vanishes. -/
theorem linkingIntegral_const_right (c : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : linkingIntegral c (fun _ => x) = 0 := by
  unfold linkingIntegral GaussLinking.gaussLinking
  simp [GaussLinking.gaussIntegrand, GaussLinking.det3]

open GaussLinking in
/-- **A meridian of a solid torus links the core once.**  Let `F : ℝ × ℂ → ℝ³` be twice
continuously differentiable, of period `2π` in the first variable and otherwise injective, and
suppose that the derivatives of `F` at `(0, 0)` in the directions `(1, 0)`, `(0, 1)` and `(0, i)`
have non-zero determinant `D`.  Then the Gauss linking integral of the core `s ↦ F (s, 0)` with
the meridian `θ ↦ F (0, e^{iθ})` is `4π` times the sign of `D`.

The meridian is pushed across the core along the circles `θ ↦ F (0, u + e^{iθ})`, `0 ≤ u ≤ 2`:
the circle meets the core only for `u = 1`, in one transversal double point, where the linking
integral jumps by `4π` (`GaussLinking.gaussLinking_jump`), and the last circle shrinks to a point
away from the core. -/
theorem linkingIntegral_core_meridian {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiff ℝ 2 F) (hper : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w))
    (hinj : ∀ s t w w', F (s, w) = F (t, w') → w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hD : GaussLinking.det3 (coords3 (fderiv ℝ F (0, 0) (1, 0)))
      (coords3 (fderiv ℝ F (0, 0) (0, 1))) (coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) ≠ 0) :
    linkingIntegral (fun s => F (s, 0)) (fun θ => F (0, Complex.exp (θ * Complex.I))) =
      4 * Real.pi * Real.sign (GaussLinking.det3 (coords3 (fderiv ℝ F (0, 0) (1, 0)))
        (coords3 (fderiv ℝ F (0, 0) (0, 1))) (coords3 (fderiv ℝ F (0, 0) (0, Complex.I)))) := by
  have hpi : Complex.exp ((Real.pi : ℝ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  -- derivatives of curves through the tube
  have key : ∀ (γ : ℝ → ℝ × ℂ) (v : ℝ × ℂ) (t : ℝ), HasDerivAt γ v t →
      HasDerivAt (fun t => coords3 (F (γ t))) (coords3 (fderiv ℝ F (γ t) v)) t := by
    intro γ v t h
    have hFd : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
      (hF.differentiable (by norm_num) (γ t)).hasFDerivAt
    exact coords3.hasFDerivAt.comp_hasDerivAt t (hFd.comp_hasDerivAt t h)
  have hexp : ∀ t : ℝ, HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    intro t
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
    simpa using h
  -- the two families
  set c₁ : ℝ → ℝ → ℝ × ℝ × ℝ := fun _ s => coords3 (F (s, 0)) with hc₁
  set c₂ : ℝ → ℝ → ℝ × ℝ × ℝ :=
    fun u t => coords3 (F (0, ((u + 1 : ℝ) : ℂ) + Complex.exp (t * Complex.I))) with hc₂
  have h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2) :=
    coords3.contDiff.comp (hF.comp (contDiff_snd.prodMk contDiff_const))
  have hcexp : ContDiff ℝ 2 fun θ : ℝ => Complex.exp (θ * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2) := by
    refine coords3.contDiff.comp (hF.comp (contDiff_const.prodMk ?_))
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.add contDiff_const)).add
      (hcexp.comp contDiff_snd)
  have hp₁ : ∀ u s, c₁ u (s + 2 * Real.pi) = c₁ u s := fun u s => by
    simp only [hc₁, hper]
  have hp₂ : ∀ u t, c₂ u (t + 2 * Real.pi) = c₂ u t := fun u t => by
    have h : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hc₂, h]
  have h0 : c₁ 0 0 = c₂ 0 Real.pi := by
    simp only [hc₁, hc₂, hpi]
    norm_num
  have honly : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ s t, c₁ u s = c₂ u t →
      u = 0 ∧ (∃ m : ℤ, s = 0 + m * (2 * Real.pi)) ∧
        (∃ n : ℤ, t = Real.pi + n * (2 * Real.pi)) := by
    intro u hu s t h
    obtain ⟨hw, k, hk⟩ := hinj _ _ _ _ (coords3_injective h)
    have hexp1 : Complex.exp (t * Complex.I) = ((-(u + 1) : ℝ) : ℂ) := by
      push_cast at hw ⊢
      linear_combination -hw
    have hnorm : |u + 1| = 1 := by
      have h1 := congrArg norm hexp1
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_neg] at h1
      exact h1.symm
    have hu0 : u = 0 := by
      rw [abs_of_nonneg (by linarith [hu.1])] at hnorm
      linarith
    refine ⟨hu0, ⟨k, by linarith⟩, ?_⟩
    have hexp2 : Complex.exp (t * Complex.I) = Complex.exp ((Real.pi : ℝ) * Complex.I) := by
      rw [hexp1, hpi, hu0]
      norm_num
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp2
    refine ⟨n, ?_⟩
    have h2 : ((t : ℝ) : ℂ) * Complex.I
        = ((Real.pi + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hn
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  -- the velocities at the double point
  have dA : deriv (c₁ 0) 0 = coords3 (fderiv ℝ F (0, 0) (1, 0)) :=
    (key (fun s => (s, (0 : ℂ))) (1, 0) 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))).deriv
  have dB : deriv (c₂ 0) Real.pi = -coords3 (fderiv ℝ F (0, 0) (0, Complex.I)) := by
    have h := key (fun t : ℝ => ((0 : ℝ), (((0 : ℝ) + 1 : ℝ) : ℂ) + Complex.exp (t * Complex.I)))
      (0, Complex.exp (Real.pi * Complex.I) * Complex.I) Real.pi
      ((hasDerivAt_const Real.pi (0 : ℝ)).prodMk ((hexp Real.pi).const_add _))
    rw [show deriv (c₂ 0) Real.pi = _ from h.deriv]
    simp only [hpi]
    have e1 : (((0 : ℝ) + 1 : ℝ) : ℂ) + -1 = 0 := by norm_num
    have e2 : ((0 : ℝ), (-1 : ℂ) * Complex.I) = -((0 : ℝ), Complex.I) := by simp
    rw [e1, e2, map_neg, map_neg]
  have dw₂ : deriv (fun v => c₂ v Real.pi) 0 = coords3 (fderiv ℝ F (0, 0) (0, 1)) := by
    have h := key (fun v : ℝ => ((0 : ℝ), ((v + 1 : ℝ) : ℂ) + Complex.exp (Real.pi * Complex.I)))
      (0, ((1 : ℝ) : ℂ)) 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((((hasDerivAt_id (0 : ℝ)).add_const 1).ofReal_comp).add_const _))
    rw [show deriv (fun v => c₂ v Real.pi) 0 = _ from h.deriv]
    simp only [hpi]
    have e1 : (((0 : ℝ) + 1 : ℝ) : ℂ) + -1 = 0 := by norm_num
    rw [e1, Complex.ofReal_one]
  have dw₁ : deriv (fun v => c₁ v 0) 0 = 0 := by simp [hc₁]
  have hdet : det3 (deriv (c₁ 0) 0) (deriv (c₂ 0) Real.pi)
      (deriv (fun v => c₁ v 0) 0 - deriv (fun v => c₂ v Real.pi) 0) =
      -det3 (coords3 (fderiv ℝ F (0, 0) (1, 0))) (coords3 (fderiv ℝ F (0, 0) (0, 1)))
        (coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) := by
    rw [dA, dB, dw₁, dw₂]
    simp only [det3, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero]
    ring
  have hjump := gaussLinking_jump (c₁ := c₁) (c₂ := c₂) (T := 2 * Real.pi) (a := -1) (b := 1)
    (s₀ := 0) (t₀ := Real.pi) (by positivity) (by norm_num) one_pos h₁ h₂ hp₁ hp₂ h0 honly
    (by rw [hdet]; exact neg_ne_zero.2 hD)
  rw [hdet, Real.sign_neg] at hjump
  -- the curve at `u = 1` contracts in the complement
  have hone : gaussLinking (2 * Real.pi) (c₁ 1) (c₂ 1) = 0 := by
    set d₂ : ℝ → ℝ → ℝ × ℝ × ℝ :=
      fun v t => coords3 (F (0, 2 + (v : ℂ) * Complex.exp (t * Complex.I))) with hd₂
    have hd : ContDiff ℝ 2 (fun p : ℝ × ℝ => d₂ p.1 p.2) := by
      refine coords3.contDiff.comp (hF.comp (contDiff_const.prodMk ?_))
      exact contDiff_const.add
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hcexp.comp contDiff_snd))
    have hpd : ∀ v t, d₂ v (t + 2 * Real.pi) = d₂ v t := fun v t => by
      have h : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [hd₂, h]
    have hne : ∀ v ∈ Set.uIcc (1 : ℝ) 0, ∀ s t, c₁ v s ≠ d₂ v t := by
      intro v hv s t h
      obtain ⟨hw, -⟩ := hinj _ _ _ _ (coords3_injective h)
      have h2 : ‖(v : ℂ) * Complex.exp (t * Complex.I)‖ = 2 := by
        have h3 : (v : ℂ) * Complex.exp (t * Complex.I) = -2 := by linear_combination -hw
        rw [h3]
        simp
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs] at h2
      rw [Set.uIcc_of_ge zero_le_one] at hv
      rw [abs_of_nonneg hv.1] at h2
      linarith [hv.2]
    have e := gaussLinking_eq_of_disjoint_on_uIcc (c₁ := c₁) (c₂ := d₂) h₁ hd hp₁ hpd hne
    have e1 : d₂ 1 = c₂ 1 := by
      funext t
      simp only [hd₂, hc₂]
      norm_num
    have e0 : gaussLinking (2 * Real.pi) (c₁ 0) (d₂ 0) = 0 := by
      have h : d₂ 0 = fun _ => coords3 (F (0, 2)) := by
        funext t
        simp [hd₂]
      rw [h]
      exact linkingIntegral_const_right (fun s => F (s, 0)) (F (0, 2))
    rw [← e1, e, e0]
  have hmer : c₂ (-1) = fun t : ℝ => coords3 (F (0, Complex.exp (t * Complex.I))) := by
    funext t
    simp [hc₂]
  rw [hone, hmer] at hjump
  unfold linkingIntegral
  linarith

end Knot
