/-
The surfaces of a cube of resolutions with the cylinder over the Hopf link, described by maps to the
Hopf link.
-/
import Canon.InstantonFloer.ResolutionCube
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.HopfCurves
import Canon.Lemmas.FurtherProofs.SingularModel.FromSpace

/-!
# Maps to the Hopf link for the saddles of a link diagram

The smoothings of a diagram and the saddles between them lie over moving curves in the plane.  With
the Hopf link in a ball far away from the diagram they are described by maps to the Hopf link that
depend on the times of the crossings alone.

## Main result

* `FurtherProofs.SingularCube.IsPlaneModel.exists_isHopfMapAlong`.
-/

open Set Filter Topology Metric SingularInstanton FurtherProofs.SingularModel
open scoped ContDiff Manifold Quaternion ComplexOrder

noncomputable section

namespace FurtherProofs.SingularCube

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E → ℝ}

/-- A complex function is smooth when its real and its imaginary part are. -/
private theorem contDiff_mk (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun y => (⟨u y, v y⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hu.prodMk hv)

/-- The differential of a complex function is onto when one vector is killed by that of the real
part and not by that of the imaginary part, and another one is not killed by that of the real
part. -/
private theorem surjective_fderiv_mk {u' v' : E →L[ℝ] ℝ} {x : E} (hu : HasFDerivAt u u' x)
    (hv : HasFDerivAt v v' x) {a b : E} (ha : u' a = 0) (ha' : v' a ≠ 0) (hb : u' b ≠ 0) :
    Function.Surjective (fderiv ℝ (fun y => (⟨u y, v y⟩ : ℂ)) x) := fun z => by
  have h : HasFDerivAt (fun y => (⟨u y, v y⟩ : ℂ))
      ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (u'.prod v')) x :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp x (hu.prodMk hv)
  refine ⟨(z.re / u' b) • b + ((z.im - z.re / u' b * v' b) / v' a) • a, ?_⟩
  rw [h.fderiv]
  refine Complex.ext ?_ ?_
  · change u' _ = _
    simp [ha, hb]
  · change v' _ = _
    simp [ha']

/-- A convex combination of positive numbers is positive. -/
private theorem add_mul_sub_pos {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    0 < x + b * (y - x) := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using hx
  · nlinarith [mul_pos h0 hy, mul_nonneg (sub_nonneg.2 h1) hx.le]

end Complex

/-! ### The Hopf link in a ball -/

/-- The pair of functions on space which describes the Hopf link of the unit ball with its arc. -/
def ballPair (p : EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ :=
  (⟨16 * ‖p‖ ^ 2 - 1, 8 * p 2⟩, ⟨8 * p 0 - 16 * ‖p‖ ^ 2, -8 * p 1⟩)

/-- The pair of functions is smooth. -/
theorem contDiff_ballPair : ContDiff ℝ ∞ ballPair := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    contDiff_euclidean.1 contDiff_id i
  have h' : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 16 * ‖p‖ ^ 2 :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  exact (contDiff_mk (h'.sub contDiff_const) (contDiff_const.mul (h 2))).prodMk
    (contDiff_mk ((contDiff_const.mul (h 0)).sub h') (contDiff_const.mul (h 1)))

/-- A point of the unit circle has an angle. -/
private theorem exists_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ⟨x, y⟩).1
    (by rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, h, Real.sqrt_one])
  refine ⟨θ, ?_, ?_⟩
  · simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hθ
  · simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im hθ

variable {p : EuclideanSpace ℝ (Fin 3)}

/-- The first number vanishes on the circle of the ball. -/
theorem ballPair_fst_eq_zero_iff : (ballPair p).1 = 0 ↔ ∃ θ : ℝ, p = ballCircle θ := by
  constructor
  · intro h
    have h1 : 16 * ‖p‖ ^ 2 - 1 = 0 := congrArg Complex.re h
    have h2 : 8 * p 2 = 0 := congrArg Complex.im h
    rw [Knot.norm_sq_eq_sum_three] at h1
    replace h2 : p 2 = 0 := by linarith
    obtain ⟨θ, hc, hs⟩ := exists_cos_sin (x := 4 * p 0) (y := 4 * p 1) (by
      rw [h2] at h1
      linarith)
    refine ⟨θ, PiLp.ext fun i => ?_⟩
    fin_cases i <;> simp [ballCircle, hc, hs, h2]
  · rintro ⟨θ, rfl⟩
    have := Real.sin_sq_add_cos_sq θ
    refine Complex.ext ?_ ?_
    · simp only [ballPair, Knot.norm_sq_eq_sum_three]
      simp [ballCircle]
      linarith
    · simp [ballPair, ballCircle]

/-- The second number vanishes on the boundary circle of the disk of the ball. -/
theorem ballPair_snd_eq_zero_iff :
    (ballPair p).2 = 0 ↔ ∃ θ : ℝ, p = ballDisk (Complex.exp (θ * Complex.I)) := by
  constructor
  · intro h
    have h1 : 8 * p 0 - 16 * ‖p‖ ^ 2 = 0 := congrArg Complex.re h
    have h2 : -8 * p 1 = 0 := congrArg Complex.im h
    rw [Knot.norm_sq_eq_sum_three] at h1
    replace h2 : p 1 = 0 := by linarith
    obtain ⟨θ, hc, hs⟩ := exists_cos_sin (x := 4 * p 0 - 1) (y := -4 * p 2) (by
      rw [h2] at h1
      linarith)
    refine ⟨θ, PiLp.ext fun i => ?_⟩
    fin_cases i <;>
      simp [ballDisk, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs, h2]
  · rintro ⟨θ, rfl⟩
    have := Real.sin_sq_add_cos_sq θ
    refine Complex.ext ?_ ?_
    · simp only [ballPair, Knot.norm_sq_eq_sum_three]
      simp [ballDisk, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      linarith
    · simp [ballPair, ballDisk]

/-- Both numbers are real and not negative on the arc of the ball. -/
theorem ballPair_nonneg_iff :
    0 ≤ (ballPair p).1 ∧ 0 ≤ (ballPair p).2 ↔ ∃ s ∈ Icc (0 : ℝ) 1, p = ballDisk s := by
  rw [Complex.nonneg_iff, Complex.nonneg_iff]
  simp only [ballPair, Knot.norm_sq_eq_sum_three]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    replace h2 : p 2 = 0 := by linarith
    replace h4 : p 1 = 0 := by linarith
    rw [h2, h4] at h1 h3
    refine ⟨4 * p 0 - 1, ⟨by nlinarith, by nlinarith⟩, PiLp.ext fun i => ?_⟩
    fin_cases i <;> simp [ballDisk, h2, h4]
  · rintro ⟨s, ⟨hs, hs'⟩, rfl⟩
    simp [ballDisk]
    constructor <;> nlinarith

/-- The two numbers do not vanish together. -/
theorem ballPair_ne_zero (p : EuclideanSpace ℝ (Fin 3)) : ballPair p ≠ 0 := fun h => by
  have h1 : 16 * ‖p‖ ^ 2 - 1 = 0 := congrArg (fun q => Complex.re q.1) h
  have h2 : 8 * p 2 = 0 := congrArg (fun q => Complex.im q.1) h
  have h3 : 8 * p 0 - 16 * ‖p‖ ^ 2 = 0 := congrArg (fun q => Complex.re q.2) h
  have h4 : -8 * p 1 = 0 := congrArg (fun q => Complex.im q.2) h
  rw [Knot.norm_sq_eq_sum_three] at h1 h3
  nlinarith

/-- Off the ball of radius one half the real parts of the two numbers have opposite signs. -/
theorem ballPair_re (h : 1 / 2 < ‖p‖) : 0 < (ballPair p).1.re ∧ (ballPair p).2.re < 0 := by
  have h2 := le_of_abs_le (PiLp.norm_apply_le p 0)
  simp only [ballPair]
  constructor <;> nlinarith

private theorem hasFDerivAt_coord (i : Fin 3) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt

private theorem hasFDerivAt_norm :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => 16 * ‖y‖ ^ 2) ((32 : ℝ) • innerSL ℝ p) p := by
  refine ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul 16).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  change (16 : ℝ) * (2 • inner ℝ p v) = 32 * inner ℝ p v
  rw [two_nsmul]
  ring

private theorem inner_single (i : Fin 3) :
    inner ℝ p (EuclideanSpace.single i (1 : ℝ)) = p i := by
  simp [EuclideanSpace.inner_single_right]

/-- The first number is a submersion at its zeros. -/
private theorem surjective_ballPair_fst (h : (ballPair p).1 = 0) :
    Function.Surjective (fderiv ℝ (fun y => (ballPair y).1) p) := by
  have h1 : 16 * ‖p‖ ^ 2 - 1 = 0 := congrArg Complex.re h
  have h2 : 8 * p 2 = 0 := congrArg Complex.im h
  refine surjective_fderiv_mk (hasFDerivAt_norm.sub_const 1) ((hasFDerivAt_coord 2).const_mul 8)
    (a := EuclideanSpace.single 2 1) (b := p) ?_ (by simp) ?_
  · change (32 : ℝ) * inner ℝ p (EuclideanSpace.single 2 1) = 0
    rw [inner_single]
    linarith
  · change (32 : ℝ) * inner ℝ p p ≠ 0
    rw [real_inner_self_eq_norm_sq]
    linarith

/-- The second number is a submersion at its zeros. -/
private theorem surjective_ballPair_snd (h : (ballPair p).2 = 0) :
    Function.Surjective (fderiv ℝ (fun y => (ballPair y).2) p) := by
  have h1 : 8 * p 0 - 16 * ‖p‖ ^ 2 = 0 := congrArg Complex.re h
  have h2 : -8 * p 1 = 0 := congrArg Complex.im h
  refine surjective_fderiv_mk (((hasFDerivAt_coord 0).const_mul 8).sub hasFDerivAt_norm)
    ((hasFDerivAt_coord 1).const_mul (-8)) (a := EuclideanSpace.single 1 1)
    (b := EuclideanSpace.single 0 1 - (4 : ℝ) • p) ?_ (by simp) ?_
  · change 8 * (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 0 -
      32 * inner ℝ p (EuclideanSpace.single 1 1) = 0
    rw [inner_single, PiLp.single_apply, if_neg (by decide)]
    linarith
  · change 8 * ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 - 4 * p 0) -
      32 * inner ℝ p (EuclideanSpace.single 0 1 - (4 : ℝ) • p) ≠ 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_single,
      PiLp.single_apply, if_pos rfl]
    linarith

/-- The imaginary parts of the numbers are a submersion. -/
private theorem surjective_imPair_ballPair :
    Function.Surjective (fderiv ℝ (fun y => imPair (ballPair y)) p) := fun z => by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => imPair (ballPair y)) _ p :=
    ((hasFDerivAt_coord 2).const_mul 8).prodMk ((hasFDerivAt_coord 1).const_mul (-8))
  refine ⟨EuclideanSpace.single 2 (z.1 / 8) + EuclideanSpace.single 1 (-z.2 / 8), ?_⟩
  rw [h.fderiv]
  ext <;> simp <;> ring

/-- The inverse of the linear map `hopfTurn`. -/
def hopfTurnInv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, (v 1 + v 2) / 2, (v 2 - v 1) / 2]
      map_add' := fun v w => PiLp.ext fun i => by fin_cases i <;> simp <;> ring
      map_smul' := fun r v => PiLp.ext fun i => by fin_cases i <;> simp <;> ring }

/-- The map `hopfTurnInv` is the inverse of `hopfTurn`. -/
theorem hopfTurnInv_eq_iff {v : EuclideanSpace ℝ (Fin 3)} : hopfTurnInv v = p ↔ v = hopfTurn p := by
  constructor
  · rintro rfl
    exact PiLp.ext fun i => by fin_cases i <;> simp [hopfTurnInv, hopfTurn] <;> ring
  · rintro rfl
    exact PiLp.ext fun i => by fin_cases i <;> simp [hopfTurnInv, hopfTurn]

private theorem norm_sq_le (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 ≤ 2 * ‖hopfTurnInv v‖ ^ 2 := by
  rw [Knot.norm_sq_eq_sum_three, Knot.norm_sq_eq_sum_three]
  simp [hopfTurnInv]
  nlinarith [sq_nonneg (v 0)]

/-- A map that is the pair of the Hopf link near a turned ball around `a`, and away from it has the
zeros of a submersion `ζ`, describes them together with the Hopf link of the ball. -/
private theorem isSpaceHopfMap {Φ : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ × ℂ}
    {ζ : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ} {a : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ q, (ζ q ≠ 0 ∧ Φ =ᶠ[𝓝 q] fun y => ballPair (hopfTurnInv (y.2 - a))) ∨
      1 / 2 < ‖hopfTurnInv (q.2 - a)‖ ∧ (Φ q).2.re < 0 ∧ ((Φ q).1 = 0 ↔ ζ q = 0) ∧
        (ζ q = 0 → Function.Surjective (fderiv ℝ (fun y => (Φ y).1) q))) :
    IsSpaceHopfMap {q | ζ q = 0 ∨ ∃ θ : ℝ, q.2 = a + hopfTurn (ballCircle θ) ∨
        q.2 = a + hopfTurn (ballDisk (Complex.exp (θ * Complex.I)))}
      {q | ∃ s ∈ Icc (0 : ℝ) 1, q.2 = a + hopfTurn (ballDisk s)} Φ := by
  have hB (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
      (∃ θ : ℝ, q.2 = a + hopfTurn (ballCircle θ) ∨
        q.2 = a + hopfTurn (ballDisk (Complex.exp (θ * Complex.I)))) ↔
        (ballPair (hopfTurnInv (q.2 - a))).1 = 0 ∨ (ballPair (hopfTurnInv (q.2 - a))).2 = 0 := by
    simp only [ballPair_fst_eq_zero_iff, ballPair_snd_eq_zero_iff, hopfTurnInv_eq_iff,
      sub_eq_iff_eq_add', exists_or]
  have hT (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
      (∃ s ∈ Icc (0 : ℝ) 1, q.2 = a + hopfTurn (ballDisk s)) ↔
        0 ≤ (ballPair (hopfTurnInv (q.2 - a))).1 ∧ 0 ≤ (ballPair (hopfTurnInv (q.2 - a))).2 := by
    simp only [ballPair_nonneg_iff, hopfTurnInv_eq_iff, sub_eq_iff_eq_add']
  have h0 {z : ℂ} (hz : z.re < 0) : ¬0 ≤ z := fun h1 => hz.not_ge (Complex.nonneg_iff.1 h1).1
  have hs {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℂ × ℂ →L[ℝ] F)
      {q : ℝ × EuclideanSpace ℝ (Fin 3)}
      (h1 : Φ =ᶠ[𝓝 q] fun y => ballPair (hopfTurnInv (y.2 - a)))
      (h2 : Function.Surjective (fderiv ℝ (fun y => L (ballPair y)) (hopfTurnInv (q.2 - a)))) :
      Function.Surjective (fderiv ℝ (fun y => L (Φ y)) q) := fun z => by
    obtain ⟨v, rfl⟩ := h2 z
    have h3 := ((L.contDiff.comp contDiff_ballPair).differentiable (by simp)
      (hopfTurnInv (q.2 - a))).hasFDerivAt
    have h4 : (fun y => L (Φ y)) =ᶠ[𝓝 q] fun y => L (ballPair (hopfTurnInv (y.2 - a))) :=
      h1.fun_comp L
    have h5 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin 3) => hopfTurnInv (y.2 - a))
        (hopfTurnInv.comp (ContinuousLinearMap.snd ℝ ℝ _)) q :=
      hopfTurnInv.hasFDerivAt.comp q (hasFDerivAt_snd.sub_const a)
    have h6 := HasFDerivAt.comp (g := fun y => L (ballPair y))
      (f := fun y : ℝ × EuclideanSpace ℝ (Fin 3) => hopfTurnInv (y.2 - a)) q h3 h5
    refine ⟨(0, hopfTurn v), ?_⟩
    rw [h4.fderiv_eq]
    refine (congrArg (fun D => D (0, hopfTurn v)) h6.fderiv).trans ?_
    exact congrArg (fderiv ℝ (fun y => L (ballPair y)) _) (hopfTurnInv_eq_iff.2 rfl)
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q h3 => ?_, fun q h3 => ?_,
    fun q h3 _ => ?_⟩ <;> obtain ⟨h1, h2⟩ | ⟨h1, h2, h4, h5⟩ := h q
  · exact h2.self_of_nhds.trans_ne (ballPair_ne_zero _)
  · exact fun h3 => h2.ne (congrArg (fun z => z.2.re) h3)
  · rw [h2.self_of_nhds]
    exact (or_iff_right h1).trans (hB q)
  · have h6 := ballPair_re h1
    refine (or_congr h4.symm ((hB q).trans (iff_of_false (not_or.2 ⟨fun h7 => ?_, fun h7 => ?_⟩)
      fun h7 => h2.ne (congrArg Complex.re h7))))
    · exact h6.1.ne (congrArg Complex.re h7).symm
    · exact h6.2.ne (congrArg Complex.re h7)
  · rw [h2.self_of_nhds]
    exact hT q
  · exact (hT q).trans (iff_of_false (fun h6 => h0 (ballPair_re h1).2 h6.2) fun h6 => h0 h2 h6.2)
  · exact hs (.fst ℝ ℂ ℂ) h2 (surjective_ballPair_fst
      ((congrArg Prod.fst h2.self_of_nhds).symm.trans h3))
  · exact h5 (h4.1 h3)
  · exact hs (.snd ℝ ℂ ℂ) h2 (surjective_ballPair_snd
      ((congrArg Prod.snd h2.self_of_nhds).symm.trans h3))
  · exact absurd (congrArg Complex.re h3) h2.ne
  · exact hs imPair h2 surjective_imPair_ballPair
  · exact absurd ((hT q).1 h3).2 (h0 (ballPair_re h1).2)

/-! ### The curves of the diagram -/

/-- The square of the norm of a point in terms of its vertical projection. -/
private theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = ‖Diagram.vertProj p‖ ^ 2 + p 2 ^ 2 := by
  rw [Knot.norm_sq_eq_sum_three]
  simp [Diagram.vertProj, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The times of the crossings depend smoothly on the time. -/
theorem contDiff_edgeTime {ι : Type*} [Fintype ι] (v u : ι → ZMod 3) :
    ContDiff ℝ ∞ (edgeTime v u) := by
  refine contDiff_pi.2 fun i => ?_
  unfold edgeTime
  by_cases h : v i = u i
  · simpa [h] using contDiff_const
  · simpa [h] using contDiff_fun_id

variable {ι : Type*} {C : PlaneCurve ι}

/-- The equation of the curves, turned so that the equation in the plane is the real part. -/
private theorem mul_zeta (e : ℝ) (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    e * Complex.I * C.zeta τ p = ⟨e * C.equation τ (Diagram.vertProj p),
      e * (p 2 - C.height (Diagram.vertProj p))⟩ := by
  refine Complex.ext ?_ ?_ <;> simp [PlaneCurve.zeta]

/-- Far away the real part of the function is constant where the imaginary part vanishes. -/
private theorem exists_re_eq (hc : Continuous C.height) {R e : ℝ} (he : e ≠ 0)
    (hR : ∀ x, R ≤ ‖x‖ → (∀ τ, C.equation τ x = e) ∧ C.height x = 0) :
    ∃ r > 0, ∀ τ p, r ≤ ‖p‖ → (e * Complex.I * C.zeta τ p).im = 0 →
      (e * Complex.I * C.zeta τ p).re = e ^ 2 := by
  obtain ⟨H, hH⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|R| + |H| + 1, by positivity, fun τ p hp hi => ?_⟩
  rw [mul_zeta] at hi ⊢
  by_cases h1 : R ≤ ‖Diagram.vertProj p‖
  · exact (congrArg (e * ·) ((hR _ h1).1 τ)).trans (pow_two e).symm
  · have h2 := hH _ (mem_closedBall_zero_iff.2 (not_le.1 h1).le)
    rw [← sub_eq_zero.1 ((mul_eq_zero.1 hi).resolve_left he)] at h2
    have h3 := norm_sq_eq p
    have h4 : ‖Diagram.vertProj p‖ ^ 2 ≤ |R| ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((not_le.1 h1).le.trans (le_abs_self R)) 2
    have h5 : p 2 ^ 2 ≤ |H| ^ 2 := by
      rw [← sq_abs (p 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans (le_abs_self H)) 2
    have h6 := pow_le_pow_left₀ (by positivity) hp 2
    nlinarith [abs_nonneg R, abs_nonneg H]

variable [Fintype ι] {n : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2) → Bool}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ}
  {side : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {S : ι → Set (EuclideanSpace ℝ (Fin 2))} (h : IsPlaneModel K c φ σ C side S) {e : ℝ}
include h

private theorem contDiff_mul_zeta : ContDiff ℝ ∞
    fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => e * Complex.I * C.zeta q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => Diagram.vertProj q.2 :=
    Diagram.vertProjL.contDiff.comp contDiff_snd
  simp only [mul_zeta]
  exact contDiff_mk (contDiff_const.mul (h.contDiff_equation.comp (contDiff_fst.prodMk h1)))
    (contDiff_const.mul ((contDiff_euclidean.1 contDiff_snd 2).sub (h.contDiff_height.comp h1)))

/-- At its zeros the function is a submersion of the space-time of two smoothings. -/
private theorem surjective_mul_zeta (he : e ≠ 0) {v u : ι → ZMod 3}
    {q : ℝ × EuclideanSpace ℝ (Fin 3)} (hq : C.zeta (edgeTime v u q.1) q.2 = 0) :
    Function.Surjective (fderiv ℝ (fun y : ℝ × EuclideanSpace ℝ (Fin 3) =>
      e * Complex.I * C.zeta (edgeTime v u y.1) y.2) q) := by
  have h1 : -C.equation (edgeTime v u q.1) (Diagram.vertProj q.2) = 0 := congrArg Complex.im hq
  have h2 : q.2 2 - C.height (Diagram.vertProj q.2) = 0 := congrArg Complex.re hq
  let f : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun y => C.equation (edgeTime v u y.1) y.2
  have hf : ContDiff ℝ ∞ f := h.contDiff_equation.comp
    (((contDiff_edgeTime v u).comp contDiff_fst).prodMk contDiff_snd)
  let x := Diagram.vertProj q.2
  have hD := (hf.differentiable (by simp) (q.1, x)).hasFDerivAt
  let P : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      (Diagram.vertProjL.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))
  have hH := (h.contDiff_height.differentiable (by simp) x).hasFDerivAt
  obtain ⟨b, hb⟩ : ∃ b, fderiv ℝ f (q.1, x) (P b) ≠ 0 := by
    by_contra! H
    replace H (r : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ f (q.1, x) (r, w) = 0 := by
      have h3 : Diagram.vertProj !₂[w 0, w 1, 0] = w :=
        PiLp.ext fun i => by fin_cases i <;> simp [Diagram.vertProj]
      have h4 := H (r, !₂[w 0, w 1, 0])
      rwa [show P (r, !₂[w 0, w 1, 0]) = (r, w) from Prod.ext rfl h3] at h4
    refine h.velocity_ne (edgeTime v u q.1) q.2 (neg_eq_zero.1 h1) (by linarith) 0 le_rfl ?_
    have h3 : fderiv ℝ (C.equation (edgeTime v u q.1)) x = 0 := by
      have h4 := hD.comp x (hasFDerivAt_prodMk_right q.1 x)
      refine h4.fderiv.trans (ContinuousLinearMap.ext fun w => H 0 w)
    have h5 : C.rate (edgeTime v u q.1) x = 0 := by
      have h4 := HasFDerivAt.comp_hasDerivAt (l := f) (f := fun s => (s, x)) q.1 hD
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 x))
      exact (h.hasDerivAt v u q.1 x).unique (H 1 0 ▸ h4)
    rw [zero_smul, neg_zero, PlaneCurve.velocity, h3, h5]
    ext i
    fin_cases i <;> simp
  have hP : P (0, EuclideanSpace.single 2 1) = 0 := Prod.ext rfl <| PiLp.ext fun i => by
    fin_cases i <;> simp [P, Diagram.vertProjL_apply, Diagram.vertProj]
  simp only [mul_zeta]
  refine surjective_fderiv_mk (u' := e • (fderiv ℝ f (q.1, x)).comp P)
    (v' := e • ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))) -
      (fderiv ℝ C.height x).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp P)))
    ((hD.comp q P.hasFDerivAt).const_mul e) ?_ (a := (0, EuclideanSpace.single 2 1)) (b := b) ?_ ?_
    ?_
  · exact (((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q
      hasFDerivAt_snd).sub (hH.comp q
        ((ContinuousLinearMap.snd ℝ ℝ _).comp P).hasFDerivAt)).const_mul e
  · change e * fderiv ℝ f (q.1, x) (P (0, EuclideanSpace.single 2 1)) = 0
    rw [hP, map_zero, mul_zero]
  · change e * ((EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 2 -
      fderiv ℝ C.height x (P (0, EuclideanSpace.single 2 1)).2) ≠ 0
    simpa [hP] using he
  · exact mul_ne_zero he hb

/-- A map that is the pair of the Hopf link near a turned ball, and away from it has the zeros of
the equation of the curves. -/
private theorem exists_pair (he : e ≠ 0) {R : ℝ}
    (hR : ∀ x, R ≤ ‖x‖ → (∀ τ, C.equation τ x = e) ∧ C.height x = 0)
    {a : EuclideanSpace ℝ (Fin 3)} (ha : R + 2 ≤ ‖Diagram.vertProj a‖) :
    ∃ (r : ℝ) (Φ : (ι → ℝ) → EuclideanSpace ℝ (Fin 3) → ℂ × ℂ),
      ContDiff ℝ ∞ (Function.uncurry Φ) ∧
      (∀ τ p, r ≤ ‖p‖ → Φ τ p = (((e ^ 2 : ℝ) : ℂ), -1)) ∧
      (∀ τ τ', C.equation τ = C.equation τ' → Φ τ = Φ τ') ∧
      ∀ p, ((∀ τ, C.zeta τ p ≠ 0) ∧
          ∀ᶠ y in 𝓝 p, ∀ τ, Φ τ y = ballPair (hopfTurnInv (y - a))) ∨
        1 / 2 < ‖hopfTurnInv (p - a)‖ ∧ ∀ τ, (Φ τ p).2.re < 0 ∧
          ((Φ τ p).1 = 0 ↔ C.zeta τ p = 0) ∧
          (C.zeta τ p = 0 → ∀ᶠ y in 𝓝 p, ∀ τ', (Φ τ' y).1 = e * Complex.I * C.zeta τ' y) := by
  obtain ⟨r, hr0, hr⟩ := exists_re_eq (C := C) h.contDiff_height.continuous he hR
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨r, r + 1, hr0, by linarith⟩
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨2 / 3, 5 / 6, by norm_num, by norm_num⟩
  let f : (ι → ℝ) → EuclideanSpace ℝ (Fin 3) → ℂ := fun τ p =>
    (e ^ 2 : ℝ) + χ p • (e * Complex.I * C.zeta τ p - (e ^ 2 : ℝ))
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => hopfTurnInv (p - a)
  have hg : ContDiff ℝ ∞ g := hopfTurnInv.contDiff.comp (contDiff_id.sub contDiff_const)
  have hf : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      ((f q.1 q.2, -1) : ℂ × ℂ) := (contDiff_const.add ((χ.contDiff.comp contDiff_snd).smul
        ((contDiff_mul_zeta h).sub contDiff_const))).prodMk contDiff_const
  have hb : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => ballPair (g q.2) :=
    contDiff_ballPair.comp (hg.comp contDiff_snd)
  have hβ : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => β (g q.2) :=
    β.contDiff.comp (hg.comp contDiff_snd)
  have hn (p) (hp : 5 / 6 < ‖g p‖) : ∀ᶠ y in 𝓝 p, β (g y) = 0 := by
    have h1 : g p ∉ tsupport β := by
      rw [β.tsupport_eq, mem_closedBall_zero_iff]
      exact not_le.2 hp
    exact hg.continuous.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 h1)
  refine ⟨r + 2 + ‖a‖, fun τ p => (f τ p, -1) + β (g p) • (ballPair (g p) - (f τ p, -1)),
    hf.add (hβ.smul (hb.sub hf)), fun τ p hp => ?_, fun τ τ' hτ => ?_, fun p => ?_⟩
  · have h1 : χ p = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right]
      change r + 1 ≤ _
      linarith [norm_nonneg a])
    have h2 : β (g p) = 0 := (hn p (by
      have h2 := norm_sq_le (p - a)
      have h3 := norm_sub_norm_le p a
      have h4 : 2 ≤ ‖p - a‖ := by linarith
      change _ < ‖hopfTurnInv (p - a)‖
      nlinarith [norm_nonneg (hopfTurnInv (p - a))])).self_of_nhds
    simp only [f, h1, h2, zero_smul, add_zero]
  · simp only [f, PlaneCurve.zeta, hτ]
  have hre (hp : ‖g p‖ < 1) (τ) : (e * Complex.I * C.zeta τ p).re = e ^ 2 := by
    have h1 : ‖Diagram.vertProj (p - a)‖ ≤ ‖p - a‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        ((le_add_of_nonneg_right (sq_nonneg _)).trans (norm_sq_eq _).ge)
    have h2 : ‖Diagram.vertProj a‖ - ‖Diagram.vertProj p‖ ≤ ‖Diagram.vertProj (p - a)‖ := by
      rw [← Diagram.vertProjL_apply (p - a), map_sub, norm_sub_rev]
      exact norm_sub_norm_le _ _
    have h3 : ‖p - a‖ < 2 := by
      have h4 := norm_sq_le (p - a)
      have h5 : ‖hopfTurnInv (p - a)‖ < 1 := hp
      nlinarith [norm_nonneg (p - a), norm_nonneg (hopfTurnInv (p - a))]
    rw [mul_zeta]
    exact (congrArg (e * ·) ((hR (Diagram.vertProj p) (by linarith)).1 τ)).trans (pow_two e).symm
  have he2 : 0 < e ^ 2 := by positivity
  have hz (τ) : e * Complex.I * C.zeta τ p = 0 ↔ C.zeta τ p = 0 := by simp [he]
  rcases lt_or_ge ‖g p‖ (2 / 3) with h1 | h1
  · refine .inl ⟨fun τ h2 => ?_, ?_⟩
    · have h3 := hre (h1.trans (by norm_num)) τ
      rw [(hz τ).2 h2] at h3
      exact he2.ne h3
    · filter_upwards [hg.continuous.continuousAt.eventually
        (β.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 h1))] with y hy τ
      simp only [hy, Pi.one_apply, one_smul, add_sub_cancel, g]
  refine .inr ⟨lt_of_lt_of_le (by norm_num) h1, fun τ => ?_⟩
  have hfre : (f τ p).re = e ^ 2 + χ p * ((e * Complex.I * C.zeta τ p).re - e ^ 2) := by
    simp [f, -Complex.ofReal_pow]
  have hfim : (f τ p).im = χ p * (e * Complex.I * C.zeta τ p).im := by
    simp [f, -Complex.ofReal_pow]
  rcases lt_or_ge ‖g p‖ 1 with h2 | h2
  · have h3 := hre h2 τ
    obtain ⟨h4, h5⟩ := ballPair_re (p := g p) (lt_of_lt_of_le (by norm_num) h1)
    have h6 : C.zeta τ p ≠ 0 := fun h6 => by
      rw [(hz τ).2 h6] at h3
      exact he2.ne h3
    have h7 := β.nonneg (x := g p)
    have h8 := β.le_one (x := g p)
    have h9 : (f τ p).re = e ^ 2 := by rw [hfre, h3, sub_self, mul_zero, add_zero]
    refine ⟨?_, iff_of_false (fun h10 => ?_) h6, fun h10 => absurd h10 h6⟩
    · have h10 : ((f τ p, -1) + β (g p) • (ballPair (g p) - (f τ p, -1)) : ℂ × ℂ).2.re =
          -1 + β (g p) * ((ballPair (g p)).2.re + 1) := by
        simp
        ring
      rw [h10]
      linarith [add_mul_sub_pos one_pos (neg_pos.2 h5) h7 h8]
    · have h11 : ((f τ p, -1) + β (g p) • (ballPair (g p) - (f τ p, -1)) : ℂ × ℂ).1.re =
          (f τ p).re + β (g p) * ((ballPair (g p)).1.re - (f τ p).re) := by simp
      rw [h10, h9] at h11
      exact (add_mul_sub_pos he2 h4 h7 h8).ne h11
  · have h3 := hn p (lt_of_lt_of_le (by norm_num) h2)
    have h4 (h5 : ‖p‖ < r) : ∀ᶠ y in 𝓝 p, ∀ τ, f τ y = e * Complex.I * C.zeta τ y := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 h5)] with y hy τ
      simp only [f, hy, Pi.one_apply, one_smul, add_sub_cancel]
    have h5 (h6 : e * Complex.I * C.zeta τ p = 0) : ‖p‖ < r := by
      by_contra! h7
      have h8 := hr τ p h7 (congrArg Complex.im h6)
      rw [h6] at h8
      exact he2.ne h8
    have h6 (h6 : f τ p = 0) : ‖p‖ < r := by
      by_contra! h7
      rw [h6] at hfre hfim
      rcases mul_eq_zero.1 hfim.symm with h10 | h10
      · rw [h10, zero_mul, add_zero] at hfre
        exact he2.ne hfre
      · rw [hr τ p h7 h10, sub_self, mul_zero, add_zero] at hfre
        exact he2.ne hfre
    simp only [h3.self_of_nhds, zero_smul, add_zero, ← hz]
    refine ⟨by simp, ⟨fun h7 => ?_, fun h7 => ?_⟩, fun h7 => ?_⟩
    · exact ((h4 (h6 h7)).self_of_nhds τ).symm.trans h7
    · exact ((h4 (h5 h7)).self_of_nhds τ).trans h7
    · filter_upwards [h3, h4 (h5 h7)] with y hy hy' τ'
      simp only [hy, zero_smul, add_zero, hy']

/-- **One map to the Hopf link** for all smoothings of a diagram and all saddles between them. -/
theorem IsPlaneModel.exists_isHopfMapAlong {R : ℝ} (he : e ≠ 0)
    (hR : ∀ x, R ≤ ‖x‖ → (∀ τ, C.equation τ x = e) ∧ C.height x = 0)
    {a : EuclideanSpace ℝ (Fin 3)} (ha : R + 2 ≤ ‖Diagram.vertProj a‖) :
    ∃ Ψ : (ι → ℝ) → ℍ[ℝ] → ℂ × ℂ, ContDiff ℝ ∞ (Function.uncurry Ψ) ∧
      (∀ τ, Ψ (fun i => max (1 / 8) (min (7 / 8) (τ i))) = Ψ τ) ∧
      ∀ v u : ι → ZMod 3, (∀ i, v i = 0 ∧ u i = 0 ∨ v i = 1 ∧ u i ≠ 2) →
        IsHopfMapAlong (hopfSurface (edgeSurface K φ v u) (hopfChart a))
          {p | ∃ s ∈ Icc (0 : ℝ) 1, p.2 = toQuaternion (hopfChart a (ballDisk s))}
          fun p => Ψ (edgeTime v u p.1) p.2 := by
  obtain ⟨r, Φ, hΦ, hr, hτ, hp⟩ := exists_pair h he hR ha
  refine ⟨fun τ => fromSpace r (((e ^ 2 : ℝ) : ℂ), -1) (Φ τ), contDiff_fromSpace hΦ, fun τ =>
    congrArg _ (hτ _ _ (h.clamp τ).1), fun v u huv => ?_⟩
  have hZ (q : ℝ × EuclideanSpace ℝ (Fin 3)) : (q.2, q.1) ∈ edgeSurface K φ v u ↔
      C.zeta (edgeTime v u q.1) q.2 = 0 := by
    rw [h.mem_iff v u huv, Complex.ext_iff, and_comm]
    exact and_congr sub_eq_zero.symm neg_eq_zero.symm
  have hS : IsSpaceHopfMap {q : ℝ × EuclideanSpace ℝ (Fin 3) | C.zeta (edgeTime v u q.1) q.2 = 0 ∨
        ∃ θ : ℝ, q.2 = a + hopfTurn (ballCircle θ) ∨
          q.2 = a + hopfTurn (ballDisk (Complex.exp (θ * Complex.I)))}
      {q | ∃ s ∈ Icc (0 : ℝ) 1, q.2 = a + hopfTurn (ballDisk s)}
      fun q => Φ (edgeTime v u q.1) q.2 := by
    refine isSpaceHopfMap fun q => (hp q.2).imp (fun h1 => ⟨h1.1 _, ?_⟩) fun h1 =>
      ⟨h1.1, (h1.2 _).1, (h1.2 _).2.1, fun h2 => ?_⟩
    · exact (continuousAt_snd.eventually h1.2).mono fun y hy => hy _
    · have h3 : (fun y : ℝ × EuclideanSpace ℝ (Fin 3) => (Φ (edgeTime v u y.1) y.2).1) =ᶠ[𝓝 q]
          fun y => e * Complex.I * C.zeta (edgeTime v u y.1) y.2 :=
        (continuousAt_snd.eventually ((h1.2 _).2.2 h2)).mono fun y hy => hy _
      rw [h3.fderiv_eq]
      exact surjective_mul_zeta h he h2
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℍ[ℝ] =>
      fromSpace r (((e ^ 2 : ℝ) : ℂ), -1) (Φ (edgeTime v u q.1)) q.2 :=
    ContDiff.comp (g := Function.uncurry fun τ => fromSpace r (((e ^ 2 : ℝ) : ℂ), -1) (Φ τ))
      (f := fun q : ℝ × ℍ[ℝ] => (edgeTime v u q.1, q.2)) (contDiff_fromSpace hΦ)
      (((contDiff_edgeTime v u).comp contDiff_fst).prodMk contDiff_snd)
  refine hS.isHopfMapAlong hF (fun t p => fromSpace_stereoInv (hr _) p) (fun t x hx => ?_)
    (fun t x => ⟨?_, ?_⟩) fun t x => ⟨?_, ?_⟩
  · simp only [fromSpace_of_imK_eq_one _ hx]
    exact ⟨by simpa using he, by simp⟩
  · rintro (⟨p, hp, h2⟩ | ⟨θ, h2 | h2⟩)
    · exact ⟨p, .inl ((hZ (t, p)).1 hp), h2⟩
    · exact ⟨_, .inr ⟨θ, .inl rfl⟩, h2⟩
    · exact ⟨_, .inr ⟨θ, .inr rfl⟩, h2⟩
  · rintro ⟨p, hp | ⟨θ, rfl | rfl⟩, h2⟩
    · exact .inl ⟨p, (hZ (t, p)).2 hp, h2⟩
    · exact .inr ⟨θ, .inl h2⟩
    · exact .inr ⟨θ, .inr h2⟩
  · rintro ⟨s, hs, h2⟩
    exact ⟨_, ⟨s, hs, rfl⟩, h2⟩
  · rintro ⟨p, ⟨s, hs, rfl⟩, h2⟩
    exact ⟨s, hs, h2⟩

end FurtherProofs.SingularCube
