/-
Round circles in space, seen in the sphere, on which the moves of Kirby diagrams are tried.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.Crossing
import Canon.Lemmas.HandleCalculus.KirbyMove.DottedSlide
import Canon.Lemmas.HandleCalculus.KirbyMove.Examples

/-!
# Chains and rings of round circles

In space, a circle `a` in the plane `z = 0`, a circle `b` in the plane `y = 0` and a circle `c` in
the plane `z = 0` form a chain: `b` passes once through the discs of `a` and of `c`.  A small
circle in the plane `y = 0` touches the disc of `a` or crosses it twice.  The file does not use
the moves, so that it serves wherever they are defined.

* `HandleCalculus.PairWitness.chain`, `HandleCalculus.PairWitness.apart`,
  `HandleCalculus.PairWitness.around`: the diagrams.
* `HandleCalculus.PairWitness.chain_meets`, `HandleCalculus.PairWitness.around_touches`,
  `HandleCalculus.PairWitness.around_crosses_twice`: where the circles meet the discs.
-/

open scoped Manifold ContDiff
open Metric Real Kirby

noncomputable section

namespace HandleCalculus.PairWitness

open KirbyDiagram

/-- The circle of centre `(p, 0, 0)` and radius `r` in the plane `z = 0`. -/
def level (p r t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p + r * cos t, r * sin t, 0]

/-- The circle of centre `(p, 0, q)` and radius `r` in the plane `y = 0`. -/
def upright (p q r t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p + r * cos t, 0, q + r * sin t]

theorem contDiff_level (p r : ℝ) : ContDiff ℝ ∞ (level p r) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const

theorem contDiff_upright (p q r : ℝ) : ContDiff ℝ ∞ (upright p q r) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  · exact contDiff_const
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_sin)

theorem periodic_level (p r : ℝ) : Function.Periodic (level p r) (2 * π) := fun t => by
  simp [level]

theorem periodic_upright (p q r : ℝ) : Function.Periodic (upright p q r) (2 * π) := fun t => by
  simp [upright]

theorem hasDerivAt_level (p r t : ℝ) :
    HasDerivAt (level p r) !₂[r * -sin t, r * cos t, 0] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact ((hasDerivAt_cos t).const_mul r).const_add p
  · exact (hasDerivAt_sin t).const_mul r
  · exact hasDerivAt_const _ _

theorem hasDerivAt_upright (p q r t : ℝ) :
    HasDerivAt (upright p q r) !₂[r * -sin t, 0, r * cos t] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact ((hasDerivAt_cos t).const_mul r).const_add p
  · exact hasDerivAt_const _ _
  · exact ((hasDerivAt_sin t).const_mul r).const_add q

theorem deriv_level_ne_zero {p r : ℝ} (hr : r ≠ 0) (t : ℝ) : deriv (level p r) t ≠ 0 := by
  rw [(hasDerivAt_level p r t).deriv]
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  simp [hr] at h0 h1
  simpa [h0, h1] using Real.sin_sq_add_cos_sq t

theorem deriv_upright_ne_zero {p q r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    deriv (upright p q r) t ≠ 0 := by
  rw [(hasDerivAt_upright p q r t).deriv]
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [hr] at h0 h2
  simpa [h0, h2] using Real.sin_sq_add_cos_sq t

theorem level_injective {p r s t : ℝ} (hr : r ≠ 0) (h : level p r s = level p r t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  simp [level, hr] at h0 h1
  exact SlideWitness.exists_int_of_cos_sin h0 h1

theorem upright_injective {p q r s t : ℝ} (hr : r ≠ 0) (h : upright p q r s = upright p q r t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [upright, hr] at h0 h2
  exact SlideWitness.exists_int_of_cos_sin h0 h2

/-- A circle in the plane `y = 0` misses one in the plane `z = 0` when their points on the
common line differ. -/
theorem level_ne_upright {p r p' q r' : ℝ} (hr : r ≠ 0)
    (h : ∀ t, q + r' * sin t = 0 → p' + r' * cos t ≠ p + r ∧ p' + r' * cos t ≠ p - r) (s t : ℝ) :
    level p r s ≠ upright p' q r' t := by
  intro e
  have h0 := congrFun (congrArg WithLp.ofLp e) 0
  have h1 := congrFun (congrArg WithLp.ofLp e) 1
  have h2 := congrFun (congrArg WithLp.ofLp e) 2
  simp [level, upright, hr] at h0 h1 h2
  rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with hc | hc
  · exact (h t h2.symm).1 (by rw [← h0, hc, mul_one])
  · exact (h t h2.symm).2 (by rw [← h0, hc]; ring)

/-! ### The chain -/

/-- The three curves of the chain. -/
def chainCurve : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![level 0 1, upright 1 0 1, level 2 (1 / 2)]

/-- The chain in space. -/
def chain3 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Knot.Link.ofContDiff chainCurve
    (fun i => by fin_cases i <;> first | exact contDiff_level _ _ | exact contDiff_upright _ _ _)
    (fun i => by fin_cases i <;> first | exact periodic_level _ _ | exact periodic_upright _ _ _)
    (fun i t => by
      fin_cases i <;>
        first
        | exact deriv_level_ne_zero (by norm_num) t
        | exact deriv_upright_ne_zero (by norm_num) t)
    (fun i j s t h => by
      have hab : ∀ s t, level 0 1 s ≠ upright 1 0 1 t := level_ne_upright one_ne_zero fun t ht => by
        rw [zero_add, one_mul, Real.sin_eq_zero_iff_cos_eq] at ht
        rcases ht with hc | hc <;> rw [hc] <;> norm_num
      have hcb : ∀ s t, level 2 (1 / 2) s ≠ upright 1 0 1 t :=
        level_ne_upright (by norm_num) fun t ht => by
          rw [zero_add, one_mul, Real.sin_eq_zero_iff_cos_eq] at ht
          rcases ht with hc | hc <;> rw [hc] <;> norm_num
      have hac : ∀ s t, level 0 1 s ≠ level 2 (1 / 2) t := fun s t e => by
        have h0 := congrFun (congrArg WithLp.ofLp e) 0
        simp [level] at h0
        linarith [Real.cos_le_one s, Real.neg_one_le_cos t]
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, level_injective one_ne_zero h⟩
      · exact absurd h (hab s t)
      · exact absurd h (hac s t)
      · exact absurd h.symm (hab t s)
      · exact ⟨rfl, upright_injective one_ne_zero h⟩
      · exact absurd h.symm (hcb t s)
      · exact absurd h.symm (hac t s)
      · exact absurd h (hcb s t)
      · exact ⟨rfl, level_injective (by norm_num) h⟩)

/-- The chain in the sphere. -/
def chainLink : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 := chain3.toSphere

theorem chainLink_apply (i : Fin 3) (t : ℝ) : chainLink i t = Knot.stereoInv (chainCurve i t) :=
  rfl

theorem chainLink_one : chainLink 1 = Knot.stereoInv ∘ upright 1 0 1 := rfl

/-- A flat disc in the plane `z = 0`, in the sphere. -/
def levelDisc (p r : ℝ) (w : ℂ) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Knot.stereoInv (!₂[p, 0, 0] + r • flatPlane w)

theorem hasFDerivAt_level (p r : ℝ) (w : ℂ) :
    HasFDerivAt (fun w => !₂[p, 0, 0] + r • flatPlane w) (r • flatPlane) w :=
  ((r • flatPlane).hasFDerivAt).const_add _

theorem contMDiff_levelDisc (p r : ℝ) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (levelDisc p r) :=
  Knot.contMDiff_stereoInv.comp
    (contDiff_const.add ((r • flatPlane).contDiff)).contMDiff

theorem levelDisc_eq_comp (p r : ℝ) :
    levelDisc p r = Knot.stereoInv ∘ fun w => !₂[p, 0, 0] + r • flatPlane w :=
  rfl

theorem levelDisc_apply (p r : ℝ) (w : ℂ) :
    levelDisc p r w = Knot.stereoInv !₂[p + r * w.re, r * w.im, 0] := by
  rw [levelDisc, flatPlane_apply]
  congr 1
  ext i
  fin_cases i <;> simp

theorem levelDisc_exp (p r t : ℝ) :
    levelDisc p r (Complex.exp (t * Complex.I)) = Knot.stereoInv (level p r t) := by
  rw [levelDisc_apply]
  simp [level, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem levelDisc_injective {p r : ℝ} (hr : r ≠ 0) : Function.Injective (levelDisc p r) :=
  fun _ _ h => flatPlane_injective
    (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hr
      (add_left_cancel (Knot.stereoInv_injective h)))

/-- An immersed plane in space stays immersed in the sphere. -/
theorem mfderiv_stereoInv_comp_injective {F : ℂ → EuclideanSpace ℝ (Fin 3)}
    {L : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3))} {z : ℂ}
    (hF : HasFDerivAt F L z) (hL : Function.Injective L) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Knot.stereoInv ∘ F) z) := by
  rw [mfderiv_comp z (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    hF.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hF.fderiv]
  exact (Knot.mfderiv_stereoInv_injective _).comp hL

/-- In the sphere a velocity is tangent to a disc only if, in 4-space, it is so. -/
theorem velocity_notMem_range_of_coe {b : ℝ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {Δ : ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {s : ℝ} {z : ℂ}
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) b s) (hΔ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) Δ z)
    (h0 : b s = Δ z)
    (h4 : deriv (fun t => (b t : EuclideanSpace ℝ (Fin 4))) s ∉
      Set.range (fderiv ℝ (fun w => (Δ w : EuclideanSpace ℝ (Fin 4))) z)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) b s (1 : ℝ) ∉ Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Δ z) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rintro ⟨u, hu⟩
  apply h4
  have h1 : fderiv ℝ (fun t => (b t : EuclideanSpace ℝ (Fin 4))) s (1 : ℝ) =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → EuclideanSpace ℝ (Fin 4)) (b s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) b s (1 : ℝ)) := by
    have h := mfderiv_comp s (contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))
      (m := ∞) |>.mdifferentiableAt (by simp)) hb
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun φ => φ (1 : ℝ)) h
  have h2 : fderiv ℝ (fun w => (Δ w : EuclideanSpace ℝ (Fin 4))) z u =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → EuclideanSpace ℝ (Fin 4)) (Δ z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Δ z u) := by
    have h := mfderiv_comp z (contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))
      (m := ∞) |>.mdifferentiableAt (by simp)) hΔ
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun φ => φ u) h
  refine ⟨u, ?_⟩
  rw [← fderiv_apply_one_eq_deriv]
  refine (h2.trans ?_).trans h1.symm
  rw [hu, h0]

/-- One crossing that is transverse in 4-space gives linking number `1` or `-1`. -/
theorem sphereLinkingNumber_of_coe {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {a b : Fin n}
    (hab : b ≠ a) {Δ : ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hΔ : IsSpanningDisc L a Δ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {s : ℝ} (h0 : L b s = Δ z) (honly : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, L b t = Δ w → w = z)
    (h4 : deriv (fun t => (L b t : EuclideanSpace ℝ (Fin 4))) s ∉
      Set.range (fderiv ℝ (fun w => (Δ w : EuclideanSpace ℝ (Fin 4))) z)) :
    L.sphereLinkingNumber b a = 1 ∨ L.sphereLinkingNumber b a = -1 :=
  DiscCrossing.sphereLinkingNumber_eq_one_or_neg_one L hab hΔ.1 hΔ.2.2.1 hΔ.2.2.2 hz h0 honly
    (velocity_notMem_range_of_coe ((L.contMDiff b).mdifferentiableAt (by simp))
      (hΔ.1.mdifferentiableAt (by simp)) h0 h4)

theorem mfderiv_levelDisc_injective {p r : ℝ} (hr : r ≠ 0) (w : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (levelDisc p r) w) := by
  rw [levelDisc_eq_comp]
  exact mfderiv_stereoInv_comp_injective (hasFDerivAt_level p r w)
    ((smul_right_injective (EuclideanSpace ℝ (Fin 3)) hr).comp flatPlane_injective)

/-- A curve with an upward or downward velocity crosses a flat disc transversally. -/
theorem transverse {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} {v : (EuclideanSpace ℝ (Fin 3))}
    (hv : HasDerivAt γ v s) (hv2 : v 2 ≠ 0)
    {p r : ℝ} {z : ℂ} (h0 : Knot.stereoInv (γ s) = levelDisc p r z) :
    deriv (fun t => (Knot.stereoInv (γ t) : EuclideanSpace ℝ (Fin 4))) s ∉
      Set.range (fderiv ℝ (fun w => (levelDisc p r w : EuclideanSpace ℝ (Fin 4))) z) := by
  have hΨ : ∀ x, HasFDerivAt (fun x => (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (fun x => (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))) x) x := fun x =>
    (Knot.contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
  have h1 := (hΨ (γ s)).comp_hasDerivAt s hv
  have h2 := (hΨ _).comp z (hasFDerivAt_level p r z)
  simp only [Function.comp_def] at h1 h2
  rintro ⟨u, hu⟩
  erw [h1.deriv, h2.fderiv] at hu
  rw [Knot.stereoInv_injective h0] at hu
  have h3 : (r • flatPlane) u = v := Knot.fderiv_coe_stereoInv_injective _ hu
  apply hv2
  rw [← h3]
  simp [flatPlane_apply]

/-- The flat discs of the first and of the last circle of the chain. -/
theorem isSpanningDisc_chain :
    IsSpanningDisc chainLink 0 (levelDisc 0 1) ∧
      IsSpanningDisc chainLink 2 (levelDisc 2 (1 / 2)) :=
  ⟨⟨contMDiff_levelDisc _ _, (levelDisc_injective one_ne_zero).injOn,
      fun w _ => mfderiv_levelDisc_injective one_ne_zero w,
      fun t => (levelDisc_exp _ _ t).trans rfl⟩,
    ⟨contMDiff_levelDisc _ _, (levelDisc_injective (by norm_num)).injOn,
      fun w _ => mfderiv_levelDisc_injective (by norm_num) w,
      fun t => (levelDisc_exp _ _ t).trans rfl⟩⟩

/-- The middle circle meets each of the two discs once, at its centre. -/
theorem chain_meets :
    (chainLink 1 π = levelDisc 0 1 0 ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, chainLink 1 t = levelDisc 0 1 w → w = 0) ∧
    (chainLink 1 0 = levelDisc 2 (1 / 2) 0 ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, chainLink 1 t = levelDisc 2 (1 / 2) w → w = 0) := by
  have key : ∀ {p r : ℝ}, r ≠ 0 → ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t,
      chainLink 1 t = levelDisc p r w →
      w.im = 0 ∧ p + r * w.re = 1 + cos t ∧ (cos t = 1 ∨ cos t = -1) ∧ |w.re| ≤ 1 := by
    intro p r hr w hw t h
    rw [chainLink_apply, levelDisc_apply] at h
    have h' := Knot.stereoInv_injective h
    have h0 := congrFun (congrArg WithLp.ofLp h') 0
    have h1 := congrFun (congrArg WithLp.ofLp h') 1
    have h2 := congrFun (congrArg WithLp.ofLp h') 2
    simp [chainCurve, upright, hr] at h0 h1 h2
    exact ⟨h1, h0.symm, Real.sin_eq_zero_iff_cos_eq.1 h2,
      (Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw)⟩
  refine ⟨⟨?_, fun w hw t h => ?_⟩, ⟨?_, fun w hw t h => ?_⟩⟩
  · rw [chainLink_apply, levelDisc_apply]
    simp [chainCurve, upright]
  · obtain ⟨hi, hre, hc | hc, hb⟩ := key one_ne_zero w hw t h <;> rw [hc] at hre <;>
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    · linarith
    · exact Complex.ext (by norm_num at hre; simpa using hre) (by simpa using hi)
  · rw [chainLink_apply, levelDisc_apply]
    simp [chainCurve, upright]
    norm_num
  · obtain ⟨hi, hre, hc | hc, hb⟩ := key (by norm_num) w hw t h <;> rw [hc] at hre <;>
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    · exact Complex.ext (by norm_num at hre; simpa using hre) (by simpa using hi)
    · linarith

/-- The last circle misses the disc of the first. -/
theorem chain_miss (t : ℝ) : chainLink 2 t ∉ levelDisc 0 1 '' closedBall 0 1 := by
  rintro ⟨w, hw, h⟩
  rw [chainLink_apply, levelDisc_apply] at h
  have h0 := congrFun (congrArg WithLp.ofLp (Knot.stereoInv_injective h)) 0
  simp [chainCurve, level] at h0
  have hb := (le_abs_self w.re).trans
    ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
  linarith [Real.neg_one_le_cos t]

/-- The middle circle crosses the two discs transversally. -/
theorem chain_transverse :
    deriv (fun t => (chainLink 1 t : EuclideanSpace ℝ (Fin 4))) π ∉
      Set.range (fderiv ℝ (fun w => (levelDisc 0 1 w : EuclideanSpace ℝ (Fin 4))) 0) ∧
    deriv (fun t => (chainLink 1 t : EuclideanSpace ℝ (Fin 4))) 0 ∉
      Set.range (fderiv ℝ (fun w => (levelDisc 2 (1 / 2) w : EuclideanSpace ℝ (Fin 4))) 0) := by
  obtain ⟨⟨h1, -⟩, h2, -⟩ := chain_meets
  rw [chainLink_one] at h1 h2 ⊢
  exact ⟨transverse (hasDerivAt_upright 1 0 1 π) (by simp) h1,
    transverse (hasDerivAt_upright 1 0 1 0) (by simp) h2⟩

/-- The middle circle links the last one once. -/
theorem sphereLinkingNumber_chain :
    chainLink.sphereLinkingNumber 1 2 = 1 ∨ chainLink.sphereLinkingNumber 1 2 = -1 :=
  sphereLinkingNumber_of_coe chainLink (by decide) isSpanningDisc_chain.2
    (mem_ball_self one_pos) chain_meets.2.1 chain_meets.2.2 chain_transverse.2

/-- The chain with a dot on the first circle, framings `a` and `f` on the others. -/
def chain (a f : ℤ) : KirbyDiagram where
  numComponents := 3
  link := ⟨chainLink, ![0, a, f]⟩
  dotted := {(0 : Fin 3)}
  framing_dotted := fun i (hi : i = 0) => hi ▸ rfl
  exists_discs := ⟨fun _ => levelDisc 0 1, fun i (hi : i = 0) => hi ▸ isSpanningDisc_chain.1,
    fun i (hi : i = 0) j (hj : j = 0) hne => absurd (hi.trans hj.symm) hne⟩

/-- The index of the last circle. -/
def lastOne : Fin 1 ↪ Fin 3 := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The index of the middle circle. -/
def middleOne : Fin 1 ↪ Fin 3 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The second of two indices. -/
def secondOne : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The indices of the first and the last circle. -/
def ends : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩

/-- The last circle alone, with framing `f`. -/
def lastCircle (f : ℤ) : KirbyDiagram := ofUndotted ⟨chainLink.sublink lastOne, fun _ => f⟩

/-- The middle circle alone, with framing `f`. -/
def middleCircle (f : ℤ) : KirbyDiagram := ofUndotted ⟨chainLink.sublink middleOne, fun _ => f⟩

/-- The first and the last circle, which lie apart, without dots. -/
def apart (a f : ℤ) : KirbyDiagram := ofUndotted ⟨chainLink.sublink ends, ![a, f]⟩

/-- The index of a circle of the chain is read off any of its points. -/
theorem index_eq {i j : Fin 3} (h : chainLink i = chainLink j) : i = j :=
  (chainLink.injective (congrFun h 0)).1

/-! ### A circle round the rim or across the disc -/

/-- The great circle and the circle of centre `(0, 0, q)` and radius `r < 1` in the plane
`y = 0`. -/
def aroundCurve (q r : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := ![level 0 1, upright 0 q r]

/-- The two circles in space, for `0 < r < 1`. -/
def around3 (q r : ℝ) (hr : 0 < r) (hr1 : r < 1) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Knot.Link.ofContDiff (aroundCurve q r)
    (fun i => by fin_cases i <;> first | exact contDiff_level _ _ | exact contDiff_upright _ _ _)
    (fun i => by fin_cases i <;> first | exact periodic_level _ _ | exact periodic_upright _ _ _)
    (fun i t => by
      fin_cases i
      · exact deriv_level_ne_zero one_ne_zero t
      · exact deriv_upright_ne_zero hr.ne' t)
    (fun i j s t h => by
      have hab : ∀ s t, level 0 1 s ≠ upright 0 q r t := level_ne_upright one_ne_zero fun t _ => by
        constructor <;> nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, level_injective one_ne_zero h⟩
      · exact absurd h (hab s t)
      · exact absurd h.symm (hab t s)
      · exact ⟨rfl, upright_injective hr.ne' h⟩)

/-- The two circles with a dot on the great one and framing `f` on the other. -/
def around (q r : ℝ) (hr : 0 < r) (hr1 : r < 1) (f : ℤ) : KirbyDiagram where
  numComponents := 2
  link := ⟨(around3 q r hr hr1).toSphere, ![0, f]⟩
  dotted := {(0 : Fin 2)}
  framing_dotted := fun i (hi : i = 0) => hi ▸ rfl
  exists_discs := ⟨fun _ => levelDisc 0 1, fun i (hi : i = 0) => hi ▸
      ⟨contMDiff_levelDisc _ _, (levelDisc_injective one_ne_zero).injOn,
        fun w _ => mfderiv_levelDisc_injective one_ne_zero w,
        fun t => (levelDisc_exp _ _ t).trans rfl⟩,
    fun i (hi : i = 0) j (hj : j = 0) hne => absurd (hi.trans hj.symm) hne⟩

/-- The flat disc of the small circle, in the plane `y = 0`. -/
def uprightDisc (q r : ℝ) (w : ℂ) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Knot.stereoInv !₂[r * w.re, 0, q + r * w.im]

/-- The two circles are unlinked: the small one bounds a disc inside the great one. -/
theorem sphereLinkingNumber_around (q r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    (around3 q r hr hr1).toSphere.sphereLinkingNumber 0 1 = 0 := by
  refine Knot.Link.sphereLinkingNumber_eq_zero_of_disc _ 0 1 (d := uprightDisc q r) ?_
    (fun t => ?_) fun w hw ⟨t, ht⟩ => ?_
  · refine Knot.contMDiff_stereoInv.comp (ContDiff.contMDiff ?_)
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.mul Complex.reCLM.contDiff
    · exact contDiff_const
    · exact contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)
  · show _ = Knot.stereoInv (upright 0 q r t)
    simp [uprightDisc, upright, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · have h := Knot.stereoInv_injective
      (show Knot.stereoInv (level 0 1 t) = Knot.stereoInv !₂[r * w.re, 0, q + r * w.im] from ht)
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [level] at h0 h1
    have hb := abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with hc | hc <;> rw [hc] at h0 <;> nlinarith

/-- With `q = r = 1 / 4` the small circle meets the disc in its centre alone, where it touches
it. -/
theorem around_touches :
    (around (1 / 4) (1 / 4) (by norm_num) (by norm_num) 0).link.toLink (1 : Fin 2) (-(π / 2)) =
        levelDisc 0 1 0 ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t,
        (around (1 / 4) (1 / 4) (by norm_num) (by norm_num) 0).link.toLink (1 : Fin 2) t =
          levelDisc 0 1 w → w = 0 := by
  refine ⟨?_, fun w _ t h => ?_⟩
  · show Knot.stereoInv (upright 0 (1 / 4) (1 / 4) (-(π / 2))) = _
    rw [levelDisc_apply]
    simp [upright]
  · rw [levelDisc_apply] at h
    have h' := Knot.stereoInv_injective
      (show Knot.stereoInv (upright 0 (1 / 4) (1 / 4) t) = _ from h)
    have h0 := congrFun (congrArg WithLp.ofLp h') 0
    have h1 := congrFun (congrArg WithLp.ofLp h') 1
    have h2 := congrFun (congrArg WithLp.ofLp h') 2
    simp [upright] at h0 h1 h2
    have hc : cos t = 0 := by
      have hs : sin t = -1 := by linarith
      nlinarith [Real.sin_sq_add_cos_sq t]
    exact Complex.ext (by rw [← h0, hc]; simp) (by simpa using h1.symm)

/-- With `q = 0`, `r = 1 / 2` the small circle crosses the disc transversally, there at `1 / 2`,
and a second time at `-1 / 2`. -/
theorem around_crosses_twice :
    (around 0 (1 / 2) (by norm_num) (by norm_num) 0).link.toLink (1 : Fin 2) 0 =
        levelDisc 0 1 (1 / 2 : ℝ) ∧
      (around 0 (1 / 2) (by norm_num) (by norm_num) 0).link.toLink (1 : Fin 2) π =
        levelDisc 0 1 (-(1 / 2) : ℝ) ∧
      deriv (fun t => (Knot.stereoInv (upright 0 0 (1 / 2) t) : EuclideanSpace ℝ (Fin 4))) 0 ∉
        Set.range (fderiv ℝ (fun w => (levelDisc 0 1 w : EuclideanSpace ℝ (Fin 4)))
          (1 / 2 : ℝ)) := by
  have h0 : Knot.stereoInv (upright 0 0 (1 / 2) 0) = levelDisc 0 1 (1 / 2 : ℝ) := by
    rw [levelDisc_apply]
    simp [upright]
  have h1 : Knot.stereoInv (upright 0 0 (1 / 2) π) = levelDisc 0 1 (-(1 / 2) : ℝ) := by
    rw [levelDisc_apply]
    simp [upright]
  exact ⟨h0, h1, transverse (hasDerivAt_upright 0 0 _ 0) (by simp) h0⟩

end HandleCalculus.PairWitness

end
