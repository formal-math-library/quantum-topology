/-
Loops of linear automorphisms of three-space are deformed to turns about the vertical axis.
-/
import Canon.Lemmas.Analysis.LineSection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Loops of linear automorphisms of three-space

A smooth loop `A t` of automorphisms of `ℝ³`, equal to the identity for `t` near and outside the
ends of `[0, 1]`, is deformed through such loops to the loop of rotations about the vertical axis
by the angles `2 π k θ t`, for an integer `k`.  First the image of the axis is moved back to the
axis: the orbit of the axis misses a line, and the space without a closed half-line is star
shaped.  Then a shear makes the plane invariant, and there the logarithm of the first column
gives the number of turns.

## Main results

* `FoamCat.exists_loop_homotopy_fix`: a loop is deformed to one fixing a unit vector.
* `FoamCat.exists_loop_homotopy_verticalTurn`: the deformation to the turns.
-/

open Set Function Filter Module
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FoamCat

section Turn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rotation in the plane of the unit vectors `a` and `b` taking `a` to `b`. -/
def turnTo (a b : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (2 / ‖a + b‖ ^ 2) • (innerSL ℝ (a + b)).smulRight (a + b)
    + (2 : ℝ) • (innerSL ℝ a).smulRight b

/-- The value of the rotation from `a` to `b`. -/
theorem turnTo_apply (a b x : E) : turnTo a b x =
    x - (2 / ‖a + b‖ ^ 2 * ⟪a + b, x⟫) • (a + b) + (2 * ⟪a, x⟫) • b := by
  simp [turnTo, smul_smul, inner_add_left]

/-- The rotation from `a` to `b` takes `a` to `b`. -/
theorem turnTo_apply_self {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a + b ≠ 0) :
    turnTo a b a = b := by
  have hn := norm_ne_zero_iff.2 hab
  have e : ‖a + b‖ ^ 2 = 2 * ⟪a + b, a⟫ := by
    rw [norm_add_sq_real, ha, hb, inner_add_left, real_inner_self_eq_norm_sq, ha,
      real_inner_comm b a]
    ring
  have e1 : 2 / ‖a + b‖ ^ 2 * ⟪a + b, a⟫ = 1 := by
    rw [div_mul_eq_mul_div, ← e, div_self (pow_ne_zero 2 hn)]
  rw [turnTo_apply, e1, real_inner_self_eq_norm_sq, ha]
  module

/-- The rotations from `a` to `b` and back are inverse. -/
theorem turnTo_turnTo {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a + b ≠ 0) (x : E) :
    turnTo b a (turnTo a b x) = x := by
  have hn : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hab)
  set c : ℝ := ⟪a, b⟫ with hc
  set p : ℝ := ⟪a, x⟫ with hp
  set m : ℝ := 2 / ‖a + b‖ ^ 2 * ⟪a + b, x⟫ with hm
  have hS : ‖a + b‖ ^ 2 = 2 + 2 * c := by rw [norm_add_sq_real, ha, hb]; ring
  have hcc : 2 + 2 * c ≠ 0 := hS ▸ hn
  have h1c : 1 + c ≠ 0 := fun h => hcc (by linarith)
  have hm' : m * (1 + c) = ⟪a, x⟫ + ⟪b, x⟫ := by
    rw [hm, hS, inner_add_left, show 2 + 2 * c = 2 * (1 + c) by ring]
    field_simp
  have hb' : ⟪b, turnTo a b x⟫ = p := by
    rw [turnTo_apply, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hb,
      real_inner_comm a b]
    linear_combination -hm'
  have hab' : ⟪a + b, turnTo a b x⟫ = (2 * p - m) * (1 + c) := by
    rw [inner_add_left, hb', turnTo_apply, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      ha]
    ring
  have e : 2 / ‖a + b‖ ^ 2 * ((2 * p - m) * (1 + c)) = 2 * p - m := by
    rw [hS, show 2 + 2 * c = 2 * (1 + c) by ring]
    field_simp
  rw [turnTo_apply b a, add_comm b a, hab', e, hb', turnTo_apply]
  module

/-- The rotation from `b` to `b` is the identity. -/
theorem turnTo_self {b : E} (hb : ‖b‖ = 1) : turnTo b b = ContinuousLinearMap.id ℝ E := by
  refine ContinuousLinearMap.ext fun x => ?_
  have e : ‖b + b‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq, hb]
    norm_num
  rw [turnTo_apply, e, inner_add_left, ContinuousLinearMap.id_apply]
  module

variable [FiniteDimensional ℝ E]

/-- The rotations depend smoothly on the two vectors, where these are not opposite. -/
theorem contDiff_turnTo {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {a b : W → E}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hab : ∀ w, a w + b w ≠ 0) :
    ContDiff ℝ ∞ fun w => turnTo (a w) (b w) := by
  refine contDiff_clm_apply_iff.2 fun x => ?_
  simp only [turnTo_apply]
  exact ((contDiff_const.sub ((((contDiff_const.div ((ha.add hb).norm_sq ℝ))
    fun w => pow_ne_zero 2 (norm_ne_zero_iff.2 (hab w))).mul
    ((ha.add hb).inner ℝ contDiff_const)).smul (ha.add hb))).add
    ((contDiff_const.mul (ha.inner ℝ contDiff_const)).smul hb))

/-- A smooth loop of automorphisms is deformed, through loops of automorphisms that are the
identity wherever it is, to a loop of automorphisms fixing a given unit vector. -/
theorem exists_loop_homotopy_fix (hE : 2 < finrank ℝ E) {A : ℝ → E →L[ℝ] E}
    (hA : ContDiff ℝ ∞ A) (hbij : ∀ t, Bijective (A t)) {t₀ : ℝ}
    (h1 : A t₀ = ContinuousLinearMap.id ℝ E) {e : E} (he : ‖e‖ = 1) :
    ∃ H : ℝ → ℝ → E →L[ℝ] E, ContDiff ℝ ∞ (uncurry H) ∧ (∀ s t, Bijective (H s t)) ∧
      (∀ s ≤ 0, H s = A) ∧ (∀ s, 1 ≤ s → H s = H 1) ∧
      (∀ s t, A t = ContinuousLinearMap.id ℝ E → H s t = ContinuousLinearMap.id ℝ E) ∧
      ∀ t, H 1 t e = e := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  have hv : ContDiff ℝ ∞ fun t => A t e := hA.clm_apply contDiff_const
  -- a line missing the orbit of `e`
  obtain ⟨b, hb, hbv⟩ : ∃ b : E, ‖b‖ = 1 ∧ ∀ t (r : ℝ), A t e ≠ r • b := by
    have hf : ContDiff ℝ 1 fun q : ℝ × ℝ => q.1 • A q.2 e :=
      (contDiff_fst.smul (hv.comp contDiff_snd)).of_le (by exact_mod_cast le_top)
    obtain ⟨q, hq⟩ := (hf.dense_compl_range_of_finrank_lt_finrank
      (by rw [finrank_prod, finrank_self]; exact hE)).nonempty
    have hq0 : q ≠ 0 := fun h => hq ⟨(0, 0), by simp [h]⟩
    refine ⟨‖q‖⁻¹ • q, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq0)],
      fun t r h => ?_⟩
    rw [smul_smul] at h
    by_cases hr : r * ‖q‖⁻¹ = 0
    · rw [hr, zero_smul] at h
      exact he0 ((hbij t).1 (h.trans (map_zero (A t)).symm))
    · exact hq ⟨((r * ‖q‖⁻¹)⁻¹, t), by simp only [h]; exact inv_smul_smul₀ hr q⟩
  let X : Set E := {v | ∀ r : ℝ, 0 ≤ r → v ≠ -r • b}
  have hXe : ∀ t, A t e ∈ X := fun t r _ => hbv t (-r)
  have hX0 : ∀ v ∈ X, v ≠ 0 := fun v hv' => by simpa using hv' 0 le_rfl
  have hXb : ∀ v ∈ X, ‖v‖⁻¹ • v + b ≠ 0 := fun v hv' h => hv' ‖v‖ (norm_nonneg v) <| by
    rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h,
      smul_inv_smul₀ (norm_ne_zero_iff.2 (hX0 v hv'))]
  have hseg : ∀ v ∈ X, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • v + τ • b ∈ X := fun v hv' τ hτ r hr h => by
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · have h2 : (1 + r) • b = 0 := by
        simp only [sub_self, zero_smul, zero_add, one_smul] at h
        rw [add_smul, one_smul]
        nth_rw 1 [h]
        module
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact hr.not_gt ((lt_add_of_pos_left _ zero_lt_one).trans_eq h3)
      · simp [h3] at hb
    · refine hv' ((r + τ) / (1 - τ)) (div_nonneg (add_nonneg hr hτ.1) (sub_pos.2 hlt).le) ?_
      apply smul_right_injective E (sub_pos.2 hlt).ne'
      show (1 - τ) • v = (1 - τ) • (-((r + τ) / (1 - τ)) • b)
      rw [smul_smul, mul_neg, mul_div_cancel₀ _ (sub_pos.2 hlt).ne', eq_sub_of_add_eq h]
      module
  -- the scaled rotations taking `v` to `b` and back
  let M : E → E →L[ℝ] E := fun v => ‖v‖⁻¹ • turnTo (‖v‖⁻¹ • v) b
  let N : E → E →L[ℝ] E := fun v => ‖v‖ • turnTo b (‖v‖⁻¹ • v)
  have hunit : ∀ v ∈ X, ‖‖v‖⁻¹ • v‖ = 1 := fun v hv' => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hX0 v hv'))]
  have hNM : ∀ v ∈ X, ∀ x, N v (M v x) = x := fun v hv' x => by
    simp [M, N, map_smul, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hX0 v hv')),
      turnTo_turnTo (hunit v hv') hb (hXb v hv')]
  have hMN : ∀ v ∈ X, ∀ x, M v (N v x) = x := fun v hv' x => by
    simp [M, N, map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hX0 v hv')),
      turnTo_turnTo hb (hunit v hv') (by rw [add_comm]; exact hXb v hv')]
  have hMv : ∀ v ∈ X, M v v = b := fun v hv' => by
    have h := turnTo_apply_self (hunit v hv') hb (hXb v hv')
    rw [map_smul] at h
    simpa [M] using h
  let τ : ℝ → ℝ := fun s => 1 - Real.smoothTransition s
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.sub Real.smoothTransition.contDiff
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one s), sub_le_self _ (Real.smoothTransition.nonneg s)⟩
  let w : E → ℝ → E := fun v s => (1 - τ s) • v + τ s • b
  have hwX : ∀ v ∈ X, ∀ s, w v s ∈ X := fun v hv' s => hseg v hv' (τ s) (hτI s)
  have heX : e ∈ X := by simpa [h1] using hXe t₀
  let H : ℝ → ℝ → E →L[ℝ] E := fun s t => (N (w e s)).comp ((M (w (A t e) s)).comp (A t))
  have hsm : ∀ (c : ℝ → E), ContDiff ℝ ∞ c → (∀ t, c t ∈ X) →
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => M (w (c q.2) q.1)) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => N (w (c q.2) q.1)) := fun c hc hcX => by
    have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => w (c q.2) q.1 :=
      ((contDiff_const.sub (hτ.comp contDiff_fst)).smul (hc.comp contDiff_snd)).add
        ((hτ.comp contDiff_fst).smul contDiff_const)
    have hwX' : ∀ q : ℝ × ℝ, w (c q.2) q.1 ∈ X := fun q => hwX _ (hcX q.2) q.1
    have hn : ContDiff ℝ ∞ fun q : ℝ × ℝ => ‖w (c q.2) q.1‖ :=
      hw.norm ℝ fun q => hX0 _ (hwX' q)
    have hn' := hn.inv fun q => norm_ne_zero_iff.2 (hX0 _ (hwX' q))
    exact ⟨hn'.smul (contDiff_turnTo (hn'.smul hw) contDiff_const fun q => hXb _ (hwX' q)),
      hn.smul (contDiff_turnTo contDiff_const (hn'.smul hw)
        fun q => by rw [add_comm]; exact hXb _ (hwX' q))⟩
  refine ⟨H, ((hsm _ contDiff_const fun _ => heX).2).clm_comp
    (((hsm _ hv hXe).1).clm_comp (hA.comp contDiff_snd)), fun s t => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s t ht => ?_, fun t => ?_⟩
  · exact ((bijective_iff_has_inverse.2 ⟨M (w e s), hMN _ (hwX e heX s), hNM _ (hwX e heX s)⟩).comp
      (bijective_iff_has_inverse.2
        ⟨N (w (A t e) s), hNM _ (hwX _ (hXe t) s), hMN _ (hwX _ (hXe t) s)⟩)).comp (hbij t)
  · refine funext fun t => ?_
    simp [H, M, N, w, τ, Real.smoothTransition.zero_of_nonpos hs, hb, turnTo_self hb]
  · refine funext fun t => ?_
    simp [H, w, τ, Real.smoothTransition.one_of_one_le hs]
  · refine ContinuousLinearMap.ext fun x => ?_
    simp only [H, ht, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    exact hNM _ (hwX e heX s) x
  · simp only [H, w, τ, Real.smoothTransition.one, sub_self, sub_zero, one_smul, zero_smul,
      add_zero, ContinuousLinearMap.comp_apply, hMv _ (hXe t)]
    conv_lhs => rw [← hMv e heX]
    exact hNM e heX e

end Turn

section Plane

/-- The linear map of space which fixes the vertical axis pointwise, keeps the horizontal plane,
and there takes the two basis vectors to `u` and `w`. -/
def planarMap (u w : ℂ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (!₂[u.re, u.im, 0]) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (!₂[w.re, w.im, 0]) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (!₂[0, 0, 1])

/-- The rotation of space about the vertical axis by the angle `a`. -/
def verticalTurn (a : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  planarMap (Complex.exp (a * Complex.I)) (Complex.exp (a * Complex.I) * Complex.I)

/-- The horizontal part of the value of a planar map. -/
theorem planarMap_apply (u w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    planarMap u w x = !₂[(x 0 • u + x 1 • w).re, (x 0 • u + x 1 • w).im, x 2] := by
  ext i
  fin_cases i <;> simp [planarMap]

/-- The value of a vertical turn. -/
theorem verticalTurn_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    verticalTurn a x =
      !₂[x 0 * Real.cos a - x 1 * Real.sin a, x 0 * Real.sin a + x 1 * Real.cos a, x 2] := by
  rw [verticalTurn, planarMap_apply]
  ext i
  fin_cases i <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; exact rfl

/-- The turn by the angle zero is the identity. -/
@[simp] theorem verticalTurn_zero :
    verticalTurn 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [verticalTurn_apply]
  ext i
  fin_cases i <;> simp

/-- A full number of turns is the identity. -/
theorem verticalTurn_two_pi_mul_int (k : ℤ) : verticalTurn (2 * Real.pi * k) =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [verticalTurn_apply, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) from mul_comm _ _,
    Real.cos_int_mul_two_pi, show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_int_mul_pi]
  ext i
  fin_cases i <;> simp

/-- A planar map whose first column `u` does not vanish and whose second is `u z` with `z` off
the real line is bijective. -/
theorem bijective_planarMap {u z : ℂ} (hu : u ≠ 0) (hz : z.im ≠ 0) :
    Bijective (planarMap u (u * z)) := by
  have hi : Injective (planarMap u (u * z)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [planarMap_apply] at hx
    have h0 := congrArg (· 0) hx
    have h1 := congrArg (· 1) hx
    have h2 := congrArg (· 2) hx
    simp only [PiLp.zero_apply] at h0 h1 h2
    have hc : ((x 0 : ℂ) + x 1 * z) * u = 0 := by
      refine Complex.ext ?_ ?_ <;> simp at h0 h1 ⊢ <;> linarith
    have hc' := (mul_eq_zero.1 hc).resolve_right hu
    have e1 : x 1 = 0 := by
      have := congrArg Complex.im hc'
      simpa [hz] using this
    have e0 : x 0 = 0 := by simpa [e1] using congrArg Complex.re hc'
    ext i
    fin_cases i <;> simp [e0, e1]; simpa using h2
  exact ⟨hi, LinearMap.injective_iff_surjective
    (f := (planarMap u (u * z)).toLinearMap) |>.1 hi⟩

/-- Planar maps depend smoothly on their columns. -/
theorem contDiff_planarMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {u w : W → ℂ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ fun q => planarMap (u q) (w q) := by
  refine contDiff_clm_apply_iff.2 fun x => contDiff_euclidean.2 fun i => ?_
  have hc : ContDiff ℝ ∞ fun q => x 0 • u q + x 1 • w q :=
    ((contDiff_const (c := x 0)).smul hu).add ((contDiff_const (c := x 1)).smul hw)
  simp only [planarMap_apply]
  fin_cases i
  · exact Complex.reCLM.contDiff.comp hc
  · exact Complex.imCLM.contDiff.comp hc
  · exact contDiff_const

/-- A linear map fixing the vertical axis pointwise and keeping the horizontal levels is planar. -/
theorem eq_planarMap {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (he : A (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1) (h2 : ∀ x, A x 2 = x 2) :
    A = planarMap ⟨A (EuclideanSpace.single 0 1) 0, A (EuclideanSpace.single 0 1) 1⟩
      ⟨A (EuclideanSpace.single 1 1) 0, A (EuclideanSpace.single 1 1) 1⟩ := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
      x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have h := congrArg A hx
  rw [map_add, map_add, map_smul, map_smul, map_smul, he] at h
  rw [planarMap_apply]
  ext i
  fin_cases i
  · simpa using congrArg (· 0) h
  · simpa using congrArg (· 1) h
  · simpa using h2 x

/-- The smooth logarithm of a nowhere vanishing function which is `1` on an open interval is
constant there. -/
theorem eq_of_exp_eq_one {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (h : ∀ t ∈ I, Complex.exp (F t) = 1) {s t : ℝ} (hs : s ∈ I)
    (ht : t ∈ I) : F s = F t := by
  refine hI.is_const_of_deriv_eq_zero hIc (hF.differentiable (by simp)).differentiableOn
    (fun x hx => ?_) hs ht
  have h1 : HasDerivAt (fun y => Complex.exp (F y)) (Complex.exp (F x) * deriv F x) x :=
    (hF.differentiable (by simp) x).hasDerivAt.cexp
  have h2 : HasDerivAt (fun y => Complex.exp (F y)) 0 x :=
    (hasDerivAt_const x (1 : ℂ)).congr_of_eventuallyEq (eventually_of_mem (hI.mem_nhds hx) h)
  simpa [h x hx] using h1.unique h2

/-- Two deformations, the second starting where the first stops, are run one after the other. -/
theorem exists_homotopy_trans {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H₁ H₂ : ℝ → W → F}
    (h₁ : ContDiff ℝ ∞ (uncurry H₁)) (h₂ : ContDiff ℝ ∞ (uncurry H₂))
    (e₁ : ∀ s, 1 ≤ s → H₁ s = H₁ 1) (e₂ : ∀ s ≤ 0, H₂ s = H₁ 1) :
    ∃ H : ℝ → W → F, ContDiff ℝ ∞ (uncurry H) ∧ (∀ s ≤ 0, H s = H₁ (3 * s)) ∧
      (∀ s, 1 ≤ s → H s = H₂ (3 * s - 2)) ∧ ∀ s, ∃ s', H s = H₁ s' ∨ H s = H₂ s' := by
  classical
  refine ⟨fun s => if s ≤ 1 / 2 then H₁ (3 * s) else H₂ (3 * s - 2), ?_,
    fun s hs => if_pos (show s ≤ 1 / 2 from hs.trans (by norm_num)),
    fun s hs => if_neg (show ¬ s ≤ 1 / 2 from (lt_of_lt_of_le (by norm_num) hs).not_ge), fun s =>
        ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun q => ?_
    rcases lt_or_ge q.1 (2 / 3) with hq | hq
    · refine (h₁.comp (((contDiff_const (c := (3 : ℝ))).mul contDiff_fst).prodMk
        contDiff_snd)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hq] with p hp
      by_cases hp' : p.1 ≤ 1 / 2
      · simp only [uncurry, hp', if_true, Function.comp_apply]
      · simp only [uncurry, hp', if_false, Function.comp_apply]
        rw [e₁ (3 * p.1) (by linarith), e₂ (3 * p.1 - 2) (by linarith)]
    · refine (h₂.comp ((((contDiff_const (c := (3 : ℝ))).mul contDiff_fst).sub
        (contDiff_const (c := (2 : ℝ)))).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (1 / 2 : ℝ) < q.1 from lt_of_lt_of_le (by norm_num) hq)] with p hp
      simp only [uncurry, not_le.2 hp, if_false, Function.comp_apply]
  · by_cases hs : s ≤ 1 / 2
    · exact ⟨3 * s, Or.inl (if_pos hs)⟩
    · exact ⟨3 * s - 2, Or.inr (if_neg hs)⟩

/-- A loop fixing the vertical axis is sheared to one that keeps the horizontal levels too. -/
theorem exists_loop_homotopy_shear
    {A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hA : ContDiff ℝ ∞ A)
    (hbij : ∀ t, Bijective (A t))
    (he : ∀ t, A t (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1) :
    ∃ H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (uncurry H) ∧ (∀ s t, Bijective (H s t)) ∧ (∀ s ≤ 0, H s = A) ∧
      (∀ s, 1 ≤ s → H s = H 1) ∧
      (∀ s t, A t = ContinuousLinearMap.id ℝ _ → H s t = ContinuousLinearMap.id ℝ _) ∧
      (∀ t, H 1 t (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1) ∧
      ∀ t x, H 1 t x 2 = x 2 := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with hedef
  set pr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let u : ℝ → ℝ := Real.smoothTransition
  let H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun s t => A t - u s • (pr.comp (A t) - pr).smulRight e
  have hHa : ∀ s t x, H s t x = A t x - (u s * (A t x 2 - x 2)) • e := fun s t x => by
    simp [H, pr, smul_smul]
  have he2 : e 2 = 1 := by simp [hedef]
  refine ⟨H, ?_, fun s t => ?_, fun s hs => funext fun t => ?_, fun s hs => funext fun t => ?_,
    fun s t ht => ?_, fun t => ?_, fun t x => ?_⟩
  · refine contDiff_clm_apply_iff.2 fun x => ?_
    simp only [uncurry_def, hHa]
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.2 x :=
      (hA.comp contDiff_snd).clm_apply contDiff_const
    exact h.sub (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((pr.contDiff.comp h).sub contDiff_const)).smul contDiff_const)
  · have hi : Injective (H s t) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      rw [hHa, sub_eq_zero] at hx
      set c := u s * (A t x 2 - x 2) with hc
      have hxe : x = c • e := (hbij t).1 (by rw [map_smul, he t]; exact hx)
      have h0 : A t x 2 - x 2 = 0 := by rw [hxe, map_smul, he t, sub_self]
      rw [hxe, hc, h0, mul_zero, zero_smul]
    exact ⟨hi, LinearMap.injective_iff_surjective (f := (H s t).toLinearMap) |>.1 hi⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    simp [hHa, u, Real.smoothTransition.zero_of_nonpos hs]
  · simp [H, u, Real.smoothTransition.one_of_one_le hs]
  · refine ContinuousLinearMap.ext fun x => ?_
    simp [hHa, ht]
  · rw [hHa, he t, sub_self, mul_zero, zero_smul, sub_zero]
  · simp [hHa, u, he2]

/-- A loop keeping the vertical axis and the levels is deformed to full turns. -/
theorem exists_loop_homotopy_planar
    {A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hA : ContDiff ℝ ∞ A)
    (hbij : ∀ t, Bijective (A t))
    (he : ∀ t, A t (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1)
    (h2 : ∀ t x, A t x 2 = x 2) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hend : ∀ t, t ≤ δ ∨ 1 - δ ≤ t → A t = ContinuousLinearMap.id ℝ _) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ t ≤ δ, θ t = 0) (hθ1 : ∀ t, 1 - δ ≤ t → θ t = 1) :
    ∃ (k : ℤ) (H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ (uncurry H) ∧ (∀ s t, Bijective (H s t)) ∧ (∀ s ≤ 0, H s = A) ∧
      (∀ s, 1 ≤ s → ∀ t, H s t = verticalTurn (2 * Real.pi * k * θ t)) ∧
      ∀ s t, t < δ ∨ 1 - δ < t → H s t = ContinuousLinearMap.id ℝ _ := by
  let col : Fin 3 → ℝ → ℂ := fun j t =>
    ⟨A t (EuclideanSpace.single j 1) 0, A t (EuclideanSpace.single j 1) 1⟩
  have hcols : ∀ j, ContDiff ℝ ∞ (col j) := fun j => by
    have h := hA.clm_apply (contDiff_const (c := EuclideanSpace.single j (1 : ℝ)))
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      (((contDiff_euclidean.1 h) 0).prodMk ((contDiff_euclidean.1 h) 1))
  have hAp : ∀ t, A t = planarMap (col 0 t) (col 1 t) := fun t => eq_planarMap (he t) (h2 t)
  have hkill : ∀ t (a b : ℝ), a • col 0 t + b • col 1 t = 0 → a = 0 ∧ b = 0 := fun t a b h => by
    have hx : A t !₂[a, b, 0] = 0 := by
      rw [hAp, planarMap_apply]
      ext i
      fin_cases i
      · simpa using congrArg Complex.re h
      · simpa using congrArg Complex.im h
      · simp
    have h' := (hbij t).1 (hx.trans (map_zero (A t)).symm)
    exact ⟨by simpa using congrArg (· 0) h', by simpa using congrArg (· 1) h'⟩
  have hu0 : ∀ t, col 0 t ≠ 0 := fun t h => one_ne_zero (hkill t 1 0 (by simp [h])).1
  set z : ℝ → ℂ := fun t => col 1 t / col 0 t with hz
  have hzs : ContDiff ℝ ∞ z := by
    simp only [hz, div_eq_mul_inv]
    exact (hcols 1).mul ((hcols 0).inv hu0)
  have hcol1 : ∀ t, col 1 t = col 0 t * z t := fun t => (mul_div_cancel₀ _ (hu0 t)).symm
  have hzi : ∀ t, (z t).im ≠ 0 := fun t h => by
    refine one_ne_zero (neg_eq_zero.1 (hkill t (z t).re (-1) ?_).2)
    rw [hcol1 t]
    refine Complex.ext ?_ ?_ <;> simp [h, mul_comm]
  have hcolout : ∀ t, t ≤ δ ∨ 1 - δ ≤ t → col 0 t = 1 ∧ z t = Complex.I := fun t ht => by
    have h0 : col 0 t = 1 := Complex.ext (by simp [col, hend t ht]) (by simp [col, hend t ht])
    refine ⟨h0, ?_⟩
    simp only [hz, h0, div_one]
    exact Complex.ext (by simp [col, hend t ht]) (by simp [col, hend t ht])
  have hzpos : ∀ t, 0 < (z t).im := fun t => by
    by_contra hle
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge
      (Complex.continuous_im.comp hzs.continuous) ⟨t, not_lt.1 hle⟩
      ⟨0, by simp [(hcolout 0 (Or.inl hδ.le)).2]⟩
    exact hzi x hx
  obtain ⟨F, hF, hexp, hF0⟩ := Complex.exists_contDiff_log_of_normedSpace (hcols 0) hu0
    (y₀ := 0) (c := 0) (by simp [(hcolout 0 (Or.inl hδ.le)).1])
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
    ((hexp 1).trans (hcolout 1 (Or.inr (sub_le_self _ hδ.le))).1)
  have hFl : ∀ t < δ, F t = 0 := fun t ht => (eq_of_exp_eq_one hF isOpen_Iio isPreconnected_Iio
    (fun x hx => (hexp x).trans (hcolout x (Or.inl (mem_Iio.1 hx).le)).1) (mem_Iio.2 ht)
    (mem_Iio.2 hδ)).trans hF0
  have hFr : ∀ t, 1 - δ < t → F t = k * (2 * Real.pi * Complex.I) := fun t ht =>
    (eq_of_exp_eq_one hF isOpen_Ioi isPreconnected_Ioi
      (fun x hx => (hexp x).trans (hcolout x (Or.inr (mem_Ioi.1 hx).le)).1) (mem_Ioi.2 ht)
      (mem_Ioi.2 (sub_lt_self _ hδ))).trans hk
  let u : ℝ → ℝ := Real.smoothTransition
  let L : ℝ → ℝ → ℂ := fun s t =>
    (1 - u s) • F t + u s • (((2 * Real.pi * k * θ t : ℝ) : ℂ) * Complex.I)
  let Z : ℝ → ℝ → ℂ := fun s t => (1 - u s) • z t + u s • Complex.I
  let H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun s t => planarMap (Complex.exp (L s t)) (Complex.exp (L s t) * Z s t)
  have hu' : ContDiff ℝ ∞ fun q : ℝ × ℝ => u q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hLs : ContDiff ℝ ∞ fun q : ℝ × ℝ => Complex.exp (L q.1 q.2) :=
    ContDiff.cexp (((contDiff_const.sub hu').smul (hF.comp contDiff_snd)).add (hu'.smul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hθ.comp contDiff_snd))).mul
        contDiff_const)))
  refine ⟨k, H, contDiff_planarMap hLs (hLs.mul
    (((contDiff_const.sub hu').smul (hzs.comp contDiff_snd)).add (hu'.smul contDiff_const))),
    fun s t => ?_, fun s hs => funext fun t => ?_, fun s hs t => ?_, fun s t ht => ?_⟩
  · refine bijective_planarMap (Complex.exp_ne_zero _) (ne_of_gt ?_)
    have h1 : 0 ≤ u s := Real.smoothTransition.nonneg s
    have h2 : u s ≤ 1 := Real.smoothTransition.le_one s
    simp [Z]
    nlinarith [hzpos t, mul_nonneg (sub_nonneg.2 h2) (hzpos t).le]
  · simp [H, L, Z, u, Real.smoothTransition.zero_of_nonpos hs, hexp, ← hcol1, ← hAp]
  · simp [H, L, Z, u, Real.smoothTransition.one_of_one_le hs, verticalTurn]
  · have hzI : Z s t = Complex.I := by
      rw [show Z s t = (1 - u s) • z t + u s • Complex.I from rfl,
        (hcolout t (ht.imp le_of_lt le_of_lt)).2]
      module
    have hL : ∃ n : ℤ, L s t = ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I := by
      rcases ht with ht | ht
      · exact ⟨0, by simp [L, hFl t ht, hθ0 t ht.le]⟩
      · refine ⟨k, ?_⟩
        simp only [L, hFr t ht, hθ1 t ht.le, Complex.real_smul]
        push_cast
        ring
    obtain ⟨n, hn⟩ := hL
    simp only [H, hn, hzI]
    exact verticalTurn_two_pi_mul_int n

/-- **Loops of automorphisms of space.**  A loop of automorphisms of `ℝ³`, the identity near and
outside the ends, is deformed through such loops to full turns about the vertical axis. -/
theorem exists_loop_homotopy_verticalTurn
    {A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hA : ContDiff ℝ ∞ A)
    (hbij : ∀ t, Bijective (A t)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hend : ∀ t, t ≤ δ ∨ 1 - δ ≤ t → A t = ContinuousLinearMap.id ℝ _) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ t ≤ δ, θ t = 0) (hθ1 : ∀ t, 1 - δ ≤ t → θ t = 1) :
    ∃ (k : ℤ) (H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ (uncurry H) ∧ (∀ s t, Bijective (H s t)) ∧ H 0 = A ∧
      (∀ t, H 1 t = verticalTurn (2 * Real.pi * k * θ t)) ∧
      ∀ s t, t < δ ∨ 1 - δ < t → H s t = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨H₁, hH₁, hb₁, hH₁0, hH₁1, hout₁, hH₁e⟩ := exists_loop_homotopy_fix
    (by simp) hA hbij (t₀ := 0) (hend 0 (Or.inl hδ.le))
    (e := EuclideanSpace.single 2 1) (by simp)
  obtain ⟨H₂, hH₂, hb₂, hH₂0, hH₂1, hout₂, hH₂e, hH₂l⟩ := exists_loop_homotopy_shear
    (A := H₁ 1) (hH₁.comp (contDiff_const.prodMk contDiff_id)) (hb₁ 1) hH₁e
  have ho₁ : ∀ s t, t ≤ δ ∨ 1 - δ ≤ t → H₁ s t = ContinuousLinearMap.id ℝ _ :=
    fun s t ht => hout₁ s t (hend t ht)
  have ho₂ : ∀ s t, t ≤ δ ∨ 1 - δ ≤ t → H₂ s t = ContinuousLinearMap.id ℝ _ :=
    fun s t ht => hout₂ s t (ho₁ 1 t ht)
  obtain ⟨k, H₃, hH₃, hb₃, hH₃0, hH₃1, ho₃⟩ := exists_loop_homotopy_planar
    (A := H₂ 1) (hH₂.comp (contDiff_const.prodMk contDiff_id)) (hb₂ 1) hH₂e hH₂l hδ hδ1 (ho₂ 1)
    hθ hθ0 hθ1
  -- one after the other
  obtain ⟨H₁₂, h₁₂, h₁₂0, h₁₂1, h₁₂or⟩ := exists_homotopy_trans hH₁ hH₂ hH₁1 hH₂0
  obtain ⟨H, hH, hH0, hH1, hHor⟩ := exists_homotopy_trans h₁₂ hH₃
    (fun s hs => by rw [h₁₂1 s hs, h₁₂1 1 le_rfl, hH₂1 (3 * s - 2) (by linarith),
      hH₂1 (3 * 1 - 2) (by norm_num)])
    (fun s hs => by rw [hH₃0 s hs, h₁₂1 1 le_rfl, hH₂1 (3 * 1 - 2) (by norm_num)])
  refine ⟨k, H, hH, fun s t => ?_, ?_, fun t => ?_, fun s t ht => ?_⟩
  · obtain ⟨s', h | h⟩ := hHor s <;> rw [h]
    · obtain ⟨s'', h' | h'⟩ := h₁₂or s' <;> rw [h']
      · exact hb₁ s'' t
      · exact hb₂ s'' t
    · exact hb₃ s' t
  · rw [hH0 0 le_rfl, h₁₂0 _ (by norm_num), hH₁0 _ (by norm_num)]
  · rw [hH1 1 le_rfl]
    exact hH₃1 _ (by norm_num) t
  · obtain ⟨s', h | h⟩ := hHor s <;> rw [h]
    · obtain ⟨s'', h' | h'⟩ := h₁₂or s' <;> rw [h']
      · exact ho₁ s'' t (ht.imp le_of_lt le_of_lt)
      · exact ho₂ s'' t (ht.imp le_of_lt le_of_lt)
    · exact ho₃ s' t ht

end Plane

end FoamCat

end
