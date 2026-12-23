/-
The key chain moved onto circles that are fibres of the 3-sphere off a great circle.
-/
import Canon.Knot.KeyChain
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChainMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The round key chain

The meridian circles of the key chain are moved, each in its half plane, onto circles that become
circles `z₁ = const` in the 3-sphere, the unit circle becoming the great circle `z₂ = 0`.  In the
interpolation the `i`-th key is the image of a circle under a projective map of its half plane.

## Main definitions and results

* `Knot.KeyChainRound.roundChain`: the link at the end of the motion.
* `Knot.KeyChainRound.isotopicB_roundChain`: it is isotopic to the key chain.
* `Knot.KeyChainRound.roundChain_toSphere_zero`, `Knot.KeyChainRound.roundChain_toSphere_succ`:
  its curves in the coordinates of the 3-sphere.
-/

open scoped Manifold ContDiff
open Manifold3.KeyChain

noncomputable section

namespace Knot.KeyChainRound

/-- The angle of the `i`-th key. -/
def angle (n : ℕ) (i : Fin n) : ℝ := 2 * Real.pi * (i : ℕ) / n

/-- The radial coordinate of a key at the stage `l`. -/
def radial (l t : ℝ) : ℝ :=
  (1 - l / 5 + (1 - l) / 2 * Real.cos t) / (1 - 3 * l / 5 * Real.cos t)

/-- The height of a key at the stage `l`. -/
def height (l t : ℝ) : ℝ :=
  -((1 / 2 + l / 10) * Real.sin t) / (1 - 3 * l / 5 * Real.cos t)

/-- The key at the angle `θ` at the stage `l`. -/
def keyCurve (θ l t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radial l t * Real.cos θ, radial l t * Real.sin θ, height l t]

variable {l : ℝ}

/-- The denominator of the coordinates of a key is positive. -/
theorem denom_pos (hl : l ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : 0 < 1 - 3 * l / 5 * Real.cos t := by
  nlinarith [hl.1, hl.2, Real.cos_le_one t]

/-- The radial coordinate of a key is positive. -/
theorem radial_pos (hl : l ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : 0 < radial l t :=
  div_pos (by nlinarith [hl.1, hl.2, Real.neg_one_le_cos t, Real.cos_le_one t]) (denom_pos hl t)

/-- At a stage in the unit interval a key does not meet the unit circle of the plane. -/
theorem not_radial_eq_one_and_height_eq_zero (hl : l ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ¬(radial l t = 1 ∧ height l t = 0) := by
  rintro ⟨h1, h2⟩
  rw [height, div_eq_zero_iff, or_iff_left (denom_pos hl t).ne', neg_eq_zero, mul_eq_zero,
    or_iff_right (by linarith [hl.1] : (1 : ℝ) / 2 + l / 10 ≠ 0), Real.sin_eq_zero_iff_cos_eq] at h2
  rw [radial, div_eq_one_iff_eq (denom_pos hl t).ne'] at h1
  rcases h2 with hc | hc <;> rw [hc] at h1 <;> linarith [hl.1, hl.2]

/-- A point of a key determines the parameter up to periods. -/
theorem exists_int_of_radial_eq (hl : l ∈ Set.Icc (0 : ℝ) 1) {s t : ℝ}
    (h1 : radial l s = radial l t) (h2 : height l s = height l t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hs := denom_pos hl s
  have ht := denom_pos hl t
  rw [radial, radial, div_eq_div_iff hs.ne' ht.ne'] at h1
  have hA : 0 < (1 - l) / 2 + 3 * l / 5 * (1 - l / 5) := by nlinarith [hl.1, hl.2]
  have hc : Real.cos s = Real.cos t :=
    sub_eq_zero.1 ((mul_eq_zero.1 (show (Real.cos s - Real.cos t) *
      ((1 - l) / 2 + 3 * l / 5 * (1 - l / 5)) = 0 by linear_combination h1)).resolve_right hA.ne')
  rw [height, height, ← hc, div_left_inj' hs.ne', neg_inj,
    mul_right_inj' (by linarith [hl.1] : (1 : ℝ) / 2 + l / 10 ≠ 0)] at h2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc h2)
  exact ⟨k, by linarith⟩

/-- The velocity of a key vanishes nowhere. -/
theorem deriv_keyCurve_ne_zero (θ : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (keyCurve θ l) t ≠ 0 := by
  have hD := denom_pos hl t
  have hd : HasDerivAt (fun s => 1 - 3 * l / 5 * Real.cos s) (3 * l / 5 * Real.sin t) t := by
    simpa using ((Real.hasDerivAt_cos t).const_mul (3 * l / 5)).const_sub 1
  have hr := (((Real.hasDerivAt_cos t).const_mul ((1 - l) / 2)).const_add (1 - l / 5)).fun_div hd
    hD.ne'
  have hz := ((Real.hasDerivAt_sin t).const_mul (1 / 2 + l / 10)).neg.fun_div hd hD.ne'
  intro h0
  have hsm : DifferentiableAt ℝ (keyCurve θ l) t := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact (hr.mul_const (Real.cos θ)).differentiableAt
    · exact (hr.mul_const (Real.sin θ)).differentiableAt
    · exact hz.differentiableAt
  have hd0 : ∀ i : Fin 3, HasDerivAt (fun u => keyCurve θ l u i) 0 t := fun i => by
    have := hsm.hasDerivAt
    rw [h0] at this
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t this
  have h00 := (hr.mul_const (Real.cos θ)).unique (hd0 0)
  have h01 := (hr.mul_const (Real.sin θ)).unique (hd0 1)
  have h2 := hz.unique (hd0 2)
  have hcs := Real.sin_sq_add_cos_sq t
  have hN : (((1 - l) / 2 * -Real.sin t) * (1 - 3 * l / 5 * Real.cos t) -
      (1 - l / 5 + (1 - l) / 2 * Real.cos t) * (3 * l / 5 * Real.sin t)) /
      (1 - 3 * l / 5 * Real.cos t) ^ 2 = 0 := by
    by_contra hne
    exact absurd (Real.sin_sq_add_cos_sq θ) (by
      rw [(mul_eq_zero.1 h00).resolve_left hne, (mul_eq_zero.1 h01).resolve_left hne]; norm_num)
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hD.ne')] at hN h2
  have hc : Real.cos t = 3 * l / 5 := by
    have : (1 / 2 + l / 10) * (3 * l / 5 - Real.cos t) = 0 := by
      simp only [Pi.neg_apply] at h2
      linear_combination h2 - (1 / 2 + l / 10) * (3 * l / 5) * hcs
    linarith [(mul_eq_zero.1 this).resolve_left (by linarith [hl.1] : (1 : ℝ) / 2 + l / 10 ≠ 0)]
  have hA : 0 < (1 - l) / 2 + 3 * l / 5 * (1 - l / 5) := by nlinarith [hl.1, hl.2]
  have hs : Real.sin t = 0 := by
    have : ((1 - l) / 2 + 3 * l / 5 * (1 - l / 5)) * Real.sin t = 0 := by linear_combination -hN
    exact (mul_eq_zero.1 this).resolve_left hA.ne'
  rw [hs, hc] at hcs
  nlinarith [hl.1, hl.2]

/-- The keys depend smoothly on the time and the parameter. -/
theorem contDiff_keyCurve_transition (θ : ℝ) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ => keyCurve θ (Real.smoothTransition y.1) y.2 := by
  have hl : ContDiff ℝ ∞ fun y : ℝ × ℝ => Real.smoothTransition y.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun y : ℝ × ℝ => Real.cos y.2 := Real.contDiff_cos.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun y : ℝ × ℝ => Real.sin y.2 := Real.contDiff_sin.comp contDiff_snd
  have hD : ContDiff ℝ ∞ fun y : ℝ × ℝ =>
      1 - 3 * Real.smoothTransition y.1 / 5 * Real.cos y.2 :=
    contDiff_const.sub (((contDiff_const.mul hl).div_const 5).mul hc)
  have hne : ∀ y : ℝ × ℝ, 1 - 3 * Real.smoothTransition y.1 / 5 * Real.cos y.2 ≠ 0 := fun y =>
    (denom_pos ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _).ne'
  have hr : ContDiff ℝ ∞ fun y : ℝ × ℝ => radial (Real.smoothTransition y.1) y.2 :=
    (((contDiff_const.sub (hl.div_const 5)).add
      (((contDiff_const.sub hl).div_const 2).mul hc))).div hD hne
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hr.mul contDiff_const
  · exact hr.mul contDiff_const
  · exact (((contDiff_const.add (hl.div_const 10)).mul hs).neg).div hD hne

/-- The keys are periodic. -/
theorem periodic_keyCurve (θ l : ℝ) : Function.Periodic (keyCurve θ l) (2 * Real.pi) := fun t => by
  simp [keyCurve, radial, height]

/-- The curves of the link at the time `τ`. -/
def chainCurve (n : ℕ) (τ : ℝ) : Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Fin.cases unknotCurve fun i => keyCurve (angle n i) (Real.smoothTransition τ)

/-- Keys at the same stage that meet have angles differing by a multiple of `2π`. -/
theorem exists_int_of_keyCurve_eq {θ θ' s t : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (h : keyCurve θ l s = keyCurve θ' l t) :
    (∃ k : ℤ, θ - θ' = k * (2 * Real.pi)) ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [keyCurve, Matrix.cons_val] at h0 h1 h2
  have hsq : radial l s ^ 2 = radial l t ^ 2 := by
    linear_combination (radial l s * Real.cos θ + radial l t * Real.cos θ') * h0 +
      (radial l s * Real.sin θ + radial l t * Real.sin θ') * h1 -
      radial l s ^ 2 * Real.sin_sq_add_cos_sq θ + radial l t ^ 2 * Real.sin_sq_add_cos_sq θ'
  have he := (sq_eq_sq₀ (radial_pos hl s).le (radial_pos hl t).le).1 hsq
  rw [he] at h0 h1
  exact ⟨exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ (radial_pos hl t).ne' h0)
    (mul_left_cancel₀ (radial_pos hl t).ne' h1), exists_int_of_radial_eq hl he h2⟩

/-- A key does not meet the unit circle of the plane. -/
theorem unknotCurve_ne_keyCurve {θ : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (s t : ℝ) :
    unknotCurve s ≠ keyCurve θ l t := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [unknotCurve, keyCurve, Matrix.cons_val] at h0 h1 h2
  refine not_radial_eq_one_and_height_eq_zero hl t ⟨?_, h2.symm⟩
  refine (sq_eq_sq₀ (radial_pos hl t).le zero_le_one).1 ?_
  linear_combination (-(radial l t * Real.cos θ) - Real.cos s) * h0 +
    (-(radial l t * Real.sin θ) - Real.sin s) * h1 +
    Real.sin_sq_add_cos_sq s - radial l t ^ 2 * Real.sin_sq_add_cos_sq θ

/-- The angles of distinct keys differ by no multiple of `2π`. -/
theorem eq_of_angle_sub_eq {n : ℕ} {i j : Fin n} {k : ℤ}
    (hk : angle n i - angle n j = k * (2 * Real.pi)) : i = j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hij : ((i : ℕ) : ℝ) - (j : ℕ) = (k : ℝ) * n := by
    unfold angle at hk
    field_simp at hk
    nlinarith [Real.pi_pos]
  have hz : ((i : ℕ) : ℤ) - (j : ℕ) = k * n := by exact_mod_cast hij
  have hi : ((i : ℕ) : ℤ) < n := by exact_mod_cast i.isLt
  have hj : ((j : ℕ) : ℤ) < n := by exact_mod_cast j.isLt
  refine Fin.ext ?_
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · nlinarith
  · simp at hz; omega
  · nlinarith

/-- The stages of the motion lie in the unit interval. -/
theorem smoothTransition_mem (τ : ℝ) : Real.smoothTransition τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The curves of the link are smooth. -/
theorem contDiff_chainCurve (n : ℕ) (τ : ℝ) (a : Fin (n + 1)) :
    ContDiff ℝ ∞ (chainCurve n τ a) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact contDiff_unknotCurve
  · exact ((contDiff_keyCurve_transition (angle n i)).comp
      ((contDiff_const (c := τ)).prodMk contDiff_id) :)

/-- The curves of the link are periodic. -/
theorem periodic_chainCurve (n : ℕ) (τ : ℝ) (a : Fin (n + 1)) :
    Function.Periodic (chainCurve n τ a) (2 * Real.pi) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact periodic_unknotCurve
  · exact periodic_keyCurve _ _

/-- The velocities of the curves of the link vanish nowhere. -/
theorem deriv_chainCurve_ne_zero (n : ℕ) (τ : ℝ) (a : Fin (n + 1)) (t : ℝ) :
    deriv (chainCurve n τ a) t ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact deriv_unknotCurve_ne_zero t
  · exact deriv_keyCurve_ne_zero _ (smoothTransition_mem τ) t

/-- The curves of the link are disjoint and have no double point. -/
theorem chainCurve_injective (n : ℕ) (τ : ℝ) (a b : Fin (n + 1)) (s t : ℝ)
    (h : chainCurve n τ a s = chainCurve n τ b t) :
    a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hl := smoothTransition_mem τ
  revert h
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
    simp only [chainCurve, Fin.cases_zero, Fin.cases_succ] <;> intro h
  · exact ⟨trivial, unknotCurve_injective h⟩
  · exact absurd h (unknotCurve_ne_keyCurve hl s t)
  · exact absurd h.symm (unknotCurve_ne_keyCurve hl t s)
  · obtain ⟨⟨k, hk⟩, hst⟩ := exists_int_of_keyCurve_eq hl h
    exact ⟨congrArg Fin.succ (eq_of_angle_sub_eq hk), hst⟩

/-- The link at the time `τ`. -/
def chain (n : ℕ) (τ : ℝ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1) :=
  Link.ofContDiff (chainCurve n τ) (contDiff_chainCurve n τ) (periodic_chainCurve n τ)
    (deriv_chainCurve_ne_zero n τ) (chainCurve_injective n τ)

/-- The round key chain. -/
def roundChain (n : ℕ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1) :=
  chain n 1

/-- At the time `0` the link is the key chain. -/
theorem chain_zero (n : ℕ) : chain n 0 = keyChain n := by
  refine Link.ext fun a t => ?_
  change chainCurve n 0 a t = keyChainCurve n a t
  refine Fin.cases rfl (fun i => ?_) a
  ext j
  fin_cases j <;>
    simp [chainCurve, keyChainCurve, keyCurve, radial, height, angle, HopfChainWitness.meridian]

/-- The key chain is isotopic to the round key chain. -/
theorem isotopicB_roundChain (n : ℕ) : (keyChain n).IsotopicB (roundChain n) := by
  refine ⟨chain n, fun a => ?_, chain_zero n, rfl⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine contMDiff_iff_contDiff.2 ?_
  refine Fin.cases ?_ (fun i => ?_) a
  · exact contDiff_unknotCurve.comp contDiff_snd
  · exact contDiff_keyCurve_transition (angle n i)

/-- The centre of the `i`-th round key in the coordinates of the sphere. -/
def centre (n : ℕ) (i : Fin n) : ℂ :=
  ((16 / 5 : ℝ) : ℂ) * Complex.exp ((angle n i : ℂ) * Complex.I)

/-- The centres have norm `16/5`. -/
theorem norm_centre (n : ℕ) (i : Fin n) : ‖centre n i‖ = 16 / 5 := by
  rw [centre, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

/-- The centres are distinct. -/
theorem centre_injective (n : ℕ) : Function.Injective (centre n) := by
  intro i j h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num)) h)
  refine eq_of_angle_sub_eq (k := k) ?_
  have h2 : ((angle n i - angle n j : ℝ) : ℂ) * Complex.I =
      ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hk
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2

/-- The unit circle in the sphere is the great circle `z₂ = 0`. -/
theorem roundChain_toSphere_zero (n : ℕ) (t : ℝ) :
    (roundChain n).toSphere 0 t = coSphereCoord (t, 0) := by
  refine Subtype.ext ?_
  rw [coe_coSphereCoord (by simp), Link.toSphere_apply, stereoInv_apply]
  have hn : ‖(roundChain n) 0 t‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_three]
    simp [roundChain, chain, chainCurve, unknotCurve]
  ext j
  fin_cases j <;>
    simp only [hn, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp [Manifold.swapPairs_apply, coordFun, roundChain, chain, chainCurve, unknotCurve] <;>
    ring

/-- The keys in the sphere are circles `z₁ = const`. -/
theorem roundChain_toSphere_succ (n : ℕ) (i : Fin n) (t : ℝ) :
    (roundChain n).toSphere i.succ t = sphereCoord (t + Real.pi / 2, centre n i) := by
  refine Subtype.ext ?_
  rw [coe_sphereCoord (show ‖centre n i‖ < 4 by rw [norm_centre]; norm_num),
    Link.toSphere_apply, stereoInv_apply]
  have hD := denom_pos (l := 1) ⟨zero_le_one, le_rfl⟩ t
  have h5 : 5 - Real.cos t * 3 ≠ 0 := by linarith
  have hx : (roundChain n) i.succ t = keyCurve (angle n i) 1 t := by
    simp [roundChain, chain, chainCurve, Real.smoothTransition.one]
  have hn : ‖(roundChain n) i.succ t‖ ^ 2 + 1 = 2 / (1 - 3 * 1 / 5 * Real.cos t) := by
    rw [hx, norm_sq_eq_sum_three]
    simp only [keyCurve, radial, height, Matrix.cons_val]
    field_simp
    linear_combination 6400 * Real.sin_sq_add_cos_sq (angle n i) + 3600 * Real.sin_sq_add_cos_sq t
  have hr : √(1 - ((centre n i).re ^ 2 + (centre n i).im ^ 2) / 16) = 3 / 5 := by
    have : (centre n i).re ^ 2 + (centre n i).im ^ 2 = (16 / 5) ^ 2 := by
      rw [← norm_centre n i, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [this, show (1 : ℝ) - (16 / 5) ^ 2 / 16 = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  ext j
  fin_cases j <;> simp only [coordFun, hr, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · rw [hn, hx]
    simp [keyCurve, radial, centre, Complex.exp_ofReal_mul_I_re]
    field_simp
    ring_nf
    field_simp
    ring
  · rw [hn, hx]
    simp [keyCurve, radial, centre, Complex.exp_ofReal_mul_I_im]
    field_simp
    ring_nf
    field_simp
    ring
  · rw [hn, hx]
    simp [keyCurve, height]
    field_simp
    ring_nf
    field_simp
    ring
  · rw [show ‖(roundChain n) i.succ t‖ ^ 2 - 1 = (‖(roundChain n) i.succ t‖ ^ 2 + 1) - 2 by ring,
      hn]
    field_simp
    ring_nf
    field_simp
    ring

end Knot.KeyChainRound

end
