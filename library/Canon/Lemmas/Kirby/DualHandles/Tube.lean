/-
The tube that a ring map carries to the lower half of the boundary of the ring.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Kirby.DualHandles.Handle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The tube of the middle circle

For a spreading self-map `Φ` of the ring the points `Φ⁻¹ (lowPoint (u, p))`, with `‖p‖ ≤ 1`, form a
tubular neighbourhood of a knot of the sphere.  To parametrise a tube by all of `S¹ × ℂ` the plane
is squeezed, fixing the unit disc, into the disc `‖p‖² ≤ 4/3`, where still `r ≤ 11/20`.

## Main definitions

* `Kirby.DualHandles.squeezeFibre`, `Kirby.DualHandles.lowCoord`.

## Main results

* `Kirby.DualHandles.exists_tube_lowPoint`: the tube.
-/

open Set Metric Filter Function
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.DualHandles

/-! ### The squeeze of the fibre -/

/-- An increasing function that is the identity up to zero and at most one. -/
def softCap (x : ℝ) : ℝ := x / (1 + x * expNegInvGlue x)

/-- The function `expNegInvGlue` is below one. -/
theorem expNegInvGlue_lt_one (x : ℝ) : expNegInvGlue x < 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact one_pos
  · rw [expNegInvGlue, if_neg h.not_ge]
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (inv_pos.2 h))

/-- The denominator is positive. -/
theorem softDenom_pos (x : ℝ) : 0 < 1 + x * expNegInvGlue x := by
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h, mul_zero, add_zero]
    exact one_pos
  · linarith [mul_nonneg h.le (expNegInvGlue.nonneg x)]

/-- The capped identity is at most one. -/
theorem softCap_le_one (x : ℝ) : softCap x ≤ 1 := by
  rw [softCap, div_le_one (softDenom_pos x)]
  rcases le_or_gt x 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]
    linarith
  · have he : 1 - x⁻¹ ≤ expNegInvGlue x := by
      rw [expNegInvGlue, if_neg h.not_ge]
      linarith [Real.add_one_le_exp (-x⁻¹)]
    have := mul_le_mul_of_nonneg_left he h.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ h.ne'] at this
    linarith

/-- The capped identity has positive derivative. -/
theorem exists_hasDerivAt_softCap (x : ℝ) : ∃ d, HasDerivAt softCap d x ∧ 0 < d := by
  have hE : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have h := (hasDerivAt_id' x).div (((hasDerivAt_id' x).mul hE).const_add 1) (softDenom_pos x).ne'
  refine ⟨_, h, div_pos ?_ (pow_pos (softDenom_pos x) 2)⟩
  simp only [Pi.mul_apply]
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  · have := expNegInvGlue_lt_one x
    field_simp
    linarith

/-- The squared radius after the squeeze. -/
def squeezeSq (t : ℝ) : ℝ := 1 + softCap (3 * (t - 1)) / 3

/-- The squared radius after the squeeze divided by the one before. -/
def squeezeFactor (t : ℝ) : ℝ :=
  1 - (3 * (t - 1)) ^ 2 * expNegInvGlue (3 * (t - 1)) /
    (3 * t * (1 + 3 * (t - 1) * expNegInvGlue (3 * (t - 1))))

/-- Up to one the factor is one. -/
theorem squeezeFactor_of_le {t : ℝ} (h : t ≤ 1) : squeezeFactor t = 1 := by
  rw [squeezeFactor, expNegInvGlue.zero_of_nonpos (by linarith)]
  simp

/-- The squeezed squared radius is the factor times the squared radius. -/
theorem mul_squeezeFactor (t : ℝ) : t * squeezeFactor t = squeezeSq t := by
  rw [squeezeSq, softCap]
  rcases le_or_gt t 1 with h | h
  · rw [squeezeFactor_of_le h, expNegInvGlue.zero_of_nonpos (by linarith)]
    ring
  · have h0 : t ≠ 0 := by linarith
    have hd := (softDenom_pos (3 * (t - 1))).ne'
    rw [squeezeFactor]
    field_simp
    ring

/-- The factor is positive. -/
theorem squeezeFactor_pos (t : ℝ) : 0 < squeezeFactor t := by
  rcases le_or_gt t 1 with h | h
  · rw [squeezeFactor_of_le h]
    exact one_pos
  · have hu : 0 < squeezeSq t :=
      add_pos one_pos (div_pos (div_pos (by linarith) (softDenom_pos _)) three_pos)
    rw [← mul_squeezeFactor] at hu
    exact pos_of_mul_pos_right hu (by linarith)

/-- The factor is smooth. -/
theorem contDiff_squeezeFactor : ContDiff ℝ ∞ squeezeFactor := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge t 1 with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) fun z hz =>
        squeezeFactor_of_le (le_of_lt (α := ℝ) hz))
  · have hx : ContDiffAt ℝ ∞ (fun t : ℝ => 3 * (t - 1)) t :=
      contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)
    have hE : ContDiffAt ℝ ∞ (fun t : ℝ => expNegInvGlue (3 * (t - 1))) t :=
      expNegInvGlue.contDiff.contDiffAt.comp t hx
    exact contDiffAt_const.sub (((hx.pow 2).mul hE).div
      ((contDiffAt_const.mul contDiffAt_id).mul (contDiffAt_const.add (hx.mul hE)))
      (mul_ne_zero (mul_ne_zero three_ne_zero (show t ≠ 0 by linarith)) (softDenom_pos _).ne'))

/-- The squeezed squared radius increases. -/
theorem exists_hasDerivAt_squeezeSq (t : ℝ) : ∃ d, HasDerivAt squeezeSq d t ∧ 0 < d := by
  obtain ⟨d, hd, h0⟩ := exists_hasDerivAt_softCap (3 * (t - 1))
  have h3 : HasDerivAt (fun t : ℝ => 3 * (t - 1)) 3 t := by
    simpa using ((hasDerivAt_id' t).sub_const 1).const_mul 3
  have hc : HasDerivAt (fun t : ℝ => softCap (3 * (t - 1))) (d * 3) t :=
    HasDerivAt.comp (h₂ := softCap) t hd h3
  exact ⟨d * 3 / 3, (hc.div_const 3).const_add 1, by linarith⟩

/-- The squeezed squared radius increases. -/
theorem strictMono_squeezeSq : StrictMono squeezeSq :=
  strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h0⟩ := exists_hasDerivAt_squeezeSq t
    rwa [hd.deriv]

/-- The squeezed squared radius is at most `4/3`. -/
theorem squeezeSq_le (t : ℝ) : squeezeSq t ≤ 4 / 3 := by
  rw [squeezeSq]
  linarith [softCap_le_one (3 * (t - 1))]

/-- The squeeze of the second coordinate into the disc of squared radius `4/3`. -/
def squeezeFibre (q : ℂ × ℂ) : ℂ × ℂ := (q.1, √(squeezeFactor (‖q.2‖ ^ 2)) • q.2)

/-- The squeeze fixes the unit disc. -/
theorem squeezeFibre_of_le {q : ℂ × ℂ} (h : ‖q.2‖ ≤ 1) : squeezeFibre q = q := by
  rw [squeezeFibre, squeezeFactor_of_le (pow_le_one₀ (norm_nonneg _) h), Real.sqrt_one, one_smul]

/-- The squared radius of a squeezed point. -/
theorem norm_squeezeFibre_sq (q : ℂ × ℂ) :
    ‖(squeezeFibre q).2‖ ^ 2 = squeezeSq (‖q.2‖ ^ 2) := by
  rw [squeezeFibre, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (squeezeFactor_pos _).le, mul_comm, mul_squeezeFactor]

/-- The squeeze is injective. -/
theorem injective_squeezeFibre : Injective squeezeFibre := by
  intro q q' e
  have hn := congrArg (fun p : ℂ × ℂ => ‖p.2‖ ^ 2) e
  simp only [norm_squeezeFibre_sq] at hn
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  refine Prod.ext e1 (smul_right_injective ℂ
    (Real.sqrt_pos.2 (squeezeFactor_pos (‖q.2‖ ^ 2))).ne' ?_)
  simp only [squeezeFibre, ← strictMono_squeezeSq.injective hn] at e2
  exact e2

/-- The squeeze is smooth. -/
theorem contDiff_squeezeFibre : ContDiff ℝ ∞ squeezeFibre :=
  contDiff_fst.prodMk (((contDiff_squeezeFactor.comp
    ((contDiff_norm_sq ℝ).comp contDiff_snd)).sqrt fun _ => (squeezeFactor_pos _).ne').smul
      contDiff_snd)

/-- The squeeze has bijective differential. -/
theorem bijective_fderiv_squeezeFibre (q : ℂ × ℂ) : Bijective (fderiv ℝ squeezeFibre q) := by
  set k : ℂ × ℂ → ℝ := fun p => √(squeezeFactor (‖p.2‖ ^ 2)) with hkdef
  have hk : DifferentiableAt ℝ k q :=
    (((contDiff_squeezeFactor.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)).sqrt
      fun _ => (squeezeFactor_pos _).ne').differentiable (by simp)) q
  have hkq : 0 < k q := Real.sqrt_pos.2 (squeezeFactor_pos _)
  refine bijective_fderiv_scaleSnd hk hkq.ne' (ne_of_gt ?_)
  rcases eq_or_ne q.2 0 with hq | hq
  · rw [show ((0 : ℂ), q.2) = 0 by rw [hq]; rfl, map_zero, add_zero]
    exact hkq
  set t := ‖q.2‖ ^ 2 with ht
  have ht0 : 0 < t := pow_pos (norm_pos_iff.2 hq) 2
  -- the curve `c ↦ c * k (a, c b)` squares to the squeezed squared radius
  have hline : HasDerivAt (fun c : ℝ => (q.1, c • q.2)) ((0 : ℂ), q.2) 1 :=
    (HasDerivAt.prodMk (hasDerivAt_const (1 : ℝ) q.1)
      ((hasDerivAt_id' (1 : ℝ)).smul_const q.2)).congr_deriv (by rw [one_smul])
  have hl : HasDerivAt (fun c : ℝ => c * k (q.1, c • q.2)) (k q + fderiv ℝ k q (0, q.2)) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).mul
      (hk.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hline (by simp))).congr_deriv (by simp)
  obtain ⟨d, hd, hd0⟩ := exists_hasDerivAt_squeezeSq t
  have hin : HasDerivAt (fun c : ℝ => c ^ 2 * t) (2 * t) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const t
  have hu : HasDerivAt (fun c : ℝ => squeezeSq (c ^ 2 * t)) (d * (2 * t)) 1 :=
    hd.comp_of_eq (1 : ℝ) hin (by simp)
  have heq : (fun c : ℝ => (c * k (q.1, c • q.2)) ^ 2 * t) = fun c => squeezeSq (c ^ 2 * t) := by
    funext c
    simp only [hkdef, mul_pow, norm_smul, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (squeezeFactor_pos _).le, ← mul_squeezeFactor]
    ring
  have h := ((hl.pow 2).mul_const t).unique (heq ▸ hu)
  simp only [one_mul, one_smul, Prod.mk.eta] at h
  push_cast at h
  have : 0 < d * (2 * t) := mul_pos hd0 (by linarith)
  rw [← h] at this
  by_contra hn
  nlinarith [mul_nonneg hkq.le ht0.le]

/-- The squeezed points of the lower half have `r ≤ 11/20`. -/
theorem norm_zPart_lowPoint_squeezeFibre_le {q : ℂ × ℂ} (h : ‖q.1‖ = 1) :
    ‖zPart (lowPoint (squeezeFibre q))‖ ≤ 11 / 20 := by
  rw [norm_zPart_lowPoint (q := squeezeFibre q) h, lowRad,
    div_le_iff₀ (by positivity), norm_squeezeFibre_sq]
  linarith [squeezeSq_le (‖q.2‖ ^ 2)]

/-! ### Coordinates of the lower half -/

/-- The coordinates `(u, p)` of a point of the lower half. -/
def lowCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (‖zPart x‖⁻¹ • zPart x, (√((1 - ‖zPart x‖ ^ 2) *
    lowSlope ((4 * ‖zPart x‖ - 1) / (2 - 2 * ‖zPart x‖))))⁻¹ • wPart x)

/-- The parameter at the lower radius. -/
theorem lowRad_inv {t : ℝ} (h : 0 ≤ t) : (4 * lowRad t - 1) / (2 - 2 * lowRad t) = t := by
  have h2 : t + 2 ≠ 0 := by linarith
  rw [div_eq_iff (by linarith [(lowRad_mem h).2]), lowRad]
  field_simp
  ring

/-- The coordinates of a point of the lower half are the given ones. -/
theorem lowCoord_lowPoint {q : ℂ × ℂ} (h : ‖q.1‖ = 1) : lowCoord (lowPoint q) = q := by
  have h0 : 0 ≤ ‖q.2‖ ^ 2 := sq_nonneg _
  rw [lowCoord, norm_zPart_lowPoint h, lowRad_inv h0, lowPoint, zPart_toR4, wPart_toR4, smul_smul,
    smul_smul, inv_mul_cancel₀ (show lowRad (‖q.2‖ ^ 2) ≠ 0 by linarith [(lowRad_mem h0).1]),
    inv_mul_cancel₀ (Real.sqrt_pos.2 (lowFactor_pos h0)).ne', one_smul, one_smul]

/-- The coordinates are smooth at the points of the lower half. -/
theorem contDiffAt_lowCoord {q : ℂ × ℂ} (h : ‖q.1‖ = 1) :
    ContDiffAt ℝ ∞ lowCoord (lowPoint q) := by
  have h0 : 0 ≤ ‖q.2‖ ^ 2 := sq_nonneg _
  have hz := zPart_ne_zero (lowPoint_mem_ring h)
  have hn : ContDiffAt ℝ ∞ (fun x => ‖zPart x‖) (lowPoint q) :=
    contDiff_zPart.contDiffAt.norm ℝ hz
  have hr := norm_zPart_lowPoint h
  have hm := lowRad_mem h0
  have ht : ContDiffAt ℝ ∞ (fun x => (4 * ‖zPart x‖ - 1) / (2 - 2 * ‖zPart x‖)) (lowPoint q) :=
    ((contDiffAt_const.mul hn).sub contDiffAt_const).div
      (contDiffAt_const.sub (contDiffAt_const.mul hn)) (by rw [hr]; linarith [hm.2])
  have hs := ContDiffAt.comp (g := lowSlope) (lowPoint q)
    (by rw [hr, lowRad_inv h0]; exact contDiffAt_lowSlope (by linarith)) ht
  refine ((hn.inv (norm_zPart_pos hz).ne').smul contDiff_zPart.contDiffAt).prodMk
    (((((contDiffAt_const.sub (hn.pow 2)).mul hs).sqrt ?_).inv ?_).smul contDiff_wPart.contDiffAt)
  · simp only [comp_apply, hr, lowRad_inv h0]
    exact (lowFactor_pos h0).ne'
  · simp only [comp_apply, hr, lowRad_inv h0]
    exact (Real.sqrt_pos.2 (lowFactor_pos h0)).ne'

/-! ### The tube -/

variable (Φ : RingMap) (hΦ : Φ.IsSpread)

/-- The parameters of the squeezed lower half. -/
def lowParam (p : ℝ × ℂ) : ℂ × ℂ := squeezeFibre ((Circle.exp p.1 : ℂ), p.2)

/-- The parametrisation of the tube, in `ℝ⁴`. -/
def tubePoint (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) := Φ.invFun (lowPoint (lowParam p))

/-- The first parameter is a unit. -/
theorem norm_lowParam_fst (p : ℝ × ℂ) : ‖(lowParam p).1‖ = 1 := Circle.norm_coe _

/-- The parameters are smooth with injective differential. -/
theorem contDiff_and_injective_lowParam :
    ContDiff ℝ ∞ lowParam ∧ ∀ p, Injective (fderiv ℝ lowParam p) := by
  have he : (fun t : ℝ => (Circle.exp t : ℂ)) = fun t : ℝ => Complex.exp (t * Complex.I) := by
    funext t
    exact Circle.coe_exp t
  have hj : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((Circle.exp p.1 : ℂ), p.2) := by
    have hc : ContDiff ℝ ∞ fun t : ℝ => (Circle.exp t : ℂ) := by
      rw [he]
      exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    exact (hc.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨contDiff_squeezeFibre.comp hj, fun p => ?_⟩
  have hd : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ))
      (Complex.exp (p.1 * Complex.I) * Complex.I) p.1 := by
    rw [he]
    simpa using ((hasDerivAt_id' p.1).ofReal_comp.mul_const Complex.I).cexp
  have hJ := (hd.hasFDerivAt.comp p (hasFDerivAt_fst (p := p))).prodMk (hasFDerivAt_snd (p := p))
  rw [show lowParam = squeezeFibre ∘ fun p : ℝ × ℂ => ((Circle.exp p.1 : ℂ), p.2) from rfl,
    fderiv_comp p ((contDiff_squeezeFibre.differentiable (by simp)) _)
      ((hj.differentiable (by simp)) p),
    (show HasFDerivAt (fun p : ℝ × ℂ => ((Circle.exp p.1 : ℂ), p.2)) _ p from hJ).fderiv]
  refine (bijective_fderiv_squeezeFibre _).1.comp ?_
  intro v w e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  exact Prod.ext (smul_left_injective ℝ
    (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) e1) e2

/-- The parametrisation is smooth. -/
theorem contDiff_tubePoint : ContDiff ℝ ∞ (tubePoint Φ) :=
  contDiff_iff_contDiffAt.2 fun p =>
    (Φ.smooth_inv _ (lowPoint_mem_ring (norm_lowParam_fst p))).comp p
      (contDiff_lowPoint.comp contDiff_and_injective_lowParam.1).contDiffAt

/-- The parametrisation has injective differential. -/
theorem injective_fderiv_tubePoint (p : ℝ × ℂ) : Injective (fderiv ℝ (tubePoint Φ) p) := by
  have hm := lowPoint_mem_ring (norm_lowParam_fst p)
  have hG : DifferentiableAt ℝ (lowCoord ∘ Φ) (tubePoint Φ p) := by
    refine (ContDiffAt.comp _ ?_ (Φ.smooth _ (Φ.mapsTo_inv hm))).differentiableAt (by simp)
    show ContDiffAt ℝ ∞ lowCoord (Φ (Φ.invFun (lowPoint (lowParam p))))
    rw [Φ.right_inv _ hm]
    exact contDiffAt_lowCoord (norm_lowParam_fst p)
  have hcomp : lowParam = (lowCoord ∘ Φ) ∘ tubePoint Φ := by
    funext z
    simp only [comp_apply, tubePoint, Φ.right_inv _ (lowPoint_mem_ring (norm_lowParam_fst z)),
      lowCoord_lowPoint (norm_lowParam_fst z)]
  have h := contDiff_and_injective_lowParam.2 p
  rw [hcomp, fderiv_comp p hG ((contDiff_tubePoint Φ).differentiable (by simp) p)] at h
  exact Injective.of_comp h

include hΦ in
/-- The tube lies in the sphere. -/
theorem norm_tubePoint (p : ℝ × ℂ) : ‖tubePoint Φ p‖ = 1 := by
  set x := lowPoint (lowParam p) with hxdef
  have hx : x ∈ solidRing := lowPoint_mem_ring (norm_lowParam_fst p)
  have hy : Φ.invFun x ∈ solidRing := Φ.mapsTo_inv hx
  have hr : 3 / 5 < ‖zPart (Φ.invFun x)‖ :=
    (hΦ x hx (norm_zPart_lowPoint_squeezeFibre_le (Circle.norm_coe _))).2
  have hb : Φ.invFun x ∉ interior solidRing := fun h => by
    have h' := mem_interior_ring_iff.1 ((Φ.symm.mem_interior_iff hx).1 h)
    rw [norm_wPart_lowPoint (norm_lowParam_fst p)] at h'
    exact lt_irrefl _ h'
  have he := le_antisymm (show ‖wPart (Φ.invFun x)‖ ^ 2 ≤ _ from hy)
    (not_lt.1 fun h => hb (mem_interior_ring_of_lt h))
  rw [cap_eq (by linarith)] at he
  show ‖Φ.invFun x‖ = 1
  nlinarith [norm_sq_eq (Φ.invFun x), norm_nonneg (Φ.invFun x)]

include hΦ in
/-- **The tube carried to the lower half**: there is a knot with a tube that on the unit disc
bundle is the preimage of the parametrisation of the lower half. -/
theorem exists_tube_lowPoint :
    ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K),
      ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
        (T 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ.invFun (lowPoint ((Circle.exp t : ℂ), p)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let f : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    ⟨tubePoint Φ p, mem_sphere_zero_iff_norm.2 (norm_tubePoint Φ hΦ p)⟩
  have hf' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f :=
    (contDiff_tubePoint Φ).contMDiff.codRestrict_sphere fun p =>
      mem_sphere_zero_iff_norm.2 (norm_tubePoint Φ hΦ p)
  have hinj' : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p) := fun p => by
    have hc : MDifferentiableAt (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (f p) :=
      (contMDiff_coe_sphere (m := ∞) (f p)).mdifferentiableAt (by simp)
    have h := injective_fderiv_tubePoint Φ p
    rw [← mfderiv_eq_fderiv,
      show tubePoint Φ = ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ∘ f from rfl,
      mfderiv_comp p hc ((hf' p).mdifferentiableAt (by simp))] at h
    exact Injective.of_comp h
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf'
  have hinj : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hinj'
  have hper : ∀ (t : ℝ) (w : ℂ), f (t + 2 * Real.pi, w) = f (t, w) := fun t w => Subtype.ext <| by
    show tubePoint Φ _ = tubePoint Φ _
    rw [tubePoint, lowParam, show Circle.exp (t + 2 * Real.pi) = Circle.exp t from
      Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩]
    rfl
  have heq : ∀ (s t : ℝ) (w w' : ℂ), f (s, w) = f (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t w w' h => by
    have e : tubePoint Φ (s, w) = tubePoint Φ (t, w') := congrArg Subtype.val h
    have hm := lowPoint_mem_ring (norm_lowParam_fst (s, w))
    have hm' := lowPoint_mem_ring (norm_lowParam_fst (t, w'))
    have e' := congrArg Φ.toFun e
    simp only [tubePoint, Φ.right_inv _ hm, Φ.right_inv _ hm'] at e'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (injective_squeezeFibre
      (lowPoint_inj (norm_lowParam_fst (s, w)) (norm_lowParam_fst (t, w')) e'))
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective e1)
    exact ⟨e2, k, by linarith⟩
  let K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    { toFun := fun _ t => f (t, 0)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve hf contDiff_id contDiff_const
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero hf (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hinj _)
      injective' := fun i j s t h => ⟨Subsingleton.elim _ _, (heq s t 0 0 h).2⟩ }
  let T : Knot.Tube K :=
    { toFun := fun _ => f
      contMDiff' := fun _ => hf
      periodic' := fun _ => hper
      mfderiv_injective' := fun _ => hinj
      injective' := fun i j s t w w' h => ⟨Subsingleton.elim _ _, heq s t w w' h⟩
      core' := fun _ _ => rfl }
  refine ⟨K, T, fun t p hp => ?_⟩
  show tubePoint Φ (t, p) = _
  rw [tubePoint, lowParam, squeezeFibre_of_le (q := ((Circle.exp t : ℂ), p)) hp]

end Kirby.DualHandles

end
