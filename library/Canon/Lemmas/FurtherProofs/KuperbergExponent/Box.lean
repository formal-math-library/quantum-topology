/-
A box of the product of the 2-sphere and the circle around an arc of the upper circle of its
diagram of genus one, and a diffeomorphism which pushes a finger of this arc over the lower circle.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Presented
import Canon.Lemmas.Manifold.ImplantIsotopy
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.KuperbergExponent.Finger

/-!
# A finger of the upper circle

In the polar coordinates of punctured space, the box is a neighbourhood of the point of angle `π/3`
of the lower circle.  Its first coordinate is the angle, the second one the logarithm of the radius
and the third one the height; the lower circle is the line `y = 0`, `z = 0` and the upper circle the
line `y = 1`, `z = 0`.

## Main results

* `FurtherProofs.KuperbergExponent.exists_fingerMap`: a diffeomorphism which keeps the height,
  carries the upper circle to a circle with a finger over the lower one, and is the identity outside
  the box.
-/

open Set Filter Metric Module CompactFamily
open scoped Manifold ContDiff Topology Real
open Kuperberg.SphereCircle

noncomputable section

namespace FurtherProofs.KuperbergExponent

/-- The unit of the box: the logarithm of the quotient of the radii of the two circles. -/
def boxUnit : ℝ := Real.log (8 / 7)

/-- The unit of the box is small. -/
theorem boxUnit_facts : 0 < boxUnit ∧ boxUnit ≤ 1 / 7 ∧ Real.exp boxUnit = 8 / 7 := by
  refine ⟨Real.log_pos (by norm_num), ?_, Real.exp_log (by norm_num)⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
  rw [boxUnit]
  linarith

/-- The vector with the coordinates `v` in the box. -/
def boxLift (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (7 * Real.exp (boxUnit * v 1)) •
    !₂[Real.cos (π / 3 + boxUnit * v 0), Real.sin (π / 3 + boxUnit * v 0), v 2]

/-- The length of the vector. -/
theorem norm_boxLift_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖boxLift v‖ ^ 2 = (7 * Real.exp (boxUnit * v 1)) ^ 2 * (1 + v 2 ^ 2) := by
  rw [boxLift, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp [sq_abs]

/-- The vector is not zero. -/
theorem boxLift_ne_zero (v : EuclideanSpace ℝ (Fin 3)) : boxLift v ≠ 0 := by
  have h := norm_boxLift_sq v
  intro h0
  rw [h0, norm_zero] at h
  have : 0 < (7 * Real.exp (boxUnit * v 1)) ^ 2 * (1 + v 2 ^ 2) := by positivity
  linarith

/-- The differential of the coordinates. -/
theorem hasFDerivAt_boxLift (v : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ boxLift v ∧ ∀ w, fderiv ℝ boxLift v w = (7 * Real.exp (boxUnit * v 1)) •
      !₂[boxUnit * (w 1 * Real.cos (π / 3 + boxUnit * v 0) -
          w 0 * Real.sin (π / 3 + boxUnit * v 0)),
        boxUnit * (w 1 * Real.sin (π / 3 + boxUnit * v 0) +
          w 0 * Real.cos (π / 3 + boxUnit * v 0)), boxUnit * w 1 * v 2 + w 2] := by
  have hq : ∀ i : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) v := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h1 := ((hq 1).const_mul boxUnit).exp.const_mul 7
  have h2 := ((hq 0).const_mul boxUnit).const_add (π / 3)
  have h3 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => (![Real.cos (π / 3 + boxUnit * v 0),
      Real.sin (π / 3 + boxUnit * v 0), v 2] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi ![-Real.sin (π / 3 + boxUnit * v 0) • boxUnit •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3), Real.cos (π / 3 + boxUnit * v 0) • boxUnit •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3), EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)]) v := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    exacts [h2.cos, h2.sin, hq 2]
  have h4 := h1.smul ((PiLp.hasFDerivAt_toLp 2 _).comp v h3)
  refine ⟨h4.differentiableAt, fun w => ?_⟩
  rw [show fderiv ℝ boxLift v = _ from h4.fderiv]
  ext i
  fin_cases i <;> simp <;> ring

/-- The coordinates reverse the orientation. -/
theorem det_fderiv_boxLift (v : EuclideanSpace ℝ (Fin 3)) : (fderiv ℝ boxLift v).det < 0 := by
  obtain ⟨hu, -⟩ := boxUnit_facts
  have e : (fderiv ℝ boxLift v : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (7 * Real.exp (boxUnit * v 1)) • Matrix.toLpLin 2 2
        !![-(boxUnit * Real.sin (π / 3 + boxUnit * v 0)),
            boxUnit * Real.cos (π / 3 + boxUnit * v 0), 0;
          boxUnit * Real.cos (π / 3 + boxUnit * v 0),
            boxUnit * Real.sin (π / 3 + boxUnit * v 0), 0; 0, boxUnit * v 2, 1] := by
    refine LinearMap.ext fun w => ?_
    refine ((hasFDerivAt_boxLift v).2 w).trans ?_
    rw [LinearMap.smul_apply]
    congr 1
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [ContinuousLinearMap.det, e, LinearMap.det_smul, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
    Matrix.det_fin_three]
  have h := Real.sin_sq_add_cos_sq (π / 3 + boxUnit * v 0)
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  simp
  nlinarith [mul_pos hu hu]

/-- The point of the product of the 2-sphere and the circle with the coordinates `v`. -/
def box (v : EuclideanSpace ℝ (Fin 3)) : Space := proj (boxLift v)

/-- The region of the coordinates. -/
def boxDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | v 0 ∈ Ioo (-4 : ℝ) 4 ∧ v 1 ∈ Ioo (-6 : ℝ) 2 ∧ v 2 ∈ Ioo (-1 : ℝ) 1}

/-- The coordinates are smooth. -/
theorem contDiff_boxLift : ContDiff ℝ ∞ boxLift := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[Real.cos (π / 3 + boxUnit * v 0), Real.sin (π / 3 + boxUnit * v 0), v 2] :
        EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have h' : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => 7 * Real.exp (boxUnit * v 1) := by
    fun_prop
  exact h'.smul h

/-- The coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_box (v : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) model ∞ box v := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint) (Eventually.of_forall fun w =>
      ContMDiffAt.comp w (contMDiffAt_proj (boxLift_ne_zero w))
        contDiff_boxLift.contMDiff.contMDiffAt) ?_
  have h : mfderiv (𝓡 3) model box v = _ := mfderiv_comp v
    (mdifferentiableAt_proj (boxLift_ne_zero v)) (hasFDerivAt_boxLift v).1.mdifferentiableAt
  rw [h]
  have hinj : Function.Injective (fderiv ℝ boxLift v) := LinearMap.ker_eq_bot.1 (by
    by_contra hk
    exact (det_fderiv_boxLift v).ne (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk))
  refine (bijective_mfderiv_proj (boxLift_ne_zero v)).comp ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ boxLift v).toLinearMap)).1 hinj⟩

/-- The planar radius in the region. -/
theorem exp_boxUnit_mul_mem {t : ℝ} :
    (-6 < t → 3 < 7 * Real.exp (boxUnit * t)) ∧ (t < 2 → 7 * Real.exp (boxUnit * t) < 64 / 7) := by
  obtain ⟨hu, -, he⟩ := boxUnit_facts
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : Real.exp (boxUnit * t) * (8 / 7) ^ 6 > 1 := by
      rw [← he, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.one_lt_exp_iff.2 ?_
      push_cast
      nlinarith
    norm_num at h1
    linarith
  · have h1 : Real.exp (boxUnit * t) < (8 / 7) ^ 2 := by
      rw [← he, ← Real.exp_nat_mul]
      refine Real.exp_lt_exp.2 ?_
      push_cast
      nlinarith
    norm_num at h1
    linarith

/-- The coordinates are injective in the region. -/
theorem injOn_box : InjOn box boxDomain := by
  obtain ⟨hu, hu', -⟩ := boxUnit_facts
  have hn : ∀ v ∈ boxDomain, 3 < ‖boxLift v‖ ∧ ‖boxLift v‖ < 13 := by
    rintro v ⟨-, ⟨h1, h2⟩, h3, h4⟩
    have h := norm_boxLift_sq v
    have a1 := exp_boxUnit_mul_mem.1 h1
    have a2 := exp_boxUnit_mul_mem.2 h2
    set r := 7 * Real.exp (boxUnit * v 1)
    have h5 : v 2 ^ 2 ≤ 1 := by nlinarith
    constructor
    · nlinarith [norm_nonneg (boxLift v), mul_nonneg (sq_nonneg r) (sq_nonneg (v 2))]
    · nlinarith [norm_nonneg (boxLift v), mul_le_mul_of_nonneg_left h5 (sq_nonneg r)]
  intro v hv w hw h
  have e : boxLift v = boxLift w := eq_of_proj_eq (boxLift_ne_zero v) (boxLift_ne_zero w) h
    (by linarith [(hn v hv).1, (hn w hw).2]) (by linarith [(hn v hv).2, (hn w hw).1])
  have e0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) e
  have e1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) e
  have e2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) e
  simp [boxLift] at e0 e1 e2
  have cs := Real.sin_sq_add_cos_sq (π / 3 + boxUnit * v 0)
  have cs' := Real.sin_sq_add_cos_sq (π / 3 + boxUnit * w 0)
  have hr : Real.exp (boxUnit * v 1) = Real.exp (boxUnit * w 1) := by
    rw [← sq_eq_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le]
    generalize Real.exp (boxUnit * v 1) = a at e0 e1
    generalize Real.exp (boxUnit * w 1) = b at e0 e1
    linear_combination (a * Real.cos (π / 3 + boxUnit * v 0) +
      b * Real.cos (π / 3 + boxUnit * w 0)) * e0 / 7 + (a * Real.sin (π / 3 + boxUnit * v 0) +
      b * Real.sin (π / 3 + boxUnit * w 0)) * e1 / 7 - a ^ 2 * cs + b ^ 2 * cs'
  rw [hr] at e0 e2
  have hp := (Real.exp_pos (boxUnit * w 1)).ne'
  have h1 : v 1 = w 1 := mul_left_cancel₀ hu.ne' (Real.exp_injective hr)
  have h2 : v 2 = w 2 := by simpa [hp] using e2
  have h0 : Real.cos (π / 3 + boxUnit * v 0) = Real.cos (π / 3 + boxUnit * w 0) := by
    simpa [hp] using e0
  have hm : ∀ v ∈ boxDomain, π / 3 + boxUnit * v 0 ∈ Icc 0 π := by
    rintro v ⟨⟨h1, h2⟩, -⟩
    have := Real.pi_gt_three
    constructor <;> nlinarith
  have h3 := add_left_cancel (Real.injOn_cos (hm v hv) (hm w hw) h0)
  ext i
  fin_cases i
  exacts [mul_left_cancel₀ hu.ne' h3, h1, h2]

/-- The box of the isotopy lies in the region. -/
theorem fingerBox_subset : fingerBox ⊆ boxDomain := fun v hv => by
  have h0 : v 0 ∈ Icc (-3 : ℝ) 3 := hv 0
  have h1 : v 1 ∈ Icc (-5 : ℝ) (3 / 2) := hv 1
  have h2 : v 2 ∈ Icc (-(1 / 5) : ℝ) (1 / 5) := hv 2
  exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    by linarith [h2.1], by linarith [h2.2]⟩

/-- The height in the coordinates of the box depends on the third coordinate only. -/
theorem height_box (v : EuclideanSpace ℝ (Fin 3)) :
    height (box v) = (√(1 + v 2 ^ 2))⁻¹ * v 2 := by
  have hr : 0 < 7 * Real.exp (boxUnit * v 1) := by positivity
  have h : ‖boxLift v‖ = 7 * Real.exp (boxUnit * v 1) * √(1 + v 2 ^ 2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_boxLift_sq, mul_pow _ (√_),
      Real.sq_sqrt (by positivity)]
  rw [box, height_proj (boxLift_ne_zero v), h, boxLift, PiLp.smul_apply, smul_eq_mul, mul_inv]
  have e : (7 * Real.exp (boxUnit * v 1))⁻¹ * (7 * Real.exp (boxUnit * v 1)) = 1 :=
    inv_mul_cancel₀ hr.ne'
  show _ * (_ * v 2) = _
  linear_combination ((√(1 + v 2 ^ 2))⁻¹ * v 2) * e

/-- **The finger of the upper circle.**  A diffeomorphism of the product of the 2-sphere and the
circle keeps the height and is the identity outside the box; it carries the arc of the upper circle
in the box to the finger; and on the surface it keeps the third direction of the box. -/
theorem exists_fingerMap : ∃ Ψ : Space ≃ₘ^∞⟮model, model⟯ Space,
    (∀ p, height (Ψ p) = height p) ∧ (∀ p, p ∉ box '' fingerBox → Ψ p = p) ∧
    (∀ x ∈ Icc (-3 : ℝ) 3, Ψ (box !₂[x, 1, 0]) = box !₂[fingerX x, fingerY x, 0]) ∧
    ∀ v ∈ fingerBox, v 2 = 0 → ∃ w, w 2 = 0 ∧ Ψ (box v) = box w ∧
      (mfderiv model model Ψ (box v) (mfderiv (𝓡 3) model box v (EuclideanSpace.single 2 1)) :
        EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) model box w (EuclideanSpace.single 2 1) := by
  obtain ⟨φ, hφ, h2, hx, hz⟩ := exists_finger
  have hopen : IsOpen boxDomain := by
    have hp : ∀ i : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isOpen_Ioo.preimage (hp 0)).inter ((isOpen_Ioo.preimage (hp 1)).inter
      (isOpen_Ioo.preimage (hp 2)))
  obtain ⟨Ψ, -, hid, hΨ⟩ := Manifold.exists_diffeomorph_implantOn orientation hopen
    (fun p _ => isLocalDiffeomorphAt_box p) injOn_box hφ fingerBox_subset
  refine ⟨Ψ, fun p => ?_, hid, fun x hx3 => ?_, fun v hv hv2 => ?_⟩
  · by_cases hp : p ∈ box '' fingerBox
    · obtain ⟨v, hv, rfl⟩ := hp
      rw [hΨ v (fingerBox_subset hv), height_box, height_box, h2]
    · rw [hid p hp]
  · obtain ⟨h3, h4⟩ := hx3
    rw [hΨ, hx]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; norm_num, by simp⟩, by simp, by simp⟩
  · refine ⟨φ 1 v, by rw [h2, hv2], hΨ v (fingerBox_subset hv), ?_⟩
    set c : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun w t =>
      w + t • EuclideanSpace.single 2 1 with hc
    have c0 : ∀ w, c w 0 = w := fun w => by simp [hc]
    have hbox : ∀ w, MDifferentiableAt (𝓡 3) model box w := fun w =>
      (isLocalDiffeomorphAt_box w).mdifferentiableAt (by simp)
    have hline : ∀ w, HasFDerivAt (c w) ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single 2 1)) 0 := fun w =>
      ((hasFDerivAt_id (0 : ℝ)).smul_const _).const_add w
    have hcurve : ∀ w, (mfderiv 𝓘(ℝ, ℝ) model (box ∘ c w) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) model box w (EuclideanSpace.single 2 1) := by
      intro w
      rw [mfderiv_comp 0 (hbox _) (hline w).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        (hline w).fderiv]
      refine Eq.trans ?_ (congrArg (fun u => (mfderiv (𝓡 3) model box u
        (EuclideanSpace.single 2 1) : EuclideanSpace ℝ (Fin 3))) (c0 w))
      exact congrArg (mfderiv (𝓡 3) model box (c w 0)) (one_smul ℝ _)
    have hev : Ψ ∘ box ∘ c v =ᶠ[𝓝 0] box ∘ c (φ 1 v) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-(1 / 8)) (1 / 8) by norm_num)]
        with t ht
      have hd := fingerBox_subset hv
      have hct : c v t ∈ boxDomain := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [hc] using hd.1
        · simpa [hc] using hd.2.1
        · simp only [hc, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hv2]
          constructor <;> norm_num <;> linarith [ht.1, ht.2]
      show Ψ (box (c v t)) = box (φ 1 v + t • EuclideanSpace.single 2 1)
      rw [hΨ _ hct, ← hz v t (by rw [hv2]; norm_num)
        (by rw [hv2, zero_add]; exact abs_le.2 ⟨ht.1.le, ht.2.le⟩)]
    rw [← hcurve (φ 1 v), ← hev.mfderiv_eq]
    have hb : MDifferentiableAt 𝓘(ℝ, ℝ) model (box ∘ c v) 0 :=
      MDifferentiableAt.comp 0 (hbox _) (hline v).differentiableAt.mdifferentiableAt
    rw [mfderiv_comp (0 : ℝ) (Ψ.contMDiff.mdifferentiableAt (by simp)) hb]
    exact (congrArg (mfderiv model model Ψ (box v)) (hcurve v).symm).trans
      (congrArg (fun u => (mfderiv model model Ψ (box u)
        (mfderiv 𝓘(ℝ, ℝ) model (box ∘ c v) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3))) (c0 v).symm)

/-- The diffeomorphism which pushes a finger of the upper circle over the lower one. -/
def fingerMap : Space ≃ₘ^∞⟮model, model⟯ Space := exists_fingerMap.choose

/-- The diffeomorphism keeps the height. -/
theorem height_fingerMap (p : Space) : height (fingerMap p) = height p :=
  exists_fingerMap.choose_spec.1 p

/-- Outside the box the diffeomorphism is the identity. -/
theorem fingerMap_eq_self {p : Space} (hp : p ∉ box '' fingerBox) : fingerMap p = p :=
  exists_fingerMap.choose_spec.2.1 p hp

/-- The image of the arc of the upper circle in the box. -/
theorem fingerMap_box {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    fingerMap (box !₂[x, 1, 0]) = box !₂[fingerX x, fingerY x, 0] :=
  exists_fingerMap.choose_spec.2.2.1 x hx

/-- On the surface the diffeomorphism keeps the third direction of the box. -/
theorem exists_mfderiv_fingerMap {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ fingerBox)
    (hv2 : v 2 = 0) : ∃ w, w 2 = 0 ∧ fingerMap (box v) = box w ∧
      (mfderiv model model fingerMap (box v)
        (mfderiv (𝓡 3) model box v (EuclideanSpace.single 2 1)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) model box w (EuclideanSpace.single 2 1) :=
  exists_fingerMap.choose_spec.2.2.2 v hv hv2

end FurtherProofs.KuperbergExponent
