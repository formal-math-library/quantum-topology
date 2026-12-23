/-
The coordinates of the ends of the plane without two points.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Plane
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The ends of the plane without two points

Each end of the plane without two points is a half cylinder.  In the coordinates by the time and a
point of the circle the field of the time and the field of the rotation are orthonormal, and the
rotation from the standard frame to them depends on the point of the circle only.

## Main definitions

* `FurtherProofs.PropertyP.turnField`: the field of the rotation of the circle.
* `FurtherProofs.PropertyP.pantsEnd k`: the coordinates of the end `k`.
* `FurtherProofs.PropertyP.endDirection k`: the direction of the time.

## Main results

* `FurtherProofs.PropertyP.mfderiv_pantsEnd`: the derivative of the coordinates.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Real Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The field of the rotation of the circle which takes one unit of time. -/
def turnField (x : Circle) : TangentSpace (𝓡 1) x := (2 * π) • Surface.circleTangent x

theorem contMDiff_turnField :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞ fun x => (⟨x, turnField x⟩ : TangentBundle (𝓡 1) Circle) := by
  have h1 : ∀ s, (Surface.circleTangent (Circle.exp s) : EuclideanSpace ℝ (Fin 1)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s (1 : ℝ) := fun s =>
    (Surface.circleTangent_exp s).trans (one_smul _ _)
  obtain ⟨f, hf, hf'⟩ := exists_descend_field (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) isOpen_univ
    (fun s _ => isLocalDiffeomorph_circleExp s) (v := fun _ => (1 : ℝ))
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) fun s _ s' _ h => by
      rw [← h1, ← h1, h]
  have h2 : f = Surface.circleTangent := funext fun x => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective x
    exact (hf s (mem_univ s)).trans (h1 s).symm
  intro x
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  rw [h2] at hf'
  exact contMDiffAt_const.smul_section (hf' s (mem_univ s))

theorem mfderiv_coe_turnField (x : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) x (turnField x) =
      (2 * π * Complex.I * (x : ℂ) : ℂ) := by
  refine (map_smul _ _ _).trans ?_
  rw [Surface.mfderiv_coe_circleTangent]
  refine (Complex.real_smul (x := 2 * π) (z := Complex.I * (x : ℂ))).trans ?_
  push_cast
  ring

/-- The coordinates of the end `k`, by the time and an angle. -/
def pantsEnd (k : Fin 3) (p : ℝ × Circle) : pants :=
  ⟨pantsMap k (endPoint (max p.1 0 + 2) p.2),
    pantsMap_mem (endPoint_mem (add_nonneg (le_max_right _ _) zero_le_two) _) k⟩

/-- The direction of the time on the end `k`. -/
def endDirection (k : Fin 3) (x : Circle) : ℂ := ![-conj (x : ℂ), conj (x : ℂ), x] k

theorem coe_pantsEnd (k : Fin 3) {p : ℝ × Circle} (hp : 0 < p.1) :
    (pantsEnd k p : ℂ) = pantsMap k (endPoint (p.1 + 2) p.2) := by
  show pantsMap k (endPoint (max p.1 0 + 2) p.2) = _
  rw [max_eq_left hp.le]

theorem pantsTime_pantsEnd (k : Fin 3) {p : ℝ × Circle} (hp : 0 < p.1) :
    pantsTime (pantsEnd k p) = p.1 := by
  rw [coe_pantsEnd k hp, pantsTime_pantsMap k hp.le]

theorem exists_pantsEnd_eq {z : pants} (hz : 0 < pantsTime z) :
    ∃ k x, pantsEnd k (pantsTime z, x) = z := by
  obtain ⟨k, x, h⟩ := exists_pantsMap_eq z.2 hz
  exact ⟨k, x, Subtype.ext ((coe_pantsEnd k hz).trans h)⟩

theorem pantsEnd_eq_iff {k l : Fin 3} {p q : ℝ × Circle} (hp : 0 < p.1) (hq : 0 < q.1) :
    pantsEnd k p = pantsEnd l q ↔ k = l ∧ p = q := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h1 : p.1 = q.1 := by rw [← pantsTime_pantsEnd k hp, ← pantsTime_pantsEnd l hq, h]
  have h2 := congrArg Subtype.val h
  rw [coe_pantsEnd k hp, coe_pantsEnd l hq] at h2
  have h3 := pantsHeight_endPoint k (p.1 + 2) p.2
  have h4 := pantsHeight_endPoint l (q.1 + 2) q.2
  have h5 : k = l := by
    by_contra h5
    have h6 := pantsHeight_neg h5 (pantsEnd l q).2 (by rw [coe_pantsEnd l hq, h4]; linarith)
    rw [coe_pantsEnd l hq, ← h2, h3] at h6
    linarith
  subst h5
  refine ⟨rfl, Prod.ext h1 ?_⟩
  have h6 := congrArg (pantsMap k) h2
  rw [pantsMap_pantsMap, pantsMap_pantsMap, endPoint, endPoint, h1] at h6
  have h7 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h6
  exact inv_injective (Circle.coe_injective h7)

theorem contMDiff_endPoint : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
    fun p : ℝ × Circle => endPoint p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => ((Real.exp (-(2 * π * q.1)) / 4 : ℝ) : ℂ) * conj q.2 :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_fst).neg.exp.div_const 4)).mul
      (Complex.conjCLE.contDiff.comp contDiff_snd)
  have h2 := h1.comp_contMDiff (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1)
    (M := ℝ) (N := Circle) |>.prodMk_space (contMDiff_circle_coe.comp contMDiff_snd))
  refine h2.congr fun p => ?_
  show endPoint p.1 p.2 = _
  rw [endPoint, Circle.coe_inv_eq_conj]
  rfl

theorem contMDiffAt_pantsEnd (k : Fin 3) {p : ℝ × Circle} (hp : 0 < p.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (pantsEnd k) p := by
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_opens_iff, contMDiffWithinAt_univ]
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      fun p : ℝ × Circle => (p.1 + 2, p.2) :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  refine ((contDiffAt_pantsMap k (endPoint_ne_zero (p.1 + 2) p.2)).comp_contMDiffAt
    (f := fun p : ℝ × Circle => endPoint (p.1 + 2) p.2)
      ((contMDiff_endPoint.comp h1) p)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
  exact coe_pantsEnd k hq

/-- The direction of the time and the length of the fields. -/
theorem pantsDeriv_endPoint_mul (k : Fin 3) {t : ℝ} (ht : 0 ≤ t) (x : Circle) :
    pantsDeriv k (endPoint t x) * (endPoint t x * -(2 * π)) =
      pantsScale (pantsMap k (endPoint t x)) * endDirection k x := by
  rw [pantsScale_pantsMap k (endPoint_ne_zero t x) (norm_endPoint_le ht x)]
  set r := Real.exp (-(2 * π * t)) / 4
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h1 : endPoint t x = r * conj (x : ℂ) := by rw [endPoint, Circle.coe_inv_eq_conj]
  have h2 : ‖endPoint t x‖ = r := norm_endPoint t x
  have h3 : (x : ℂ) * conj (x : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have h4 : conj (x : ℂ) ≠ 0 := right_ne_zero_of_mul_eq_one h3
  rw [h2]
  fin_cases k
  · simp [pantsDeriv, endDirection, h1]
    ring
  · simp [pantsDeriv, endDirection, h1]
    ring
  · show -(endPoint t x ^ 2)⁻¹ * _ = ((2 * π * (r * ‖-(endPoint t x ^ 2)⁻¹‖) : ℝ) : ℂ) * x
    rw [norm_neg, norm_inv, norm_pow, h2, h1]
    push_cast
    field_simp
    linear_combination -h3

theorem endPoint_add_mul (t s : ℝ) (x : Circle) : endPoint (t + s) x =
    endPoint t x * Complex.exp (-(2 * π * s)) := by
  rw [endPoint, endPoint, mul_add, neg_add, Real.exp_add]
  push_cast
  ring

theorem endPoint_mul_exp (t s : ℝ) (x : Circle) : endPoint t (x * Circle.exp s) =
    endPoint t x * Complex.exp (-(s * Complex.I)) := by
  rw [endPoint, endPoint, mul_inv, Circle.coe_mul, ← Circle.exp_neg, Circle.coe_exp, mul_assoc]
  push_cast
  ring_nf

/-- **The derivative of the coordinates.** -/
theorem mfderiv_pantsEnd (k : Fin 3) {p : ℝ × Circle} (hp : 0 < p.1) (a b : ℝ) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) (pantsEnd k) p (a, b • turnField p.2) =
      (pantsScale (pantsEnd k p) * (endDirection k p.2 * (a + b * Complex.I)) : ℂ) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  let K := 𝓘(ℝ, ℝ).prod (𝓡 1)
  let γ : ℝ → ℝ × Circle := fun r => (t + a * r, Circle.exp s * Circle.exp (2 * π * b * r))
  have hγ0 : γ 0 = (t, Circle.exp s) := by simp [γ]
  -- the velocity of the curve
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => t + a * r) 0
      (ContinuousLinearMap.toSpanSingleton ℝ a) := by
    have h : HasDerivAt (fun r : ℝ => t + a * r) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add t
    exact h.hasFDerivAt.hasMFDerivAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1)
      (fun r : ℝ => Circle.exp s * Circle.exp (2 * π * b * r)) 0 :=
    (contMDiff_const.mul (contMDiff_circleExp.comp
      (contDiff_const.mul contDiff_id).contMDiff) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ _).mdifferentiableAt
        (by simp)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) K γ 0 _ := h1.prodMk h2.hasMFDerivAt
  have h4 : (mfderiv 𝓘(ℝ, ℝ) K γ 0 (1 : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1)) =
      (a, b • turnField (Circle.exp s)) := by
    rw [h3.mfderiv]
    refine Prod.ext (one_smul ℝ a) ((mfderiv_circleExp_mul_circleExp s (2 * π * b)).trans ?_)
    have h : ∀ v : EuclideanSpace ℝ (Fin 1), (2 * π * b) • v = b • (2 * π) • v := fun v => by
      rw [smul_smul, mul_comm b]
    exact (h _).trans (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => b • (2 * π) • v)
      ((one_smul ℝ _).symm.trans (Surface.circleTangent_exp s).symm))
  -- the curve in the plane
  set z := endPoint (t + 2) (Circle.exp s)
  have h5 : ∀ᶠ r in 𝓝 (0 : ℝ), (pantsEnd k (γ r) : ℂ) =
      pantsMap k (z * Complex.exp (-(2 * π * (a + b * Complex.I)) * r)) := by
    have h6 : Continuous fun r : ℝ => t + a * r := by fun_prop
    have h7 : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < t + a * r :=
      h6.continuousAt.eventually (lt_mem_nhds (by simpa using hp))
    filter_upwards [h7] with r hr
    refine (coe_pantsEnd k (p := γ r) hr).trans (congrArg _ ?_)
    show endPoint (t + a * r + 2) (Circle.exp s * Circle.exp (2 * π * b * r)) = _
    rw [add_right_comm, endPoint_mul_exp, endPoint_add_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h6 : HasDerivAt (fun r : ℝ => (pantsEnd k (γ r) : ℂ))
      ((z * -(2 * π * (a + b * Complex.I))) • pantsDeriv k z) 0 := by
    have h7 : HasDerivAt (fun r : ℝ => z * Complex.exp (-(2 * π * (a + b * Complex.I)) * r))
        (z * -(2 * π * (a + b * Complex.I))) 0 := by
      have h8 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul
        (-(2 * π * (a + b * Complex.I)))).cexp).const_mul z
      simpa using h8
    exact HasDerivAt.congr_of_eventuallyEq (HasDerivAt.scomp_of_eq 0
      (hasDerivAt_pantsMap k (endPoint_ne_zero _ _)) h7 (by simp [z])) h5
  have h7 : MDifferentiableAt K 𝓘(ℝ, ℂ) (pantsEnd k) (t, Circle.exp s) :=
    (contMDiffAt_pantsEnd k hp).mdifferentiableAt (by simp)
  have h8 := mfderiv_comp_apply_of_eq 0 h7 h3.mdifferentiableAt hγ0 (1 : ℝ)
  have h9 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (pantsEnd k ∘ γ) 0 :=
    MDifferentiableAt.comp_of_eq 0 h7 h3.mdifferentiableAt hγ0
  have h10 := mfderiv_comp_apply (g := (Subtype.val : pants → ℂ)) 0
    ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)) h9 (1 : ℝ)
  rw [mfderiv_opens_subtype_val] at h10
  have h11 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun r : ℝ => (pantsEnd k (γ r) : ℂ)) 0 (1 : ℝ) : ℂ) =
      (z * -(2 * π * (a + b * Complex.I))) • pantsDeriv k z := by
    rw [h6.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact one_smul ℝ _
  have h12 : (mfderiv K 𝓘(ℝ, ℂ) (pantsEnd k) (t, Circle.exp s)
      (mfderiv 𝓘(ℝ, ℝ) K γ 0 (1 : ℝ)) : ℂ) = (z * -(2 * π * (a + b * Complex.I))) •
        pantsDeriv k z := h8.symm.trans (h10.symm.trans h11)
  rw [h4] at h12
  have h13 : pantsDeriv k z * (z * -(2 * π)) =
      pantsScale (pantsMap k z) * endDirection k (Circle.exp s) :=
    pantsDeriv_endPoint_mul k (add_nonneg hp.le zero_le_two) (Circle.exp s)
  have h14 : (z * -(2 * π * (a + b * Complex.I))) • pantsDeriv k z =
      pantsScale (pantsMap k z) * (endDirection k (Circle.exp s) * (a + b * Complex.I)) := by
    rw [smul_eq_mul]
    linear_combination (a + b * Complex.I) * h13
  rw [coe_pantsEnd k hp]
  exact h12.trans h14

end FurtherProofs.PropertyP
