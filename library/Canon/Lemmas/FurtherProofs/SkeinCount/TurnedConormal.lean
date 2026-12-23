/-
The conormals of a great circle that turns.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldPhase
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalBounds
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereFrame

/-!
# Turning conormals

The shifted conormal of a great circle is turned with the three-sphere.  It stays at a bounded
distance from its first position, but does not come close to it at infinity.

## Main results

* `SkeinCount.isKnotFrame_greatCircle`: the frame of the great circle.
* `SkeinCount.exists_norm_covectorMap_sub_le`: isometries move a shifted conormal a bounded
  distance.
* `SkeinCount.covectorMap_displacedTorus_facts`: they take it to a Lagrangian solid torus.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Real Set
open scoped ContDiff

noncomputable section

namespace SkeinCount

/-- The frame along the great circle. -/
theorem isKnotFrame_greatCircle : IsKnotFrame greatCircle (fun t => !₂[-sin t, cos t, 0, 0])
    (fun _ => EuclideanSpace.single 2 1) (fun _ => EuclideanSpace.single 3 1) where
  contDiff_curve := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_cos, contDiff_sin, contDiff_const, contDiff_const]
  contDiff_tangent := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_sin.neg, contDiff_cos, contDiff_const, contDiff_const]
  contDiff_normal₁ := contDiff_const
  contDiff_normal₂ := contDiff_const
  periodic_curve t := by simp [greatCircle]
  periodic_tangent t := by simp
  periodic_normal₁ _ := rfl
  periodic_normal₂ _ := rfl
  orthonormal := orthonormal_greatCircle
  deriv_eq t := by
    have h : ‖(!₂[-sin t, cos t, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      (orthonormal_greatCircle t).1 1
    rw [(hasDerivAt_greatCircle t).deriv, h, one_smul]
  deriv_ne_zero t := by
    rw [(hasDerivAt_greatCircle t).deriv]
    exact (orthonormal_greatCircle t).ne_zero 1
  injective _ _ := greatCircle_injective

/-- The rotation by the angle zero is the identity. -/
@[simp]
theorem rotate_zero : rotate 0 = .refl ℝ _ :=
  LinearIsometryEquiv.ext fun x => by
    ext i
    fin_cases i <;> simp [rotate_apply]

/-- The rotations are a group of one parameter. -/
theorem rotate_add (s t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    rotate (s + t) x = rotate s (rotate t x) := by
  ext i
  fin_cases i <;> simp [rotate_apply, cos_add, sin_add] <;> ring

/-- Rotations preserve the orientation. -/
theorem det_rotate_pos (s : ℝ) :
    0 < LinearMap.det ((rotate s).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) := by
  let f (s : ℝ) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (rotate s).toLinearEquiv
  have h : f s = f (s / 2) ∘ₗ f (s / 2) := LinearMap.ext fun x => by
    show rotate s x = rotate (s / 2) (rotate (s / 2) x)
    rw [← rotate_add, add_halves]
  show 0 < LinearMap.det (f s)
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

/-- Rotations depend smoothly on their angle. -/
theorem contDiff_rotate : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => rotate p.1 p.2 := by
  have hx (i : Fin 4) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => p.2 i :=
    contDiff_euclidean.1 contDiff_snd i
  have hc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => cos p.1 :=
    contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => sin p.1 :=
    contDiff_sin.comp contDiff_fst
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [(hc.mul (hx 0)).sub (hs.mul (hx 1)), (hs.mul (hx 0)).add (hc.mul (hx 1)),
    (hc.mul (hx 2)).add (hs.mul (hx 3)), (hc.mul (hx 3)).sub (hs.mul (hx 2))]

/-- The rotated covector depends smoothly on the angle and the covector. -/
theorem contDiff_covectorMap_rotate :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
      covectorMap (rotate p.1) p.2 := by
  have h := contDiff_snd (𝕜 := ℝ) (n := ∞) (E := ℝ)
    (F := EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
  have h1 := contDiff_rotate.comp (contDiff_fst.prodMk (contDiff_fst.comp h))
  have h2 := contDiff_rotate.comp (contDiff_fst.prodMk (contDiff_snd.comp h))
  exact h1.prodMk h2

/-- The action of the phases depends smoothly on the angle. -/
theorem contDiff_phase_exp : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
    phase ![Circle.exp q.1, Circle.exp (-q.1)] q.2 := by
  have h {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Fin 2) :
      ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
        (Circle.exp (f q.1) : ℂ) * q.2.2 a b := by
    simp only [Circle.coe_exp]
    exact (((Complex.ofRealCLM.contDiff.comp (hf.comp contDiff_fst)).mul contDiff_const).cexp).mul
      (by fun_prop)
  refine contDiff_snd.fst.prodMk (contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_)
  fin_cases b
  exacts [h contDiff_id a 0, h contDiff_neg a 1]

variable {γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- The rotated conormals are a smooth family. -/
theorem contDiff_covectorMap_rotate_comp (hF : IsKnotFrame γ T N N') (c : ℝ) : ContDiff ℝ ∞
    fun p : ℝ × ℝ × ℂ => covectorMap (rotate p.1) (displacedTorus γ T N N' c p.2) := by
  have h := contDiff_covectorMap_rotate.comp
    (contDiff_fst.prodMk ((hF.contDiff_displacedTorus c).comp (contDiff_snd (E := ℝ))))
  exact h

/-- Isometries of the sphere move a shifted conormal by a bounded distance. -/
theorem exists_norm_covectorMap_sub_le (hF : IsKnotFrame γ T N N') (c : ℝ) :
    ∃ C : ℕ → ℝ, ∀ (r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) k (θ φ s : ℝ),
      ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
        (covectorMap r (displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) -
          displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) (θ, φ, s)‖ ≤
        C k * (1 + exp (-s)) := by
  choose D hD0 hD using fun k =>
    (derivBoundOn_unitConormalTorus hF k).exists_le fun _ _ => zero_le_one
  choose E hE0 hE using fun k => (derivBoundOn_deviation hF c k).exists_le fun _ _ => (exp_pos _).le
  refine ⟨fun k => 2 * (D k + E k), fun r k θ φ s => ?_⟩
  let A : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (covectorMap r).toContinuousLinearEquiv - .id ℝ _
  have hA : ‖A‖ ≤ 2 := A.opNorm_le_bound zero_le_two fun x =>
    (norm_sub_le _ _).trans (by
      show ‖covectorMap r x‖ + ‖x‖ ≤ _
      rw [(covectorMap r).norm_map, two_mul])
  let f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    fun x => unitConormalTorus γ N N' (x.1, x.2.1)
  let g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    fun x => exp (-x.2.2) • ((0 : EuclideanSpace ℝ (Fin 4)), c • T x.1)
  have hf : ContDiff ℝ ∞ f :=
    hF.contDiff_unitConormalTorus.comp (contDiff_fst.prodMk contDiff_snd.fst)
  have hg : ContDiff ℝ ∞ g := contDiff_snd.snd.neg.exp.smul
    (contDiff_const.prodMk ((hF.contDiff_tangent.comp contDiff_fst).const_smul c))
  have he : (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
        (covectorMap r (displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) -
          displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) =
      A ∘ (f + g) := funext fun x => by
    have h := IsKnotFrame.displacedTorus_deviation (γ := γ) (T := T) (e₁ := N) (e₂ := N') c x.1
      x.2.1 x.2.2
    have hl (s a b) : liouvilleFlow s (a - b) = liouvilleFlow s a - liouvilleFlow s b := by
      simp [liouvilleFlow, smul_sub]
    rw [hl, liouvilleFlow_covectorMap, sub_eq_iff_eq_add'.1 h]
    rfl
  have hk : ‖iteratedFDeriv ℝ k (f + g) (θ, φ, s)‖ ≤ D k + E k * exp (-s) := by
    rw [iteratedFDeriv_add_apply (hf.of_le (mod_cast le_top)).contDiffAt
      (hg.of_le (mod_cast le_top)).contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add ((hD k k le_rfl _ trivial).trans_eq (mul_one _))
      (hE k k le_rfl _ trivial))
  rw [he]
  refine (A.norm_iteratedFDeriv_comp_left ((hf.add hg).of_le
    (mod_cast le_top)).contDiffAt le_rfl).trans ?_
  have := exp_pos (-s)
  refine (mul_le_mul hA hk (norm_nonneg _) zero_le_two).trans ?_
  nlinarith [hD0 k, hE0 k, mul_nonneg (hD0 k) this.le]

/-- Shifts of different size stay at a bounded distance. -/
theorem exists_norm_displacedTorus_sub_le (hF : IsKnotFrame γ T N N') :
    ∃ C : ℕ → ℝ, ∀ (c d : ℝ) k (θ φ s : ℝ), ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ × ℝ =>
      liouvilleFlow (-x.2.2)
        (displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
          displacedTorus γ T N N' d (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) (θ, φ, s)‖ ≤
        |c - d| * C k * exp (-s) := by
  choose E hE0 hE using fun k => (derivBoundOn_deviation hF 1 k).exists_le fun _ _ => (exp_pos _).le
  refine ⟨E, fun c d k θ φ s => ?_⟩
  let g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    fun x => exp (-x.2.2) • ((0 : EuclideanSpace ℝ (Fin 4)), (1 : ℝ) • T x.1)
  have hg : ContDiff ℝ ∞ g := contDiff_snd.snd.neg.exp.smul
    (contDiff_const.prodMk ((hF.contDiff_tangent.comp contDiff_fst).const_smul 1))
  have he : (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
        (displacedTorus γ T N N' c (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
          displacedTorus γ T N N' d (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) =
      (c - d) • g := funext fun x => by
    simp [g, displacedTorus, liouvilleFlow, sub_smul, smul_sub, smul_comm (exp _)]
  rw [he, iteratedFDeriv_const_smul_apply (hg.of_le (mod_cast le_top)).contDiffAt, norm_smul,
    norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hE k k le_rfl _ trivial) (abs_nonneg _)

/-- Isometries of the sphere take shifted conormals to Lagrangian solid tori off the sphere. -/
theorem covectorMap_displacedTorus_facts (hF : IsKnotFrame γ T N N') {c : ℝ} (hc : c ≠ 0)
    (r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (u : ℝ) :
    (IsProperSolidTorus fun x => covectorMap r (displacedTorus γ T N N' c x)) ∧
      (∀ x, covectorMap r (displacedTorus γ T N N' c x) ∈ cotangentSphere ∧
        (covectorMap r (displacedTorus γ T N N' c x)).2 ≠ 0) ∧
      IsLagrangianImmersion cotangentSphereTangent
        (canonicalForm + u • conifoldDiscrepancy (standardForm 0))
        fun x => covectorMap r (displacedTorus γ T N N' c x) := by
  have hm (x) : covectorMap r (displacedTorus γ T N N' c x) ∈ cotangentSphere ∧
      (covectorMap r (displacedTorus γ T N N' c x)).2 ≠ 0 := by
    refine ⟨(covectorMap_mem r _).2 ⟨(hF.inner_table x.1).1,
      (hF.inner_combination x.1 c x.2.re x.2.im).1⟩, fun h => ?_⟩
    have h0 := hF.norm_sq_displacedTorus_snd c x
    have h1 : (displacedTorus γ T N N' c x).2 = 0 := (map_eq_zero_iff _ r.injective).1 h
    rw [h1, norm_zero] at h0
    nlinarith [sq_nonneg ‖x.2‖, sq_pos_of_ne_zero hc]
  have hL := (hF.displacedTorus_isLagrangianImmersion c).isometry (covectorMap r)
    (fun _ _ => covectorMap_mem_tangent r _ _) fun _ _ _ => canonicalForm_covectorMap r _ _ _
  refine ⟨(hF.displacedTorus_isProperSolidTorus c).isometry _, hm, hL.1, fun x => ?_⟩
  rw [Pi.add_apply, Pi.smul_apply, conifoldDiscrepancy_coneForm _ (hm x).1 (hm x).2, smul_zero,
    add_zero]
  exact hL.2 x

end SkeinCount
