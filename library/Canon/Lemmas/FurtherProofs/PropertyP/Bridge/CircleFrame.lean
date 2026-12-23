/-
The frame of a product of a surface and a circle which is turned once about the circle.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CircleProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame

/-!
# The frame which is turned once about a circle

In polar coordinates the product of a surface and a plane without its origin is the cylinder over
the product of the surface and a circle.  The frame of the plane is turned once about the circle.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsTurnedFrame`: the frame of the product of a surface and a
  circle which is turned once about the circle.
* `FurtherProofs.PropertyP.annulusMap`: polar coordinates.

## Main results

* `FurtherProofs.PropertyP.IsCircleProduct.exists_isTurnedFrame`: the turned frame exists.
* `FurtherProofs.PropertyP.SurfaceNeck.IsTurnedFrame.mfderiv_annulusMap`: the derivative of polar
  coordinates in both frames.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Matrices

variable {s : ℍ[ℝ]} (hs : s * s = -1) {c d : ℂ} (hc : ‖c‖ = 1)
include hs hc

theorem normalMatrix_apply_zero (i : Fin 3) :
    normalMatrix s c 0 i.succ = 0 ∧ normalMatrix s c i.succ 0 = 0 := by
  rw [normalMatrix_eq_of hs hc]
  fin_cases i <;> exact ⟨rfl, rfl⟩

theorem normalMatrix_mul (hd : ‖d‖ = 1) :
    normalMatrix s c * normalMatrix s d = normalMatrix s (c * d) := by
  obtain ⟨x, hx, rfl⟩ := exists_sq_eq hc
  obtain ⟨y, hy, rfl⟩ := exists_sq_eq hd
  have hxy : ‖x * y‖ = 1 := by rw [norm_mul, hx, hy, one_mul]
  rw [mul_mul_mul_comm, normalMatrix_eq hs hx, normalMatrix_eq hs hy, normalMatrix_eq hs hxy,
    ← pairTurn_mul, unitQuaternion_mul hs]

/-- The rotation about the plane and that in the plane. -/
theorem planeMatrix_mul_pairTurn :
    planeMatrix s (complexMatrix c) * pairTurn (unitQuaternion s c) 1 = normalMatrix s c := by
  obtain ⟨x, hx, rfl⟩ := exists_sq_eq hc
  have h1 := star_mul_self_of_norm_eq_one (norm_unitQuaternion hs hx)
  rw [normalMatrix_eq hs hx, ← pairTurn_eq_planeMatrix hs hx, ← pairTurn_mul, mul_one,
    unitQuaternion_mul hs, ← mul_assoc]
  change pairTurn (star (unitQuaternion s x) * unitQuaternion s x * unitQuaternion s x)
    (unitQuaternion s x) = _
  rw [h1, one_mul]

end Matrices

theorem normalMatrix_one {s : ℍ[ℝ]} (hs : s * s = -1) : normalMatrix s 1 = 1 := by
  have h1 : unitQuaternion s 1 = 1 := by simp [unitQuaternion]
  have h2 := normalMatrix_eq hs (d := 1) norm_one
  rwa [mul_one, h1, pairTurn_one] at h2

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}

/-- The frame `f` of the product of a circle and the surface of the neck `K` is that of `K`, turned
once about the circle, and `v` is the direction of the circle in this frame. -/
structure SurfaceNeck.IsTurnedFrame (K : SurfaceNeck) (J : K × ℝ → N)
    (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y) (v : N → ℍ[ℝ]) : Prop where
  field_eq (q : K × ℝ) : v (J q) = normalField K.normal q.1
  mfderiv_eq (i : Fin 3) (q : K × ℝ) : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
    ((K.tangent i q.1, K.normal i q.1) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ∑ j : Fin 3, normalMatrix (v (J q)) (Complex.exp (q.2 * Complex.I)) i.succ j.succ • f j (J q)

/-- **The frame which is turned once about the circle.** -/
theorem IsCircleProduct.exists_isTurnedFrame [IsManifold (𝓡 3) ∞ N] {K : SurfaceNeck}
    {J : K × ℝ → N} (hJ : IsCircleProduct J) :
    ∃ (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y) (v : N → ℍ[ℝ]),
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧ K.IsTurnedFrame J f v := by
  obtain ⟨f, hf, hfJ⟩ := hJ.exists_frame K.isStableFrame
  obtain ⟨v, hv, hvJ⟩ := hJ.exists_comp_eq (F := fun q => normalField K.normal q.1)
    (K.isStableFrame.contMDiff_normalField.comp contMDiff_fst) fun _ _ => rfl
  obtain ⟨z, hz, hzJ⟩ := hJ.exists_comp_eq (I := 𝓘(ℝ, ℂ))
    (F := fun q => Complex.exp (-(q.2 * Complex.I)))
    (((Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp).contMDiff.comp contMDiff_snd)
    fun s t => by
      rw [Complex.ofReal_add, add_mul, neg_add, Complex.exp_add]
      push_cast
      rw [Complex.exp_neg (2 * _ * _), Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have hv1 : ∀ y, v y * v y = -1 := fun y => by
    obtain ⟨q, rfl⟩ := hJ.surjective y
    rw [hvJ]
    exact K.isStableFrame.normal_mul_self _
  have hz1 : ∀ y, ‖z y‖ = 1 := fun y => by
    obtain ⟨q, rfl⟩ := hJ.surjective y
    rw [hzJ, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  let A (y : N) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => normalMatrix (v y) (z y) i.succ j.succ
  have hA : ∀ y (c : ℂ), ‖c‖ = 1 → c * z y = 1 → ∀ i k, ∑ j : Fin 3,
      normalMatrix (v y) c i.succ j.succ * A y j k = if i = k then 1 else 0 := by
    intro y c hc hcz i k
    have h1 := congrFun (congrFun (normalMatrix_mul (hv1 y) hc (hz1 y)) i.succ) k.succ
    rw [hcz, normalMatrix_one (hv1 y), Matrix.mul_apply, Fin.sum_univ_succ,
      (normalMatrix_apply_zero (hv1 y) hc i).2, zero_mul, zero_add, Matrix.one_apply] at h1
    simpa [A] using h1
  have hA1 : ∀ y, IsUnit (A y).det := fun y => by
    have h1 : Matrix.of (fun i j => normalMatrix (v y) (conj (z y)) i.succ j.succ) * A y = 1 := by
      ext i k
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hA y _ ((Complex.norm_conj _).trans (hz1 y))
        (by rw [Complex.conj_mul', hz1]; simp) i k
    exact Matrix.isUnit_det_of_left_inverse h1
  refine ⟨fun i y => ∑ j, A y i j • f j y, v, ⟨fun {y} hy => (isLocalFrameOn_matrix_smul hf
    (hA1 y)).linearIndependent hy, fun {y} hy => (isLocalFrameOn_matrix_smul hf
      (hA1 y)).generating hy, fun i => ContMDiffOn.sum_section fun j _ =>
        (contMDiff_normalMatrix hv hz _ _).contMDiffOn.smul_section (hf.contMDiffOn j)⟩, hv, hvJ,
    fun i q => ?_⟩
  have h1 := hA (J q) (Complex.exp (q.2 * Complex.I)) (Complex.norm_exp_ofReal_mul_I _) (by
    rw [hzJ, Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]) i
  rw [hfJ]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

section Slice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {n : Fin 3 → S → ℝ} {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s}
  {J : S × ℝ → N} (hJ : IsCircleProduct J)

/-- The map from the product of a surface and the plane to the cylinder over its product with the
circle, whose time is the logarithm of the radius. -/
def annulusMap {S : Type} (J : S × ℝ → N) (t ε : ℝ) (p : ℂ × S) : ℝ × N :=
  (t + ε * Real.log ‖p.1‖, J (p.2, Complex.arg p.1))

include hJ

omit [IsManifold (𝓡 2) ∞ S] in
/-- The coordinates of the cylinder. -/
theorem IsCircleProduct.isPlaneAt_chart (hf : ∀ i q, mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
    ((u i q.1, n i q.1) : EuclideanSpace ℝ (Fin 2) × ℝ) = f i (J q)) (q : ℍ[ℝ]) (w : ℂ) (s : S) :
    IsPlaneAt (stableFrame planeFrame n u) (cylinderFrame f) q 1
      (fun p : ℂ × S => (p.1.re, J (p.2, p.1.im))) (w, s) := by
  have h0 := hJ.isLocalDiffeomorph.contMDiff
  have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun p : ℂ × S => p.1.re) (w, s)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 2)))) :=
    Complex.reCLM.hasMFDerivAt.comp (w, s) (hasMFDerivAt_fst (w, s))
  have h2 : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun p : ℂ × S => p.1.im) (w, s)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 2)))) :=
    Complex.imCLM.hasMFDerivAt.comp (w, s) (hasMFDerivAt_fst (w, s))
  have h3 := (h0.mdifferentiableAt (x := (s, w.im)) (by simp)).hasMFDerivAt.comp (w, s)
    ((hasMFDerivAt_snd (w, s)).prodMk h2)
  have h4 : ∀ (x : ℂ) (y : EuclideanSpace ℝ (Fin 2)), (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℂ × S => (p.1.re, J (p.2, p.1.im))) (w, s)
        ((x, y) : ℂ × EuclideanSpace ℝ (Fin 2)) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (x.re, mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (s, w.im)
        ((y, x.im) : EuclideanSpace ℝ (Fin 2) × ℝ)) := fun x y =>
    DFunLike.congr_fun (h1.prodMk h3).mfderiv ((x, y) : ℂ × EuclideanSpace ℝ (Fin 2))
  refine .of_frame ?_ fun i => ?_
  · exact ((Complex.reCLM.contMDiff.comp contMDiff_fst).prodMk (h0.comp (contMDiff_snd.prodMk
      (Complex.imCLM.contMDiff.comp contMDiff_fst)))).contMDiffAt
  refine Fin.cases ((h4 1 0).trans (Prod.ext Complex.one_re ?_)) (fun i =>
    (h4 (n i s • Complex.I) (u i s)).trans (Prod.ext (by simp : (n i s • Complex.I).re = 0) ?_)) i
  · rw [Complex.one_im]
    exact map_zero (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (s, w.im))
  · rw [Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
    exact hf i (s, w.im)

/-- The map to the cylinder is planar in the product frame. -/
theorem IsCircleProduct.isPlaneAt_annulusMap (h : IsStableFrame (𝓡 2) n u)
    (hf : ∀ i q, mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J q
      ((u i q.1, n i q.1) : EuclideanSpace ℝ (Fin 2) × ℝ) = f i (J q)) (t ε : ℝ) {w : ℂ}
    (hw : w ≠ 0) (s : S) :
    IsPlaneAt (stableFrame planeFrame n u) (cylinderFrame f) (normalField n s)
      (complexMatrix w⁻¹ * !![ε, 0; 0, 1]) (annulusMap J t ε) (w, s) := by
  have hs := h.normal_mul_self s
  obtain ⟨w, rfl⟩ : ∃ z, Complex.exp z = w := ⟨_, Complex.exp_log hw⟩
  have h1 : planeDeriv Complex.exp w = complexMatrix (Complex.exp w) := by
    have h1 : ∀ z, fderiv ℝ Complex.exp w z = Complex.exp w * z := fun z => by
      rw [((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).fderiv]
      simp [mul_comm]
    rw [planeDeriv, h1, h1]
    simp [complexMatrix]
  have h2 := h.isPlaneAt (Complex.contDiff_exp.contDiffAt (x := w)) s
  rw [h1] at h2
  have h3 := IsPlaneAt.comp (g := fun p : ℂ × S => (p.1.re, J (p.2, p.1.im))) (x := (w, s)) hs
    (isPlaneAt_time (f := f) (φ := fun x => t + ε * x) (by fun_prop) (normalField n s))
    (hJ.isPlaneAt_chart hf _ w s)
  have h4 : deriv (fun x => t + ε * x) w.re = ε := by
    simp
  rw [h4, one_mul] at h3
  refine IsPlaneAt.of_comp (k := annulusMap J t ε) (g := fun p : ℂ × S => (Complex.exp p.1, p.2)) hs
    ?_ h2 (by rw [← complexMatrix_mul, inv_mul_cancel₀ hw, complexMatrix_one]) (h3.congr ?_)
  · exact (isLocalDiffeomorphAt_of_analyticAt analyticAt_cexp (by
      simp [Complex.exp_ne_zero])).prodMap ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph s)
  · refine .of_forall fun p => Prod.ext ?_ (hJ.eq_iff.2 ⟨rfl, ?_⟩)
    · show t + ε * Real.log ‖Complex.exp p.1‖ = t + ε * p.1.re
      rw [Complex.norm_exp, Real.log_exp]
    · obtain ⟨k, hk⟩ := Complex.log_exp_exists p.1
      have h5 := congrArg Complex.im hk
      simp only [Complex.log_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im] at h5
      refine ⟨-k, ?_⟩
      simp at h5 ⊢
      linarith

end Slice

namespace SurfaceNeck.IsTurnedFrame

variable {K : SurfaceNeck} {J : K × ℝ → N} (h : K.IsTurnedFrame J f v)
include h

/-- The matrix of the map from a neck to the cylinder. -/
theorem mfderiv_annulusMap [IsManifold (𝓡 3) ∞ N] (hJ : IsCircleProduct J) (t ε : ℝ) {w : ℂ}
    (hw : w ≠ 0) (s : K) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) (annulusMap J t ε) (w, s)
        (stableFrame planeFrame K.normal K.tangent i (w, s)) =
      ∑ j, (planeMatrix (normalField K.normal s) (complexMatrix w⁻¹ * !![ε, 0; 0, 1] *
        complexMatrix (w / ‖w‖)) * pairTurn (unitQuaternion (normalField K.normal s) (w / ‖w‖)) 1)
          i j • cylinderFrame f j (annulusMap J t ε (w, s)) := by
  obtain ⟨f', -, hf'⟩ := hJ.exists_frame K.isStableFrame
  have hs := K.isStableFrame.normal_mul_self s
  have hw1 : ‖w / ‖w‖‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]
  have h1 : Complex.exp (Complex.arg w * Complex.I) = w / ‖w‖ := by
    rw [eq_div_iff (by simpa using hw), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have h2 : ∀ j, (cylinderFrame f' j (annulusMap J t ε (w, s)) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      ∑ k, normalMatrix (normalField K.normal s) (w / ‖w‖) j k •
        (cylinderFrame f k (annulusMap J t ε (w, s)) : ℝ × EuclideanSpace ℝ (Fin 3)) := fun j => by
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h4 : normalMatrix (normalField K.normal s) (w / ‖w‖) 0 0 = 1 := by
        rw [normalMatrix_eq_of hs hw1]
        rfl
      simp only [h4, (normalMatrix_apply_zero hs hw1 _).1, one_smul, zero_smul,
        Finset.sum_const_zero, add_zero]
      rfl
    · rw [(normalMatrix_apply_zero hs hw1 j).2, zero_smul, zero_add]
      have h5 := (hf' j (s, Complex.arg w)).symm.trans (h.mfderiv_eq j (s, Complex.arg w))
      rw [h.field_eq, h1] at h5
      have h6 : ∀ (a : Fin 3 → ℝ) (x : Fin 3 → EuclideanSpace ℝ (Fin 3)),
          ∑ k, a k • ((0, x k) : ℝ × EuclideanSpace ℝ (Fin 3)) = (0, ∑ k, a k • x k) := fun a x =>
        Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
      exact Eq.trans (congrArg (fun x => ((0, x) : ℝ × EuclideanSpace ℝ (Fin 3))) h5)
        (h6 _ fun k => f k (J (s, Complex.arg w))).symm
  rw [(hJ.isPlaneAt_annulusMap K.isStableFrame hf' t ε hw s).mfderiv_eq i, planeMatrix_mul hs _
    (complexMatrix (w / ‖w‖)), mul_assoc, planeMatrix_mul_pairTurn hs hw1]
  exact (Finset.sum_congr rfl fun j _ => congrArg _ (h2 j)).trans (sum_smul_sum_smul _ _ _ _)

end SurfaceNeck.IsTurnedFrame

/-- The matrix of a map which changes only the length of the radius is positive. -/
theorem det_and_trace_annulus {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w ≠ 0) :
    0 < (complexMatrix w⁻¹ * !![ε, 0; 0, 1] * complexMatrix (w / ‖w‖)).det ∧
      0 ≤ (complexMatrix w⁻¹ * !![ε, 0; 0, 1] * complexMatrix (w / ‖w‖)).trace := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, det_complexMatrix, det_complexMatrix, Matrix.det_fin_two_of]
    have h1 : w / ‖w‖ ≠ 0 := div_ne_zero hw (by simpa using hw)
    have h2 := norm_pos_iff.2 h1
    have h3 := norm_pos_iff.2 (inv_ne_zero hw)
    simp only [mul_one, mul_zero, sub_zero]
    positivity
  · have h1 : w / ‖w‖ = ‖w‖⁻¹ • w := by
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    have h2 : w⁻¹ = (Complex.normSq w)⁻¹ • conj w := by
      rw [Complex.inv_def, Complex.real_smul, mul_comm]
    have h3 := Complex.normSq_pos.2 hw
    rw [h1, h2, complexMatrix_smul, complexMatrix_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    have h4 : (complexMatrix (conj w) * !![ε, 0; 0, 1] * complexMatrix w).trace =
        (ε + 1) * (w.re ^ 2 + w.im ^ 2) := by
      simp [complexMatrix, Matrix.trace_fin_two]
      ring
    rw [h4]
    simp only [smul_eq_mul]
    positivity

end FurtherProofs.PropertyP
