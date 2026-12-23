/-
The frame of the neck around a surface of genus two in the frame of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.AxisPath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameSign

/-!
# The frame of a neck around a surface

In polar coordinates the product of an annulus and a surface is a cylinder over the product of the
circle and the surface.  The matrix of these coordinates in the frames of the two products is that
over one point of the circle, followed by a rotation of the plane.

## Main definitions

* `FurtherProofs.PropertyP.spiral r`: the polar coordinates, with the angle turned backwards.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_neckMatrix`
-/

open scoped Quaternion Matrix Manifold ContDiff
open Set Function Manifold Real
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The point of the plane with the radius `r t` and the angle `-2πs`, for the complex number
`t + is`. -/
def spiral (r : ℝ → ℝ) (w : ℂ) : ℂ := r w.re * ((Circle.exp (2 * π * w.im))⁻¹ : Circle)

section Spiral

variable {r : ℝ → ℝ}

theorem spiral_eq (r : ℝ → ℝ) (w : ℂ) :
    spiral r w = r w.re * Complex.exp (-(2 * π * w.im : ℝ) * Complex.I) := by
  rw [spiral, ← Circle.exp_neg, Circle.coe_exp, Complex.ofReal_neg]

theorem spiral_add (r : ℝ → ℝ) (w : ℂ) (s : ℝ) :
    spiral r (w + s * Complex.I) = ((Circle.exp (2 * π * s))⁻¹ : Circle) * spiral r w := by
  have h1 : (w + s * Complex.I).re = w.re := by simp
  have h2 : (w + s * Complex.I).im = w.im + s := by simp
  rw [spiral, spiral, h1, h2, mul_add, Circle.exp_add, mul_inv, Circle.coe_mul]
  ring

theorem contDiff_spiral (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (spiral r) := by
  rw [show spiral r = _ from funext (spiral_eq r)]
  have h1 : ContDiff ℝ ∞ fun w : ℂ => ((r w.re : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hr.comp Complex.reCLM.contDiff)
  have h2 : ContDiff ℝ ∞ fun w : ℂ => ((2 * π * w.im : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)
  exact h1.mul ((h2.neg.mul contDiff_const).cexp)

/-- The derivatives of the polar coordinates. -/
theorem fderiv_spiral (hr : ContDiff ℝ ∞ r) (t : ℝ) :
    fderiv ℝ (spiral r) t 1 = ((deriv r t : ℝ) : ℂ) ∧
      fderiv ℝ (spiral r) t Complex.I = ((-(2 * π * r t) : ℝ) : ℂ) * Complex.I := by
  have h1 : HasFDerivAt (spiral r) (fderiv ℝ (spiral r) t) t :=
    ((contDiff_spiral hr).differentiable (by simp) t).hasFDerivAt
  constructor
  · have h2 : HasDerivAt (fun h : ℝ => spiral r (t + h • 1)) ((deriv r t : ℝ) : ℂ) 0 := by
      have h3 : HasDerivAt (fun h => r (t + h)) (deriv r t) 0 := .comp_const_add t 0 (by
        rw [add_zero]
        exact (hr.differentiable (by simp) t).hasDerivAt)
      exact h3.ofReal_comp.congr_of_eventuallyEq (.of_forall fun h => by simp [spiral_eq])
    exact (h1.hasLineDerivAt 1).unique h2
  · have h2 : HasDerivAt (fun h : ℝ => spiral r (t + h • Complex.I))
        (((-(2 * π * r t) : ℝ) : ℂ) * Complex.I) 0 := by
      have h3 : HasDerivAt (fun h : ℝ => ((-(2 * π * h) : ℝ) : ℂ)) ((-(2 * π) : ℝ) : ℂ) 0 := by
        have h4 := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)).neg).ofReal_comp
        simpa using h4
      have h5 := ((h3.mul_const Complex.I).cexp).const_mul (r t : ℂ)
      refine (h5.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun h => ?_)
      · simp
        ring
      · simp [spiral_eq]
    exact (h1.hasLineDerivAt Complex.I).unique h2

end Spiral

section Neck

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {n : Fin 3 → R → ℝ} {u : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x}
  {n' : Fin 3 → S → ℝ} {u' : Fin 3 → (x : S) → TangentSpace (𝓡 2) x} {r : ℝ → ℝ} {v : R → ℂ}
  {d : R → S}

/-- The polar coordinates on the product of the plane and a surface, turned over the surface by
the function `v`. -/
def spiralMap (r : ℝ → ℝ) (v : R → ℂ) (d : R → S) (p : ℂ × R) : ℂ × S :=
  (spiral r p.1 * v p.2, d p.2)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ R] [IsManifold (𝓡 2) ∞ S] in
theorem contMDiff_spiralMap (hr : ContDiff ℝ ∞ r) (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v)
    (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ d) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (spiralMap r v d) :=
  (contMDiffOn_univ.1 (contMDiffOn_complex_mul
    ((contDiff_spiral hr).comp_contMDiff contMDiff_fst).contMDiffOn
      (hv.comp contMDiff_snd).contMDiffOn)).prodMk (hd.comp contMDiff_snd)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ R] [IsManifold (𝓡 2) ∞ S] in
/-- The derivative in the directions of the plane. -/
theorem mfderiv_spiralMap_plane (hr : ContDiff ℝ ∞ r) (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v)
    (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ d) (t : ℝ) (x : R)
    (z : ℂ) : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 2)) (spiralMap r v d) ((t : ℂ), x)
      ((z, 0) : ℂ × ℂ) = ((fderiv ℝ (spiral r) t z * v x, 0) : ℂ × EuclideanSpace ℝ (Fin 2)) := by
  have h1 := ((contMDiff_spiralMap hr hv hd ((t : ℂ), x)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun w : ℂ => (w, x)) t _ :=
    (hasMFDerivAt_id (t : ℂ)).prodMk (hasMFDerivAt_const x _)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (𝓡 2)) (fun w : ℂ => (spiral r w * v x, d x)) t _ :=
    (((contDiff_spiral hr).differentiable (by simp) t).hasFDerivAt.mul_const
      (v x)).hasMFDerivAt.prodMk (hasMFDerivAt_const (d x) _)
  have h4 := (h1.comp (t : ℂ) h2).mfderiv.symm.trans h3.mfderiv
  exact (congrArg (fun T : ℂ →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) => T z) h4).trans
    (Prod.ext (mul_comm (v x) (fderiv ℝ (spiral r) t z)) rfl)

/-- The components of a vector of the plane in a stable frame. -/
theorem sum_smul_stableFrame_plane (hn : IsStableFrame (𝓡 2) n' u') (a : ℂ) (w : ℂ × S) :
    ∑ k, (Fin.cons a.re (a.im • fun i => n' i w.2) : Fin 4 → ℝ) k • stableFrame planeFrame n' u' k w =
      ((a, 0) : ℂ × EuclideanSpace ℝ (Fin 2)) := by
  refine (sum_smul_stableFrame _ w).trans (Prod.ext ?_ ?_)
  · have h1 : ∑ i : Fin 3, (a.im * n' i w.2) * n' i w.2 = a.im := by
      simp only [mul_assoc, ← Finset.mul_sum, hn.sum_mul_self, mul_one]
    show a.re • (1 : ℂ) + (∑ i : Fin 3, (a.im * n' i w.2) * n' i w.2) • Complex.I = a
    rw [h1]
    simp
  · show ∑ i : Fin 3, (a.im * n' i w.2) • (u' i w.2 : EuclideanSpace ℝ (Fin 2)) = 0
    have h1 : ∑ i, n' i w.2 • (u' i w.2 : EuclideanSpace ℝ (Fin 2)) = 0 := hn.sum_smul w.2
    simp only [mul_smul, ← Finset.smul_sum, h1, smul_zero]

/-- **The matrix of the polar coordinates** in the frames of the products. -/
theorem exists_spiralMatrix (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hn' : IsStableFrame (𝓡 2) n' u')
    (hr : ContDiff ℝ ∞ r) (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v)
    (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ d) (t : ℝ) : ∃ B : R → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun x => B x i j) ∧
      (∀ x, (fun i => n i x) ᵥ* selfDualTurn (B x) =
        (-(2 * π * r t * deriv r t * ‖v x‖ ^ 2)) • fun i => n' i (d x)) ∧
      ∀ (s : ℝ) x i, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 2)) (spiralMap r v d)
        (t + s * Complex.I, x) (stableFrame planeFrame n u i (t + s * Complex.I, x)) =
          ∑ j, (B x * planeMatrix (normalField n' (d x))
            (complexMatrix ((Circle.exp (2 * π * s))⁻¹ : Circle))) i j •
              stableFrame planeFrame n' u' j (spiralMap r v d (t + s * Complex.I, x)) := by
  have hK := isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame hn'
  have hg := contMDiff_spiralMap hr hv hd
  let B : R → Matrix (Fin 4) (Fin 4) ℝ := fun x => Matrix.of fun i j =>
    hK.coeff j (spiralMap r v d ((t : ℂ), x)) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 2))
      (spiralMap r v d) ((t : ℂ), x) (stableFrame planeFrame n u i ((t : ℂ), x)))
  have hB : ∀ x i, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 2)) (spiralMap r v d) ((t : ℂ), x)
      (stableFrame planeFrame n u i ((t : ℂ), x)) =
        ∑ j, B x i j • stableFrame planeFrame n' u' j (spiralMap r v d ((t : ℂ), x)) := fun x i =>
    eq_sum_coeff hK _
  refine ⟨B, fun i j => ?_, fun x => ?_, fun s x i => ?_⟩
  · exact (contMDiff_coeff_mfderiv hK hg (contMDiff_stableFrame isLocalFrameOn_planeFrame hn i)
      j).comp (contMDiff_const.prodMk contMDiff_id)
  · let N' : Fin 3 → ℝ := fun i => n' i (d x)
    let T : ℂ × ℂ →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 2)) (spiralMap r v d) ((t : ℂ), x)
    let C (j : Fin 4) : ℂ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := hK.coeff j (spiralMap r v d ((t : ℂ), x))
    have h0 : ∀ (z : ℂ) j, C j (T (z, 0)) = (Fin.cons (fderiv ℝ (spiral r) t z * v x).re
        ((fderiv ℝ (spiral r) t z * v x).im • N') : Fin 4 → ℝ) j := fun z j =>
      (congrArg (C j) ((mfderiv_spiralMap_plane hr hv hd t x z).trans
        (sum_smul_stableFrame_plane hn' _ (spiralMap r v d ((t : ℂ), x))).symm)).trans
          (hK.coeff_sum_smul (mem_univ _) _ j)
    have h1 : B x 0 = _ := funext (h0 1)
    have h2 : ∑ i, n i x • B x i.succ = _ := funext fun j => by
      refine Eq.trans ?_ (h0 Complex.I j)
      have h3 : ((Complex.I, 0) : ℂ × ℂ) = ∑ i, n i x • ((n i x • Complex.I, u i x) : ℂ × ℂ) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sum, Prod.smul_fst, smul_smul, ← Finset.sum_smul, hn.sum_mul_self,
            one_smul]
        · simp only [Prod.snd_sum, Prod.smul_snd]
          exact (hn.sum_smul x).symm
      rw [h3, map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]
      rfl
    refine (vecMul_selfDualTurn h1 h2).trans (congrArg (· • N') ?_)
    have h3 := Complex.normSq_eq_norm_sq (v x)
    rw [Complex.normSq_apply] at h3
    rw [(fderiv_spiral hr t).1, (fderiv_spiral hr t).2]
    simp
    linear_combination (-(2 * π * r t * deriv r t)) * h3
  · let T : ℂ × R → ℂ × R := fun p => (p.1 + s * Complex.I, p.2)
    let c : Circle := (Circle.exp (2 * π * s))⁻¹
    let L : ℂ × S → ℂ × S := fun p => (c * p.1, p.2)
    have h1 : spiralMap r v d ∘ T = L ∘ spiralMap r v d := funext fun p =>
      Prod.ext ((congrArg (· * v p.2) (spiral_add r p.1 s)).trans (mul_assoc _ _ _)) rfl
    have h2 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) T ((t : ℂ), x)
        (.id ℝ (ℂ × ℂ)) :=
      (((hasFDerivAt_id (t : ℂ)).add_const (s * Complex.I)).hasMFDerivAt.comp ((t : ℂ), x)
        (hasMFDerivAt_fst ((t : ℂ), x))).prodMk (hasMFDerivAt_snd ((t : ℂ), x))
    have h3 := hn'.isPlaneAt (γ := fun z : ℂ => c * z) (w := (spiralMap r v d ((t : ℂ), x)).1)
      (contDiff_const.mul contDiff_id).contDiffAt (d x)
    rw [planeDeriv_eq_complexMatrix
      (by simpa using (hasDerivAt_id (spiralMap r v d ((t : ℂ), x)).1).const_mul (c : ℂ))] at h3
    have hT : T ((t : ℂ), x) = (t + s * Complex.I, x) := rfl
    have h4 := ((hg (T ((t : ℂ), x))).mdifferentiableAt (by simp)).hasMFDerivAt.comp ((t : ℂ), x) h2
    have h5 := ((h3.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp ((t : ℂ), x)
      ((hg ((t : ℂ), x)).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
        (.of_forall (congrFun h1))
    have h6 := h4.mfderiv.symm.trans h5.mfderiv
    rw [hT] at h6
    have h8 : (stableFrame planeFrame n u i (t + s * Complex.I, x) : ℂ × ℂ) =
        stableFrame planeFrame n u i ((t : ℂ), x) := Fin.cases rfl (fun i => rfl) i
    refine (congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 2)) (spiralMap r v d)
      (t + s * Complex.I, x)) h8).trans ((congrArg (fun A : ℂ × ℂ →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) =>
        A (stableFrame planeFrame n u i ((t : ℂ), x))) h6).trans ?_)
    let A : ℂ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) L (spiralMap r v d ((t : ℂ), x))
    have h7 : L (spiralMap r v d ((t : ℂ), x)) = spiralMap r v d (t + s * Complex.I, x) := by
      rw [← hT]
      exact (congrFun h1 ((t : ℂ), x)).symm
    refine (congrArg A (hB x i)).trans ((map_sum A _ _).trans ((Finset.sum_congr rfl fun j _ =>
      (map_smul A _ _).trans (congrArg (B x i j • ·) (h3.mfderiv_eq j))).trans
        ((sum_smul_sum_smul _ _ _ _).trans ?_)))
    exact congrArg (fun w => (∑ j, (B x * planeMatrix (normalField n' (d x)) (complexMatrix c)) i j •
      stableFrame planeFrame n' u' j w : ℂ × EuclideanSpace ℝ (Fin 2))) h7

end Neck

section Slices

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {α : Fin 2 → C(R, Circle)} {l : Fin 3} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x} {K : SurfaceNeck} {r : ℝ → ℝ} {v : R → ℂ}
  {d : R → K} {Φ : ℝ × (circleProductRoots α l).Cover → K.piece}

/-- **The frame of a neck around a surface** in the coordinates of a cylinder. -/
theorem SurfaceNeck.exists_neckMatrix (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hr : ContDiff ℝ ∞ r)
    (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v) (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ d)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ Φ)
    (hb : ∀ p, K.base (Φ p) = ((r p.1 : ℂ) * (((circleProductRoots α l).proj p.2).1⁻¹ : Circle) *
      v ((circleProductRoots α l).proj p.2).2, d ((circleProductRoots α l).proj p.2).2)) (t : ℝ) :
    ∃ B : R → Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun x => B x i j) ∧
      (∀ x, (fun i => n i x) ᵥ* selfDualTurn (B x) =
        (-(2 * π * r t * deriv r t * ‖v x‖ ^ 2)) • fun i => K.normal i (d x)) ∧
      ∀ (y) (A : Matrix (Fin 4) (Fin 4) ℝ), (∀ i, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ (t, y)
          (cylinderFrame ((circleProductRoots α l).liftFrame (circleProductFrame n u)) i (t, y)) =
            ∑ j, A i j • K.piece.frame j (Φ (t, y))) →
        A = B ((circleProductRoots α l).proj y).2 *
          planeMatrix (normalField K.normal (d ((circleProductRoots α l).proj y).2))
            (complexMatrix (((circleProductRoots α l).proj y).1⁻¹ : Circle)) := by
  obtain ⟨B, hB, hB', hB''⟩ := exists_spiralMatrix hn K.isStableFrame hr hv hd t
  refine ⟨B, hB, hB', fun y A hA => ?_⟩
  have h0 : ∀ i x, (α i x : ℂ) = (fun _ _ => 1 : Fin 2 → R → ℂ) i x ^ 2 *
    (circleRoots α).toFun i x := fun i x => by rw [one_pow, one_mul]; rfl
  obtain ⟨z, -, hz⟩ := exists_cylinderCover_eq h0 l (t, y)
  have h1 : K.base ∘ Φ ∘ cylinderCover h0 l = spiralMap r v d ∘ Prod.map id (circleRoots α).proj :=
    funext fun z => hb _
  obtain ⟨w, p⟩ := z
  obtain rfl : w.re = t := congrArg Prod.fst hz
  obtain rfl : sliceCover h0 l (w.im, p) = y := congrArg Prod.snd hz
  set x := (circleRoots α).proj p with hx
  have hw : (w.re + w.im * Complex.I : ℂ) = w := Complex.re_add_im w
  have h2 := ((SurfaceNeck.contMDiff_base _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (w, p)
    (((hΦ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (w, p)
      ((contMDiff_cylinderCover h0 l (fun _ => continuous_const) (w, p)).mdifferentiableAt
        (by simp)).hasMFDerivAt)
  have h3 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun z : ℂ × (circleRoots α).Cover => (z.1, (circleRoots α).proj z.2)) (w, p) _ :=
    (hasMFDerivAt_fst (w, p)).prodMk ((((RootData.contMDiff_proj (n := ∞)) p).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (w, p) (f := Prod.snd) (hasMFDerivAt_snd (w, p)))
  have h4 := (((contMDiff_spiralMap hr hv hd _).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (w, p) h3).congr_of_eventuallyEq (.of_forall (congrFun h1))
  have h5 := h2.mfderiv.symm.trans h4.mfderiv
  have h6 : ∀ i, ((stableFrame planeFrame n u i (w, x)) : ℂ × ℂ) =
      ((stableFrame planeFrame (fun i p => n i ((circleRoots α).proj p))
        ((circleRoots α).liftFrame u) i (w, p) : ℂ × ℂ).1,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (circleRoots α).proj p (stableFrame planeFrame
            (fun i p => n i ((circleRoots α).proj p)) ((circleRoots α).liftFrame u) i
              (w, p) : ℂ × ℂ).2) := fun i =>
    Fin.cases (Prod.ext rfl (map_zero _).symm)
      (fun i => Prod.ext rfl (RootData.mfderiv_proj_liftFrame i p).symm) i
  refine matrix_eq_of_sum_smul_eq K.isLocalFrameOn (w := spiralMap r v d (w, x)) fun i => ?_
  have h7 := hB'' w.im x i
  rw [hw] at h7
  refine Eq.trans ?_ ((congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 2))
    (spiralMap r v d) (w, x)) (h6 i)).symm.trans h7)
  refine Eq.trans ?_ (congrArg (fun T : ℂ × ℂ →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) =>
    T (stableFrame planeFrame (fun i p => n i ((circleRoots α).proj p))
      ((circleRoots α).liftFrame u) i (w, p))) h5)
  let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) K.base (Φ (w.re, sliceCover h0 l (w.im, p)))
  have h8 := (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ (w.re, sliceCover h0 l (w.im, p)))
    (mfderiv_cylinderCover (n := n) (u := u) h0 l (fun _ => continuous_const) (w, p) i)).trans (hA i)
  refine Eq.trans ?_ ((congrArg T h8).trans ((map_sum T _ _).trans (Finset.sum_congr rfl fun j _ =>
    (map_smul T _ _).trans (congrArg (A i j • ·) (SurfaceNeck.mfderiv_base_frame j _))))).symm
  exact congrArg (fun w => (∑ j, A i j • stableFrame planeFrame K.normal K.tangent j w :
    ℂ × EuclideanSpace ℝ (Fin 2))) (congrFun h1 (w, p)).symm

end Slices

end FurtherProofs.PropertyP
