/-
The positive frame of the three-sphere along a framed knot of three-space.
-/
import Canon.Lemmas.Geometry.Conifold.NormalFrame
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.FurtherProofs.SkeinCount.SpherePoint

/-!
# Frames along framed knots

The inverse of the stereographic projection is conformal and reverses the orientation, so it takes
the negative frame of three-space that a framed knot determines to a positive frame of the sphere.

## Main result

* `SkeinCount.exists_isKnotFrame_of_framedLink`: the frame along the knot in the sphere.
-/

open ConifoldTransition Function Real
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SkeinCount

/-- Two vectors and their cross product in the opposite order are a negative frame. -/
theorem det_cross₃ (u a : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, a, cross₃ a u] = -‖cross₃ a u‖ ^ 2 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three, EuclideanSpace.norm_sq_eq]
  simp [Module.Basis.toMatrix_apply, cross₃, Fin.sum_univ_three]
  ring

/-- Let `S` map three-space to the three-sphere, conformally and with reversed orientation. The
image of a framed knot has a positive orthonormal frame, whose second vector is the unit velocity
and whose third vector has the direction of the normal part of the framing. -/
theorem exists_isKnotFrame_of_conformal
    {S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)} (hS : ContDiff ℝ ∞ S)
    (hinj : Injective S) (hS1 : ∀ x, ‖S x‖ = 1) {r : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hr : ∀ x, 0 < r x) (hin : ∀ x u v, ⟪fderiv ℝ S x u, fderiv ℝ S x v⟫ = r x ^ 2 * ⟪u, v⟫)
    (hdet : ∀ x u v w, (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![S x, fderiv ℝ S x u, fderiv ℝ S x v, fderiv ℝ S x w] =
        -r x ^ 3 * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w])
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4), IsKnotFrame (fun t => S (K.toFun 0 t)) T e₁ e₂ ∧
      (∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        ![S (K.toFun 0 t), T t, e₁ t, e₂ t]) ∧
      ∀ t, ∃ r b : ℝ, 0 < r ∧
        fderiv ℝ S (K.toFun 0 t) (K.framing 0 t) = r • e₁ t + b • T t := by
  set c := K.toFun 0 with hcdef
  set u := deriv c with hudef
  have hc : ContDiff ℝ ∞ c := K.toLink.contDiff 0
  have hu : ContDiff ℝ ∞ u := (contDiff_infty_iff_deriv.1 hc).2
  have hcp : Periodic c (2 * π) := K.toLink.periodic 0
  have hup : Periodic u (2 * π) := fun t => by
    rw [hudef, ← deriv_comp_add_const, show (fun x => c (x + 2 * π)) = c from funext hcp]
  have hu0 : ∀ t, u t ≠ 0 := K.toLink.deriv_ne_zero 0
  set a : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    K.framing 0 t - (⟪u t, K.framing 0 t⟫ / ⟪u t, u t⟫) • u t with hadef
  have huu : ∀ t, ⟪u t, u t⟫ ≠ 0 := fun t => inner_self_ne_zero.2 (hu0 t)
  have ha : ContDiff ℝ ∞ a := (K.contDiff_framing 0).sub
    (((hu.inner ℝ (K.contDiff_framing 0)).div (hu.inner ℝ hu) huu).smul hu)
  have hap : Periodic a (2 * π) := fun t => by
    simp [hadef, hup t, K.periodic_framing 0 t]
  have ha0 : ∀ t, a t ≠ 0 := fun t h => K.not_tangent 0 t _ (sub_eq_zero.1 h)
  have hua : ∀ t, ⟪u t, a t⟫ = 0 := fun t => by
    rw [hadef, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (huu t), sub_self]
  -- the third vector, with the opposite orientation
  set n : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => cross₃ (a t) (u t) with hndef
  have hn : ContDiff ℝ ∞ n := by
    have h1 : ∀ j, ContDiff ℝ ∞ fun t => u t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu
    have h2 : ∀ j, ContDiff ℝ ∞ fun t => a t j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp ha
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [hndef, cross₃] <;> fun_prop
  have hnp : Periodic n (2 * π) := fun t => by simp only [hndef, hup t, hap t]
  have hcr := fun t => inner_cross₃ (a t) (u t)
  have hn0 : ∀ t, n t ≠ 0 := fun t h => by
    have h1 := (hcr t).2.2
    rw [real_inner_comm (u t) (a t), hua, show cross₃ (a t) (u t) = 0 from h, inner_zero_left,
      zero_pow two_ne_zero, sub_zero] at h1
    exact mul_ne_zero (inner_self_ne_zero.2 (ha0 t)) (huu t) h1.symm
  -- the unit vector in the direction of the image of a field
  have hD : ∀ {v : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ v →
      ContDiff ℝ ∞ fun t => fderiv ℝ S (c t) (v t) := fun hv =>
    ((hS.fderiv_right (m := ∞) (by simp)).comp hc).clm_apply hv
  have hD0 : ∀ {t v}, v ≠ 0 → fderiv ℝ S (c t) v ≠ 0 := fun {t v} hv h => by
    have h1 := hin (c t) v v
    rw [h, inner_zero_left] at h1
    exact mul_ne_zero (pow_ne_zero 2 (hr _).ne') (inner_self_ne_zero.2 hv) h1.symm
  let U (v : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
    ‖fderiv ℝ S (c t) (v t)‖⁻¹ • fderiv ℝ S (c t) (v t)
  have hU : ∀ {v}, ContDiff ℝ ∞ v → (∀ t, v t ≠ 0) → ContDiff ℝ ∞ (U v) := fun hv h0 =>
    (((hD hv).norm ℝ fun t => hD0 (h0 t)).inv fun t => norm_ne_zero_iff.2 (hD0 (h0 t))).smul (hD hv)
  have hUp : ∀ {v}, Periodic v (2 * π) → Periodic (U v) (2 * π) := fun hv t => by
    simp only [U, hcp t, hv t]
  have hSd : ∀ x v, ⟪S x, fderiv ℝ S x v⟫ = 0 := fun x v => by
    have hd := (hS.differentiable (by simp) x).hasFDerivAt
    have h := (hd.inner ℝ hd).unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by
        show ⟪S y, S y⟫ = 1
        rw [real_inner_self_eq_norm_sq, hS1, one_pow]))
    have h1 := DFunLike.congr_fun h v
    simp [fderivInnerCLM_apply, real_inner_comm (S x)] at h1
    linarith
  have hperp : ∀ {t v w}, ⟪v, w⟫ = 0 → ⟪fderiv ℝ S (c t) v, fderiv ℝ S (c t) w⟫ = 0 :=
    fun {t v w} h => by rw [hin, h, mul_zero]
  have hγ : ∀ t, deriv (fun t => S (c t)) t = fderiv ℝ S (c t) (u t) := fun t =>
    ((hS.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt).deriv
  have hN : ∀ {v} t, v t ≠ 0 → ‖U v t‖ = 1 := fun t h0 => norm_smul_inv_norm (𝕜 := ℝ) (hD0 h0)
  refine ⟨U u, U a, U n, ⟨hS.comp hc, hU hu hu0, hU ha ha0, hU hn hn0, fun t => congrArg S (hcp t),
    hUp hup, hUp hap, hUp hnp, fun t => ?_, fun t => ?_, fun t => ?_,
    fun s t h => (K.toLink.injective (hinj h)).2⟩, fun t => ?_, fun t => ?_⟩
  · have hz : ∀ {v w : ℝ → EuclideanSpace ℝ (Fin 3)}, ⟪v t, w t⟫ = 0 → ⟪U v t, U w t⟫ = 0 :=
      fun h => by simp [U, inner_smul_left, inner_smul_right, hperp h]
    have hs : ∀ v : ℝ → EuclideanSpace ℝ (Fin 3), ⟪S (c t), U v t⟫ = 0 :=
      fun v => by simp [U, inner_smul_right, hSd]
    have sym : ∀ {x y : EuclideanSpace ℝ (Fin 4)}, ⟪x, y⟫ = 0 → ⟪y, x⟫ = 0 := fun {x y} h => by
      rwa [real_inner_comm]
    have h1 := hz (hua t)
    have h2 : ⟪U u t, U n t⟫ = 0 := hz (hcr t).2.1
    have h3 : ⟪U a t, U n t⟫ = 0 := hz (hcr t).1
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hS1, hN t (hu0 t), hN t (ha0 t), hN t (hn0 t), hs, sym (hs _), h1, sym h1, h2, sym h2,
        h3, sym h3]
  · rw [hγ]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.2 (hD0 (hu0 t))) _).symm
  · rw [hγ]
    exact hD0 (hu0 t)
  · have e : ![S (c t), U u t, U a t, U n t] = fun i =>
        ![1, ‖fderiv ℝ S (c t) (u t)‖⁻¹, ‖fderiv ℝ S (c t) (a t)‖⁻¹, ‖fderiv ℝ S (c t) (n t)‖⁻¹] i •
          ![S (c t), fderiv ℝ S (c t) (u t), fderiv ℝ S (c t) (a t), fderiv ℝ S (c t) (n t)] i := by
      ext i
      fin_cases i <;> simp [U]
    have h1 := fun v (hv : v ≠ 0) => inv_pos.2 (norm_pos_iff.2 (hD0 (t := t) (v := v) hv))
    have h2 := hr (c t)
    have h3 := norm_pos_iff.2 (hn0 t)
    have h4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det.toMultilinearMap.map_smul_univ
      ![1, ‖fderiv ℝ S (c t) (u t)‖⁻¹, ‖fderiv ℝ S (c t) (a t)‖⁻¹, ‖fderiv ℝ S (c t) (n t)‖⁻¹]
      ![S (c t), fderiv ℝ S (c t) (u t), fderiv ℝ S (c t) (a t), fderiv ℝ S (c t) (n t)]
    rw [e]
    refine lt_of_lt_of_eq (smul_pos ?_ ?_) h4.symm
    · rw [Fin.prod_univ_four]
      exact mul_pos (mul_pos (mul_pos one_pos (h1 _ (hu0 t))) (h1 _ (ha0 t))) (h1 _ (hn0 t))
    · refine lt_of_lt_of_eq ?_ (hdet (c t) (u t) (a t) (n t)).symm
      rw [det_cross₃, neg_mul_neg]
      positivity
  · have h1 : K.framing 0 t = a t + (⟪u t, K.framing 0 t⟫ / ⟪u t, u t⟫) • u t :=
      (sub_add_cancel _ _).symm
    have h2 := norm_pos_iff.2 (hD0 (t := t) (ha0 t))
    refine ⟨_, ⟪u t, K.framing 0 t⟫ / ⟪u t, u t⟫ * ‖fderiv ℝ S (c t) (u t)‖, h2, ?_⟩
    rw [mul_smul, smul_inv_smul₀ h2.ne',
      smul_inv_smul₀ (norm_ne_zero_iff.2 (hD0 (hu0 t))), ← map_smul, ← map_add, ← h1]

/-- **The frame of a framed knot** of three-space, seen in the three-sphere. -/
theorem exists_isKnotFrame_of_framedLink (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4),
      IsKnotFrame (fun t => spherePoint (K.toFun 0 t)) T e₁ e₂ ∧
      (∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        ![spherePoint (K.toFun 0 t), T t, e₁ t, e₂ t]) ∧
      ∀ t, ∃ r b : ℝ, 0 < r ∧
        fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t) = r • e₁ t + b • T t :=
  exists_isKnotFrame_of_conformal contDiff_spherePoint injective_spherePoint norm_spherePoint
    (r := fun x => 2 / (1 + ‖x‖ ^ 2)) (fun _ => by positivity) inner_fderiv_spherePoint
    det_fderiv_spherePoint K

end SkeinCount
