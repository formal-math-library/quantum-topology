/-
A chart of the 3-sphere about the outer disc of a circle of the horizontal plane.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface
import Canon.Lemmas.Manifold.SphereInversion

/-!
# The outer disc of a circle

A circle of the horizontal plane bounds a second disc, through infinity.  The inversion gives
coordinates about it, in which the circle is the unit circle, with the same angle, and the vertical
unit vectors along it are those of space.

## Main results

* `FurtherNotions.outerChart R`: the chart.
* `FurtherNotions.outerChart_apply`: it is an inversion.
* `FurtherNotions.tangentMap_outerChart_vertical`: its differential along the circle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Lasagna.LevelSheet (Slice)
open Knot (stereoInv contMDiff_stereoInv)

noncomputable section

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

namespace FurtherNotions

variable {R : ℝ}

/-- The coordinates scaled, so that the circle has radius `1`. -/
def outerScale (R : ℝ) : Slice →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => -!₂[p.1.re / R, p.1.im / R, p.2 / R ^ 2]
      map_add' := fun p p' => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

theorem outerScale_apply (p : Slice) :
    outerScale R p = -!₂[p.1.re / R, p.1.im / R, p.2 / R ^ 2] := rfl

theorem injective_outerScale (hR : R ≠ 0) : Injective (outerScale R) := fun p p' h => by
  have h' : ∀ i : Fin 3, outerScale R p i = outerScale R p' i := fun i => by rw [h]
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  simp only [outerScale_apply, PiLp.neg_apply, Matrix.cons_val, neg_inj,
    div_left_inj' hR, div_left_inj' (pow_ne_zero 2 hR)] at h0 h1 h2
  exact Prod.ext (Complex.ext h0 h1) h2

/-- The chart about the outer disc of the circle of radius `R`. -/
def outerChart (R : ℝ) (p : Slice) : S3 := -stereoInv (outerScale R p)

theorem contMDiff_outerChart : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ (outerChart R) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_neg_sphere.comp (contMDiff_stereoInv.comp (outerScale R).contDiff.contMDiff)

theorem injective_outerChart (hR : R ≠ 0) : Injective (outerChart R) := fun _ _ h =>
  injective_outerScale hR (Knot.stereoInv_injective (neg_injective h))

theorem injective_mfderiv_outerChart (hR : R ≠ 0) (p : Slice) :
    Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) (outerChart R) p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h₁ : MDifferentiableAt 𝓘(ℝ, Slice) (𝓡 3) (stereoInv ∘ outerScale R) p :=
    (contMDiff_stereoInv.comp (outerScale R).contDiff.contMDiff).mdifferentiableAt (by simp)
  have h₂ : MDifferentiable (𝓡 3) (𝓡 3) fun x : S3 => -x :=
    (contMDiff_neg_sphere (m := ∞)).mdifferentiable (by simp)
  -- the antipode undoes itself
  have e : stereoInv ∘ outerScale R = (fun x : S3 => -x) ∘ outerChart R :=
    funext fun p => (neg_neg _).symm
  have hi : Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) (stereoInv ∘ outerScale R) p) := by
    rw [mfderiv_comp p (contMDiff_stereoInv.mdifferentiableAt (by simp))
      (outerScale R).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv]
    exact (Knot.mfderiv_stereoInv_injective _).comp (injective_outerScale hR)
  rw [e, mfderiv_comp p (h₂ _) (contMDiff_outerChart.mdifferentiableAt (by simp))] at hi
  exact Injective.of_comp hi

/-- **The chart is an inversion.** -/
theorem outerChart_apply (hR : R ≠ 0) {p : Slice} (hp : p ≠ 0) :
    outerChart R p = stereoInv ((‖p.1‖ ^ 2 + p.2 ^ 2 / R ^ 2)⁻¹ •
      !₂[R * p.1.re, R * p.1.im, p.2]) := by
  obtain ⟨w, h⟩ := p
  set D : ℝ := ‖w‖ ^ 2 + h ^ 2 / R ^ 2 with hD
  have hD0 : 0 < D := by
    by_cases hw : w = 0
    · have hh : h ≠ 0 := fun e => hp (Prod.ext hw e)
      positivity
    · have := norm_pos_iff.2 hw
      positivity
  set x : E3 := D⁻¹ • !₂[R * w.re, R * w.im, h] with hx
  have hn : ‖x‖ ^ 2 = R ^ 2 / D := by
    have e : D * R ^ 2 = (w.re ^ 2 + w.im ^ 2) * R ^ 2 + h ^ 2 := by
      rw [hD, Complex.sq_norm, Complex.normSq_apply]
      field_simp
    rw [hx, norm_smul, mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, norm_inv,
      Real.norm_of_nonneg hD0.le]
    simp only [Matrix.cons_val]
    field_simp
    linarith
  have hx0 : x ≠ 0 := fun e => by
    have h : 0 < R ^ 2 / D := by positivity
    rw [← hn, e, norm_zero] at h
    norm_num at h
  rw [← Manifold.neg_stereoInv_neg_inversion hx0]
  refine congrArg (fun y : E3 => -stereoInv y) ?_
  have hi : EuclideanGeometry.inversion 0 1 x = (‖x‖ ^ 2)⁻¹ • x := by
    simp [EuclideanGeometry.inversion, dist_zero_right]
  rw [hi, hn, outerScale_apply, hx, smul_smul]
  congr 1
  ext i
  fin_cases i <;> simp <;> field_simp

/-- The image of the velocity of a curve is the velocity of its image. -/
theorem tangentMap_of_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → S3}
    {c : ℝ → E} {t : ℝ} {p c' : E} (hq : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) q p)
    (hc : HasDerivAt c c' t) (hp : c t = p) :
    tangentMap 𝓘(ℝ, E) (𝓡 3) q (⟨p, c'⟩ : TangentBundle 𝓘(ℝ, E) E) =
      tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (q ∘ c) (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
  subst hp
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have h := (hq.hasMFDerivAt.comp t hc.hasFDerivAt.hasMFDerivAt).mfderiv
  change mfderiv 𝓘(ℝ, E) (𝓡 3) q (c t) c' = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (q ∘ c) t (1 : ℝ)
  rw [h]
  change _ = mfderiv 𝓘(ℝ, E) (𝓡 3) q (c t) ((1 : ℝ) • c')
  rw [one_smul]

/-- **The circles about the origin** are those of the chart, with the same angles; that of radius `R`
is the unit circle. -/
theorem outerChart_circle (hR : R ≠ 0) {r : ℝ} (hr : r ≠ 0) (φ : ℝ) :
    outerChart R ((R / r : ℝ) * Complex.exp (φ * Complex.I), 0) =
      stereoInv !₂[r * Real.cos φ, r * Real.sin φ, 0] := by
  have hRr : ((R / r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero hR hr)
  rw [outerChart_apply hR fun h => mul_ne_zero hRr (Complex.exp_ne_zero _) (congrArg Prod.fst h),
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> field_simp

/-- **The vertical unit vectors along the circle** are those of space. -/
theorem tangentMap_outerChart_vertical (hR : R ≠ 0) (φ : ℝ) :
    tangentMap 𝓘(ℝ, Slice) (𝓡 3) (outerChart R) (⟨(Complex.exp (φ * Complex.I), (0 : ℝ)),
      ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) =
      tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨!₂[R * Real.cos φ, R * Real.sin φ, 0],
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := by
  set x : E3 := !₂[R * Real.cos φ, R * Real.sin φ, 0] with hx
  set e : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he
  have hc : HasDerivAt (fun h : ℝ => ((Complex.exp (φ * Complex.I), h) : Slice))
      ((0 : ℂ), (1 : ℝ)) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hγ : HasDerivAt (fun h : ℝ => (1 + h ^ 2 / R ^ 2)⁻¹ • (x + h • e)) e 0 := by
    have h₁ : HasDerivAt (fun h : ℝ => 1 + h ^ 2 / R ^ 2) 0 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).pow 2).div_const (R ^ 2)).const_add 1
      simpa using h
    have h₂ : HasDerivAt (fun h : ℝ => x + h • e) e 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      rwa [one_smul] at h
    exact ((h₁.inv (by simp)).smul h₂).congr_deriv (by simp)
  rw [tangentMap_of_curve (contMDiff_outerChart.mdifferentiableAt (by simp)) hc rfl,
    tangentMap_of_curve (contMDiff_stereoInv.mdifferentiableAt (by simp)) hγ (by simp)]
  refine congrArg (fun f => tangentMap 𝓘(ℝ, ℝ) (𝓡 3) f _) (funext fun h => ?_)
  rw [comp_apply, comp_apply, outerChart_apply hR fun e => Complex.exp_ne_zero _
    (congrArg Prod.fst e), Complex.norm_exp_ofReal_mul_I, one_pow]
  congr 2
  ext i
  fin_cases i <;> simp [hx, he, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end FurtherNotions

end
