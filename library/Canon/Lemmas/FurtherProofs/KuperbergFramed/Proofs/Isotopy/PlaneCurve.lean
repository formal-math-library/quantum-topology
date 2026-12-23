/-
Circles of a Riemann surface as closed curves over the real plane, and as circles in a manifold.
-/
import Canon.Lemmas.FloerAnalysis.ISO.GraphSystems
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.MovingScalar

/-!
# Curves on the surface of a stage

The surface of a stage is a Riemann surface, its circles have period `2π`. The blocks of common
points are found on a surface over the real plane, where closed curves have period `1`. The circles
of a framed diagram are maps of the unit circle to the manifold. This file goes from one to the
other.

## Main definitions

* `planeCurve d h i`: a circle of a system, read over the real plane.
* `surfaceCircle ι γ s`: a closed curve on a surface in a manifold, as a circle with a base point.

## Main results

* `isTransverse_planeCurve`: transverse circles are transverse over the real plane.
* `isBasedCircle_surfaceCircle`: the circle is embedded and regular.
-/

open Set Function Module Topology Canon FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

section Plane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type*} [TopologicalSpace T]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T) {m n : Type*}
  {K L : Set S} {α : m → ℝ → S} {γ : n → ℝ → S}

/-- The velocity of a circle, read over the real plane. -/
theorem mfderiv_comp_two_pi (hγ : IsCircleSystem K γ) (i : n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => d (γ i (2 * π * t))) t (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d (γ i (2 * π * t)) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))
        ((2 * π) • curveVelocity (γ i) (2 * π * t)) := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ i) (2 * π * t) :=
    (hγ.contMDiff i).mdifferentiableAt (by simp)
  have h3 := h1.hasFDerivAt.hasMFDerivAt
  refine (mfderiv_comp_apply t (d.contMDiff.mdifferentiableAt (by simp))
    (h2.comp t h3.mdifferentiableAt) _).trans (congrArg _ ?_)
  refine (mfderiv_comp_apply t h2 h3.mdifferentiableAt _).trans ?_
  rw [h3.mfderiv]
  refine (congrArg _ (show (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) (1 : ℝ) =
    (2 * π) • (1 : ℝ) by simp)).trans ?_
  exact (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ i) (2 * π * t) : ℝ →L[ℝ] ℂ).map_smul _ _

/-- A circle of a system on a Riemann surface, read over the real plane. -/
def planeCurve (hγ : IsCircleSystem K γ) (i : n) : SimpleClosedCurve (𝓡 2) T where
  toFun t := d (γ i (2 * π * t))
  contMDiff_toFun :=
    d.contMDiff.comp ((hγ.contMDiff i).comp (contDiff_const.mul contDiff_id).contMDiff)
  periodic t := by simp only [mul_add, mul_one, hγ.periodic i (2 * π * t)]
  injective_mod s t h := by
    obtain ⟨k, hk⟩ := hγ.injective i _ _ (d.injective h)
    refine ⟨-k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    push_cast
    linarith
  immersion t h := by
    rw [mfderiv_comp_two_pi d hγ] at h
    exact smul_ne_zero Real.two_pi_pos.ne' (hγ.velocity_ne_zero i _)
      ((d.mfderivToContinuousLinearEquiv (by simp) (γ i (2 * π * t))).map_eq_zero_iff.1 h)

theorem planeCurve_apply (hγ : IsCircleSystem K γ) (i : n) (t : ℝ) :
    planeCurve d hγ i t = d (γ i (2 * π * t)) := rfl

/-- The points of the curve are those of the circle. -/
theorem range_planeCurve (hγ : IsCircleSystem K γ) (i : n) :
    (planeCurve d hγ i).range = d '' range (γ i) := by
  rw [← range_comp]
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨2 * π * t, rfl⟩)
    (range_subset_iff.2 fun t => ⟨t / (2 * π), ?_⟩)
  show d (γ i (2 * π * (t / (2 * π)))) = d (γ i t)
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- **Transverse circles are transverse over the real plane.** -/
theorem isTransverse_planeCurve (hα : IsCircleSystem L α) (hγ : IsCircleSystem K γ)
    (h : IsTransverse α γ) (j : m) (i : n) :
    (planeCurve d hα j).IsTransverse (planeCurve d hγ i) := by
  intro s t hst
  have hp : α j (2 * π * s) = γ i (2 * π * t) := d.injective hst
  set u := (2 * π) • curveVelocity (α j) (2 * π * s)
  set v := (2 * π) • curveVelocity (γ i) (2 * π * t)
  have h1 : signedArea u v ≠ 0 := by
    have h2 := h j i _ _ hp
    rw [signedArea] at h2 ⊢
    simp only [u, v, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (pow_ne_zero 2 Real.two_pi_pos.ne') h2)
    ring
  have h2 : Submodule.span ℝ ({u, v} : Set ℂ) = ⊤ := by
    refine eq_top_iff.2 fun w _ => Submodule.mem_span_pair.2
      ⟨signedArea w v / signedArea u v, signedArea u w / signedArea u v, ?_⟩
    simp only [signedArea] at h1 ⊢
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h1] <;> ring
  set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d (α j (2 * π * s))
  have hA : Surjective A := (d.mfderivToContinuousLinearEquiv (by simp) _).surjective
  have hu : (planeCurve d hα j).velocity s = A u := mfderiv_comp_two_pi d hα j s
  have hA' : ∀ q, α j (2 * π * s) = q →
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d q : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) v = A v := by
    rintro _ rfl
    rfl
  have hv : (planeCurve d hγ i).velocity t = A v := (mfderiv_comp_two_pi d hγ i t).trans (hA' _ hp)
  rw [hu, hv]
  show Submodule.span ℝ ({A u, A v} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤
  rw [← image_pair, ← ContinuousLinearMap.coe_coe A, ← Submodule.map_span, h2, Submodule.map_top]
  exact LinearMap.range_eq_top.2 hA

end Plane

section Circle

variable {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : T → M}
  {γ : SimpleClosedCurve (𝓡 2) T} {s : ℝ}

variable (ι γ s) in
/-- The closed curve `γ` on a surface in `M`, as a circle whose base point has the parameter `s`. -/
def surfaceCircle : Circle → M :=
  Manifold.circleDescent fun τ => ι (γ (s + τ / (2 * π)))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
variable (ι γ s) in
/-- The closed curve on the surface in terms of the angle is periodic. -/
theorem periodic_surfaceCircle : Periodic (fun τ => ι (γ (s + τ / (2 * π)))) (2 * π) := fun τ => by
  simp only [add_div, div_self Real.two_pi_pos.ne', ← add_assoc]
  exact congrArg ι (γ.periodic _)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The circle in terms of the angle. -/
theorem surfaceCircle_exp (τ : ℝ) :
    surfaceCircle ι γ s (Circle.exp τ) = ι (γ (s + τ / (2 * π))) :=
  Manifold.circleDescent_exp (periodic_surfaceCircle ι γ s) τ

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The points of the circle are those of the curve. -/
theorem range_surfaceCircle : range (surfaceCircle ι γ s) = ι '' γ.range := by
  rw [SimpleClosedCurve.range, ← range_comp]
  refine Subset.antisymm (range_subset_iff.2 fun w => ?_) (range_subset_iff.2 fun t =>
    ⟨Circle.exp (2 * π * (t - s)), ?_⟩)
  · obtain ⟨τ, rfl⟩ := Circle.exp_surjective w
    exact ⟨s + τ / (2 * π), (surfaceCircle_exp τ).symm⟩
  · rw [surfaceCircle_exp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne', add_sub_cancel]
    rfl

variable [T2Space M]

/-- **The circle is embedded and regular.** -/
theorem isBasedCircle_surfaceCircle (hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) (hιj : Injective ι)
    (hιi : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) ι x)) :
    IsBasedCircle (𝓡 3) (surfaceCircle ι γ s) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun τ : ℝ => ι (γ (s + τ / (2 * π))) :=
    hι.comp (γ.contMDiff_toFun.comp (contDiff_const.add (contDiff_id.div_const _)).contMDiff)
  have h2 : (fun τ : ℝ => surfaceCircle ι γ s (Circle.exp τ)) = fun τ => ι (γ (s + τ / (2 * π))) :=
    funext surfaceCircle_exp
  have hc : Continuous (surfaceCircle ι γ s) :=
    (Manifold.contMDiff_circleDescent h1 (periodic_surfaceCircle ι γ s)).continuous
  refine ⟨(hc.isClosedEmbedding fun z w hzw => ?_).isEmbedding, h2 ▸ h1, fun τ _ h0 => ?_⟩
  · obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨τ, rfl⟩ := Circle.exp_surjective w
    rw [surfaceCircle_exp, surfaceCircle_exp] at hzw
    obtain ⟨m, hm⟩ := γ.injective_mod _ _ (hιj hzw)
    refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
    have := Real.two_pi_pos
    field_simp at hm
    push_cast
    linarith
  · exact frameVelocity_ne_zero_of_curve (F := fun _ => LinearEquiv.refl ℝ _) hι hιi
      surfaceCircle_exp τ h0

end Circle

end FurtherProofs.KuperbergFramed
