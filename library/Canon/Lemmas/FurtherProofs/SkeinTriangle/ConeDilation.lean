/-
Equations of the matrices of rank one along the rays.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootEquation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Cone

/-!
# Dilations of the symmetric matrices

Let local equations of the matrices of rank one have square roots on the double cover.  A dilation
of the matrices by a positive function lifts to the double cover.  So it keeps the equations, up to
factors and conjugation.

## Main result

* `FurtherProofs.SkeinTriangle.isConformalAt_comp_smul`: the equations along the rays.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.Orbifold (IsRootAt)
open scoped Manifold ContDiff Topology
open Filter Function Manifold Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

theorem smul_coneMap (t : ℝ) (x : ℝ × ProjectivePlane) :
    t • coneMap x = coneMap (t * x.1, x.2) :=
  (mul_smul t x.1 _).symm

/-- The matrices of rank one are covered by real points. -/
private theorem exists_eq_of_mem_cone {A : ℂ × EuclideanSpace ℝ (Fin 3)} (hA : A ∈ cone) :
    ∃ x : ℝ × ProjectivePlane, 0 < x.1 ∧ coneMap x = A := by
  obtain ⟨v, hv, rfl⟩ := hA
  have hz : (fun k => (v k : ℂ)) ≠ 0 := fun h => hv (PiLp.ext fun k =>
    Complex.ofReal_eq_zero.1 (congrFun h k))
  refine ⟨_, sum_norm_sq_pos hz, (coneMap_mk hz).trans ?_⟩
  simp [vectorMap]

/-- The multiples of the matrices of rank one have rank one. -/
theorem smul_mem_cone_iff {A : ℂ × EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 0 < t) :
    t • A ∈ cone ↔ A ∈ cone := by
  have key {A : ℂ × EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 0 < t) (hA : A ∈ cone) :
      t • A ∈ cone := by
    obtain ⟨x, hx, rfl⟩ := exists_eq_of_mem_cone hA
    rw [smul_coneMap, coneMap_mem_cone_iff (mul_pos ht hx)]
    exact (coneMap_mem_cone_iff hx).1 hA
  refine ⟨fun h => ?_, key ht⟩
  rw [← inv_smul_smul₀ ht.ne' A]
  exact key (inv_pos.2 ht) h

variable {ι : Type*} {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))}
  {e : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ} {s : ℂ × EuclideanSpace ℝ (Fin 3) → ℝ}
  {A : ℂ × EuclideanSpace ℝ (Fin 3)}

/-- Square roots of the equations after a dilation. -/
private theorem isRootAt_comp_smul {f : ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
    {w : ℝ × ProjectivePlane → ℂ} {x : ℝ × ProjectivePlane}
    (hs : ∀ᶠ B in 𝓝 (coneMap x), ContDiffAt ℝ ∞ s B) (hs0 : 0 < s (coneMap x))
    (hw : IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap f w
      (s (coneMap x) * x.1, x.2)) :
    IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap
      (fun A => f (s A • A)) (fun y => w (s (coneMap y) * y.1, y.2)) x := by
  let φ (y : ℝ × ProjectivePlane) : ℝ × ProjectivePlane := (s (coneMap y) * y.1, y.2)
  have h1 : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ φ y := by
    filter_upwards [contMDiff_coneMap.continuous.continuousAt.eventually hs] with y hy
    exact ((hy.contMDiffAt.comp y (contMDiff_coneMap y)).smul contMDiffAt_fst).prodMk
      contMDiffAt_snd
  have h2 := h1.self_of_nhds.continuousAt
  refine ⟨.of_forall contMDiff_coneMap, ?_, ?_, fun v hv hv' => ?_⟩
  · filter_upwards [h1, h2.eventually hw.eventually_contMDiffAt] with y h3 h4 using h4.comp y h3
  · filter_upwards [h2.eventually hw.eventually_sq] with y hy
    rw [smul_coneMap]
    exact hy
  have hφ := h1.self_of_nhds.mdifferentiableAt (by simp)
  have hc := contMDiff_coneMap.mdifferentiable (n := ∞) (by simp)
  have hsd := hs.self_of_nhds.differentiableAt (by simp)
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) φ x v = 0 := by
    refine hw.eq_zero _ ?_ ?_
    · have h4 := (hc (φ x)).hasMFDerivAt.comp x hφ.hasMFDerivAt
      have h5 := (hsd.hasFDerivAt.smul (hasFDerivAt_id _)).hasMFDerivAt.comp x (hc x).hasMFDerivAt
      have h6 := hasMFDerivAt_unique h4
        (h5.congr_of_eventuallyEq (.of_forall fun y => (smul_coneMap _ y).symm))
      exact (congrArg (fun L => L v) h6).trans ((congrArg (s (coneMap x) •
        ContinuousLinearMap.id ℝ (ℂ × EuclideanSpace ℝ (Fin 3)) +
          (fderiv ℝ s (coneMap x)).smulRight (coneMap x)) hv).trans (map_zero _))
    · have h4 := mfderiv_comp x
        (hw.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) hφ
      exact (congrArg (fun L => L v) h4).symm.trans hv'
  have h4 := ((hsd.hasFDerivAt.hasMFDerivAt.comp x (hc x).hasMFDerivAt).mul
    (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 4) (x := x))).prodMk
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 4) (x := x))
  have h5 := (congrArg (fun L => L v) h4.mfderiv).symm.trans h3
  obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
  have h8 : s (coneMap x) * (v.1 : ℝ) + x.1 * fderiv ℝ s (coneMap x) 0 = 0 := (congrArg
    (fun B => s (coneMap x) * (v.1 : ℝ) + x.1 * fderiv ℝ s (coneMap x) B) hv).symm.trans h6
  rw [map_zero, mul_zero, add_zero] at h8
  exact Prod.ext ((mul_eq_zero.1 h8).resolve_left hs0.ne') h7

/-- **Equations along the rays.**  A dilation by a positive function keeps the equations, up to
factors and conjugation. -/
theorem isConformalAt_comp_smul
    (he : IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U e)
    (hw : ∀ i, ∀ x : ℝ × ProjectivePlane, 0 < x.1 → coneMap x ∈ U i → ∃ w,
      IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap (e i) w x)
    (hA : A ∈ cone) (hs : ∀ᶠ B in 𝓝 A, ContDiffAt ℝ ∞ s B) (hs0 : 0 < s A) {i j : ι}
    (hi : s A • A ∈ U i) (hj : A ∈ U j) :
    IsConformalAt 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) (fun A => e i (s A • A)) (e j) A := by
  have hE {k : ι} {B : ℂ × EuclideanSpace ℝ (Fin 3)} (hB : B ∈ U k) : ContDiffAt ℝ ∞ (e k) B :=
    (he.contMDiffOn k).contDiffOn.contDiffAt ((he.isOpen k).mem_nhds hB)
  have h1 := hs.self_of_nhds.differentiableAt (by simp)
  have h2 : Surjective (mfderiv 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ)
      (fun A => e i (s A • A)) A) := by
    have h3 := he.surjective hi ((smul_mem_cone_iff hs0).2 hA)
    have h4 := ((hE hi).differentiableAt (by simp)).hasFDerivAt
    rw [mfderiv_eq_fderiv] at h3 ⊢
    -- the equation vanishes along the ray
    have h5 : fderiv ℝ (e i) (s A • A) A = 0 := by
      have h6 : HasDerivAt (fun t : ℝ => t • A) A (s A) := by
        simpa using (hasDerivAt_id (s A)).smul_const A
      refine ((h4.comp_hasDerivAt (s A) h6).congr_of_eventuallyEq (f₁ := fun _ => 0) ?_).unique
        (hasDerivAt_const _ _)
      filter_upwards [h6.continuousAt.eventually ((he.isOpen i).mem_nhds hi), lt_mem_nhds hs0]
        with t ht ht0 using ((he.eq_zero_iff ht).2 ((smul_mem_cone_iff ht0).2 hA)).symm
    have h6 := HasFDerivAt.comp (f := fun A => s A • A) A h4
      (h1.hasFDerivAt.smul (hasFDerivAt_id A))
    intro c
    obtain ⟨v, rfl⟩ : ∃ v : ℂ × EuclideanSpace ℝ (Fin 3), fderiv ℝ (e i) (s A • A) v = c := h3 c
    refine ⟨(s A)⁻¹ • v, (congrArg (fun L => L ((s A)⁻¹ • v)) h6.fderiv).trans ?_⟩
    change fderiv ℝ (e i) (s A • A) (s A • (s A)⁻¹ • v + fderiv ℝ s A ((s A)⁻¹ • v) • A) = _
    rw [map_add, map_smul _ _ A, h5, smul_zero, add_zero, smul_inv_smul₀ hs0.ne']
  obtain ⟨x, hx, rfl⟩ := exists_eq_of_mem_cone hA
  obtain ⟨w, hw₁⟩ := hw j x hx hj
  obtain ⟨w', hw₂⟩ := hw i (s (coneMap x) * x.1, x.2) (mul_pos hs0 hx) (by rwa [← smul_coneMap])
  refine hw₁.isConformalAt (isRootAt_comp_smul hs hs0 hw₂) (by simp) ?_
    (fun _ => he.surjective hj hA) ?_ fun _ => h2
  · filter_upwards [(he.isOpen j).mem_nhds hj] with B hB using (hE hB).contMDiffAt
  · filter_upwards [hs, (h1.continuousAt.smul continuousAt_id).eventually
      ((he.isOpen i).mem_nhds hi)] with B hB hB'
    exact ((hE hB').comp B (hB.smul contDiffAt_id)).contMDiffAt

end FurtherProofs.SkeinTriangle
