/-
The exact two-forms reach the cokernel of the linearised equations at a monopole.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.Obstruction
import Canon.Lemmas.SeibergWitten.Generic.SliceObstruction

/-!
# Exact perturbations and the obstruction space

Let `f = (ψ, a)` be a smooth monopole with `ψ` not identically zero on a connected closed
three-manifold.  A square integrable triple `w` with function of mean zero that is orthogonal to
the image of the linearised equations in the slice is a smooth pair in the kernel of the linearised
equations.  If it is orthogonal to the exact forms `*dξ` as well, its one-form is closed, so `w` is
a gauge direction; these are in the image, and `w = 0`.

## Main results

* `FurtherProofs.MonopoleKnot.eq_zero_of_orthogonal_slice_of_orthogonal_exactForm`: transversality
  at smooth monopoles.
* `FurtherProofs.MonopoleKnot.eq_zero_of_orthogonal_fderiv_of_orthogonal_exactForm`: the same at
  the zeros of the equations in the slice.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold SeibergWitten
open Manifold.FrameHodge Manifold.SobolevEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
  {η : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}

section Smooth

variable (hη : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
  {f : Y → C₇} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ f)
  (hf0 : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)

include hu hη hf hf0 in
/-- A smooth triple orthogonal to the image of the linearised equations in the slice has constant
function, and its pair is in the kernel of the linearised equations. -/
theorem frameDeriv_eq_zero_of_orthogonal_slice {v : Y → V₈} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, V₈) ∞ v)
    (horth : ∀ b : Y → V₈, ContMDiff (𝓡 3) 𝓘(ℝ, V₈) ∞ b →
      ∫ x, ⟪tripleEquiv (v x), tripleEquiv (sliceSymbol he u x (f x)
        (b x, fun i => frameDeriv e i b x))⟫ ∂frameVolume e = 0) :
    (∀ i x, frameDeriv e i (fun y => (v y).2.2) x = 0) ∧
      ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2 (pairJetToTriple
        (tripleToPair (v x), fun i => frameDeriv e i (fun y => tripleToPair (v y)) x))) = 0 := by
  set p : Y → C₇ := fun x => tripleToPair (v x)
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ p := tripleToPair.contMDiff.comp hv
  set g : Y → ℝ := fun x => (v x).2.2
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g := ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).contMDiff.comp hv
  have hvsplit : v = fun x => pairToTriple (p x) + ((0, 0, g x) : V₈) := funext fun x => by
    simp [p, g]
  have heq (x : Y) : tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (p x, fun i => frameDeriv e i p x))) =
        (0, -((2 : ℝ) • fun i => frameDeriv e i g x)) := by
    have h := congrArg tripleToPair (linearizedValue_eq_of_orthogonal_slice he hu
      finrank_euclideanSpace_fin hf hv horth x)
    rw [linearizedValue, hvsplit, linearizationSymbol_pair_add_function he x (f x)
      (hp.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))] at h
    simp only [pairProj_apply, pairToTriple_apply, Prod.mk_add_mk, zero_add, add_zero,
      Prod.mk_sub_mk, sub_self, sub_zero, linearizationCross_function, map_add] at h
    rw [eq_sub_of_add_eq h]
    exact Prod.ext (by simp) (funext fun i => by simp)
  have hdg (i : Fin 3) (x : Y) : frameDeriv e i g x = 0 := by
    have h := integral_configurationPairing_linearization_gaugeDirectionField he hu hη hf hf0 hp hg
    have h1 (y : Y) : configurationPairing ((0, -((2 : ℝ) • fun i => frameDeriv e i g y)) : C₇)
        (gaugeDirectionField he u f g y) =
          (-4) * ⟪imQCLM (fun i => frameDeriv e i g y), imQCLM (fun i => frameDeriv e i g y)⟫ := by
      rw [inner_eq_coord]
      simp [configurationPairing, gaugeDirectionField, dotProduct, Fin.sum_univ_three]
      ring
    simp only [heq, h1, integral_const_mul] at h
    simpa using congrArg (imCoord i) (eq_zero_of_integral_inner_self he
      (imQCLM.continuous.comp (contMDiff_frameDeriv_pi he hg).continuous)
      ((mul_eq_zero.1 h).resolve_left (by norm_num)) x)
  refine ⟨hdg, fun x => (heq x).trans ?_⟩
  simp only [hdg]
  exact Prod.ext rfl (neg_eq_zero.2 (smul_zero _))

variable [ConnectedSpace Y]

include hu hη hf hf0 in
/-- **Transversality.**  At a smooth monopole with spinor not identically zero on a connected
manifold, the image of the linearised equations in the slice and the exact one-forms together are
dense in the square integrable triples with function of mean zero. -/
theorem eq_zero_of_orthogonal_slice_of_orthogonal_exactForm {x₀ : Y} (hx₀ : (f x₀).1 ≠ 0)
    (w : Lp TripleSpace 2 (frameVolume e))
    (hmean : ∫ x, (tripleEquiv.symm (w x)).2.2 ∂frameVolume e = 0)
    (horth : ∀ J : ↥(frameSobolevJets V₈ he),
      ∫ x, ⟪w x, tripleEquiv (sliceSymbol he u x (f x) (J.1 x))⟫ ∂frameVolume e = 0)
    (hex : ∀ ξ : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ →
      ∫ x, ⟪w x, tripleEquiv ((0, exactForm he ξ x, 0) : V₈)⟫ ∂frameVolume e = 0) :
    w = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he
  obtain ⟨v, hv, hwv⟩ := exists_contMDiff_ae_eq_of_orthogonal_slice he hu
    finrank_euclideanSpace_fin hf w horth
  obtain ⟨hdg, hp0⟩ := frameDeriv_eq_zero_of_orthogonal_slice he hu hη hf hf0 hv fun b hb => by
    rw [← horth (smoothJet he hb)]
    refine integral_congr_ae ?_
    filter_upwards [hwv, coeFn_smoothJet he hb] with x h1 h2
    rw [h1, h2]
  -- the function vanishes
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (v x).2.2 :=
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).contMDiff.comp hv
  have hg0 (x : Y) : (v x).2.2 = 0 := by
    have h (y : Y) : (v y).2.2 = (v x).2.2 :=
      eq_of_frameDeriv_eq_zero he (hg.mdifferentiable (by simp)) hdg y x
    have h1 : ∫ y, (v y).2.2 ∂frameVolume e = 0 := by
      rw [← hmean]
      refine integral_congr_ae ?_
      filter_upwards [hwv] with y hy
      rw [hy, tripleEquiv.symm_apply_apply]
    rw [funext h, integral_const, smul_eq_mul, mul_eq_zero] at h1
    refine h1.resolve_left fun h2 => ?_
    rw [measureReal_eq_zero_iff] at h2
    exact (isOpen_univ (X := Y)).measure_ne_zero (frameVolume e) ⟨x, trivial⟩ h2
  -- the pair is a gauge direction
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ fun x => tripleToPair (v x) := tripleToPair.contMDiff.comp hv
  obtain ⟨j, hj, hpj⟩ := Cylinder.exists_gaugeDirectionField_eq_of_frameCurl_eq_zero he hu hf hf0
    finrank_euclideanSpace_fin hx₀ hp hp0 fun k x =>
      Cylinder.frameCurl_eq_zero_of_orthogonal_exact_on_open he
        ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hp) isOpen_univ
        (fun ξ hξ _ _ => by
          rw [← hex ξ hξ]
          refine integral_congr_ae ?_
          filter_upwards [hwv] with x hx
          rw [hx, inner_tripleEquiv 0]
          simp [exactForm, spinorInner, dotProduct]) k x (mem_univ x)
  -- the gauge directions are in the image
  set L : ℝ →L[ℝ] V₈ := (ContinuousLinearMap.inr ℝ ℍ[ℝ] _) ∘L
    ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ
  have hL := L.contMDiff.comp hj
  refine inner_self_eq_zero.1 ((L2.inner_def (𝕜 := ℝ) w w).trans ?_)
  rw [← horth (smoothJet he hL)]
  refine integral_congr_ae ?_
  filter_upwards [hwv, coeFn_smoothJet he hL] with x h1 h2
  have h3 : (fun i => frameDeriv e i (L ∘ j) x) = fun i => L (frameDeriv e i j x) :=
    funext fun i => frameDeriv_clm_apply e i L (hj.mdifferentiableAt (by simp))
  rw [h2, h3]
  refine congrArg (inner ℝ (w x)) (h1.trans (congrArg tripleEquiv ?_))
  refine Eq.trans ?_ (sliceSymbol_function he x (f x) (j x) _).symm
  exact Prod.ext (congrArg Prod.fst (hpj x) :) (Prod.ext (congrArg Prod.snd (hpj x) :) (hg0 x))

end Smooth

variable [ConnectedSpace Y]

include hu in
/-- **The exact perturbations reach the cokernel** at every zero without function for a
perturbation off the wall. -/
theorem eq_zero_of_orthogonal_fderiv_of_orthogonal_exactForm
    (hη : ∀ k, η ∈ restrictedPerturbations he u k)
    {F : ↥(frameSobolevJets V₈ he) → sliceRange he}
    (hFe : ∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => tripleEquiv (sliceEquation he u η x (J.1 x)))
    {J : ↥(frameSobolevJets V₈ he)} (hf : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (h0 : F J = 0) {w : sliceRange he} (hw : ∀ v, ⟪w, fderiv ℝ F J v⟫ = 0)
    (hex : ∀ ξ : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ →
      ∫ x, ⟪(w : Lp TripleSpace 2 (frameVolume e)) x,
        tripleEquiv ((0, exactForm he ξ x, 0) : V₈)⟫ ∂frameVolume e = 0) : w = 0 := by
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  replace hp : ∀ J, ∀ᵐ x ∂frameVolume e, (p J).1 x = pairOfJet (J.1 x) :=
    fun J => (hp J).mono fun x hx => hx
  have hψ : ¬ ∀ᵐ x ∂frameVolume e, (J.1 x).1.1 = 0 := fun h =>
    not_spinor_eq_zero_of_mem_restrictedPerturbations (hη 0)
      (isMonopole_and_coclosed_of_sliceEquation hp hf
        ((sliceEquation_eq_zero_of_value hFe).1 h0)).1 (by
        filter_upwards [hp J, h] with x h1 h2
        rw [h1]
        exact h2)
  obtain ⟨η', f, x₀, hη's, hfs, hS, hx₀, -, hder⟩ := exists_smooth_monopole_of_zero
    finrank_euclideanSpace_fin hu (fun k => (hη k).1.1) hFe hf h0 hψ
  refine Subtype.ext (eq_zero_of_orthogonal_slice_of_orthogonal_exactForm he hu hη's hfs hS hx₀ _
    (mem_sliceRange_iff.1 w.2) (fun K => ?_) hex)
  rw [← hw K, Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hder K] with x hx
  rw [hx]

end FurtherProofs.MonopoleKnot
