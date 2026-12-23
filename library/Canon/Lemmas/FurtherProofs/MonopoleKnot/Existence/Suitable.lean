/-
Suitable exact perturbations of the Seiberg-Witten equations in monopole Floer theory.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Tangent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Kernel
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation
import Canon.SeibergWitten.Count
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Suitable.Core

/-!
# Suitable exact perturbations

A pair `(a, Φ)` of monopole Floer theory is a zero of the gradient perturbed by the constant
`*dξ` exactly when `(2 Φ, A₀ + i a)` solves the Seiberg-Witten equations perturbed by `i dξ`.  The
derivatives of the two maps and their gauge directions correspond as well.  So a perturbation
suitable for the Seiberg-Witten equations has finitely many monopoles up to gauge in monopole
Floer theory, and its critical points on the blow-up are irreducible and non-degenerate.

## Main results

* `FurtherProofs.MonopoleKnot.seibergWittenAt_exactForm`: the two equations.
* `FurtherProofs.MonopoleKnot.linearizationSymbol_doubledJet`: their derivatives.
* `FurtherProofs.MonopoleKnot.isNondegenerate_of_isSuitable`: the critical points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open Set Manifold MeasureTheory SeibergWitten
open MonopoleFloer (IsSmoothField gradient gaugeGroup gaugeField fieldDerivative IsCriticalPoint
  BlownUp)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {ξ : Y → Fin 3 → ℝ}

/-- The Seiberg-Witten map perturbed by `dξ` is minus the gradient perturbed by `*dξ`, with the
spinor part doubled. -/
theorem seibergWittenAt_exactForm {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (y : Y) :
    seibergWittenAt he u (frameTwoForm he (exactForm he ξ)) y (doubledJet e x y) =
      -doubledPair (gradient he u (exactPerturbation he ξ) x) y := by
  have h := seibergWittenAt_doubledJet he u hx y
  rw [gradient_eq_add]
  refine Prod.ext ((congrArg Prod.fst h).trans ?_) (funext fun k => ?_)
  · simp [doubledPair, exactPerturbation]
  · have h1 := congrFun (congrArg Prod.snd h) k
    have h0 : (0 : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) y
      ![e (k + 1) y, e (k + 2) y] = 0 := rfl
    simp only [seibergWittenAt, h0, add_zero] at h1
    simp only [seibergWittenAt, frameTwoForm_apply_succ]
    rw [← sub_sub, h1]
    simp only [doubledPair, exactPerturbation, Prod.snd_neg, Pi.neg_apply, Prod.fst_add,
      Pi.add_apply]
    ring

/-- The derivative of the gradient is minus the linearised Seiberg-Witten map, with the spinor part
doubled. -/
theorem linearizationSymbol_doubledJet {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) (y : Y) :
    tripleToPair (linearizationSymbol he u y (doubledPair x y).1 (doubledPair x y).2
        (pairJetToTriple (doubledJet e h y))) =
      -doubledPair (fieldDerivative (gradient he u (exactPerturbation he ξ)) ![h] x) y := by
  set A := tripleToPair (linearizationSymbol he u y (doubledPair x y).1 (doubledPair x y).2
    (pairJetToTriple (doubledJet e h y)))
  set B := (1 / 2 : ℝ) • tripleToPair (linearizationCross (direction he u y) (doubledJet e h y).1
    (pairToTriple (doubledJet e h y).1))
  have h1 : ∀ s : ℝ, doubledPair (gradient he u (exactPerturbation he ξ) (x + s • h)) y =
      -(seibergWittenAt he u (frameTwoForm he (exactForm he ξ)) y (doubledJet e x y) + s • A +
        s ^ 2 • B) := fun s => by
    have h2 := seibergWittenAt_exactForm (he := he) (u := u) (ξ := ξ)
      (isSmoothField_add_smul hx hh s) y
    rw [doubledJet_add_smul hx hh, seibergWittenAt_add, map_smul pairJetToTriple,
      linearizationSymbol_smul, map_smul] at h2
    rw [← neg_eq_iff_eq_neg, ← h2]
    refine congrArg₂ (· + ·) rfl ?_
    simp only [B, Prod.smul_fst, map_smul, _root_.smul_apply, smul_smul]
    congr 1
    ring
  have h2 : HasDerivAt (fun s : ℝ =>
      doubledPair (gradient he u (exactPerturbation he ξ) (x + s • h)) y) (-A) 0 := by
    simp only [h1]
    exact ((((hasDerivAt_id (0 : ℝ)).smul_const A).const_add _).add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const B)).neg.congr_deriv (by simp)
  have h3 := (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt 0 h2
  have h4 := (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt 0 h2
  have h5 : HasDerivAt (fun s : ℝ => (gradient he u (exactPerturbation he ξ) (x + s • h)).2 y)
      ((1 / 2 : ℝ) • (-A).1) 0 :=
    (h3.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp [doubledPair, smul_smul])
  refine neg_eq_iff_eq_neg.1 (Prod.ext ?_ h4.deriv.symm)
  refine Eq.trans ?_ (congrArg ((2 : ℝ) • ·) h5.deriv.symm)
  simp [smul_smul]

/-- The gauge directions of the two pairs. -/
theorem doubledPair_orbitDirection (x : MonopoleFloer.Field Y) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    doubledPair (orbitDirection he u x f) =
      gaugeDirectionField he u (doubledPair x) fun y => -f y := by
  refine funext fun y => Prod.ext ?_ (funext fun k => ?_)
  · simp [doubledPair, orbitDirection, gaugeDirectionField, spinorSMul_I, smul_smul, mul_comm]
  · have h : frameDeriv e k (fun z => -f z) y = -frameDeriv e k f y :=
      frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℝ) (hf.mdifferentiableAt (by simp))
    simp [doubledPair, orbitDirection, gaugeDirectionField, h]

/-- A pair is determined by the pair with the spinor doubled. -/
theorem doubledPair_injective {Y : Type} : Function.Injective (doubledPair (Y := Y)) := by
  intro x x' h
  refine Prod.ext (funext fun y => congrArg Prod.snd (congrFun h y)) (funext fun y => ?_)
  exact smul_right_injective ℍ[ℝ] (two_ne_zero (α := ℝ)) (congrArg Prod.fst (congrFun h y))

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]

/-- A monopole of the gradient gives a monopole of the Seiberg-Witten equations. -/
theorem IsMonopole.exists_configuration {x : MonopoleFloer.Field Y}
    (hx : IsMonopole he u (exactPerturbation he ξ) x) :
    ∃ c : Configuration he, (∀ᵐ y ∂frameVolume e, c.1 y = doubledJet e x y) ∧
      SeibergWitten.IsMonopole he u (frameTwoForm he (exactForm he ξ)) c := by
  obtain ⟨c, hc⟩ := exists_configuration_of_contMDiff he (contMDiff_doubledPair hx.smooth)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hc] with y hy
  rw [hy]
  refine (seibergWittenAt_exactForm hx.smooth y).trans ?_
  rw [hx.gradient_eq_zero]
  simp [doubledPair]

section Kernel

variable (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)

include hu hξ in
/-- At a monopole that is non-degenerate for the Seiberg-Witten equations a variation whose image
under the derivative of the gradient is a gauge direction is one itself. -/
theorem IsMonopole.exists_eq_orbitDirection {x : MonopoleFloer.Field Y}
    (hx : IsMonopole he u (exactPerturbation he ξ) x) {c : Configuration he}
    (hc : ∀ᵐ y ∂frameVolume e, c.1 y = doubledJet e x y)
    (hnd : SeibergWitten.IsNondegenerate he u (frameTwoForm he (exactForm he ξ)) c)
    {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfh : fieldDerivative (gradient he u (exactPerturbation he ξ)) ![h] x =
      orbitDirection he u x f) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ h = orbitDirection he u x f := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hη : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y =>
      frameTwoForm he (exactForm he ξ) y ![e i y, e j y] := fun i j => by
    simp only [frameTwoForm_apply]
    exact ContMDiff.sum fun k _ =>
      (contMDiff_pi_space.1 (contMDiff_exactForm hξ) k).mul contMDiff_const
  have hx0 : ∀ y, seibergWittenAt he u (frameTwoForm he (exactForm he ξ)) y
      (doubledPair x y, fun i => frameDeriv e i (doubledPair x) y) = 0 := fun y => by
    refine (seibergWittenAt_exactForm hx.smooth y).trans ?_
    rw [hx.gradient_eq_zero]
    simp [doubledPair]
  have hxs := contMDiff_doubledPair hx.smooth
  have hhs := contMDiff_doubledPair hh
  have hlin : ∀ y, tripleToPair (linearizationSymbol he u y (doubledPair x y).1 (doubledPair x y).2
      (pairJetToTriple (doubledPair h y, fun i => frameDeriv e i (doubledPair h) y))) =
        -gaugeDirectionField he u (doubledPair x) (fun z => -f z) y := fun y => by
    rw [← doubledPair_orbitDirection x hf, ← hfh]
    exact linearizationSymbol_doubledJet hx.smooth hh y
  have hG := eq_zero_of_integral_configurationPairing he
    (contMDiff_gaugeDirectionField he hu hxs hf.neg).continuous (by
      have h0 := integral_configurationPairing_linearization_gaugeDirectionField he hu hη hxs hx0
        hhs hf.neg
      have h1 : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ),
          configurationPairing (-v) v = -configurationPairing v v := fun v => by
        simp [configurationPairing]
        ring
      simp only [hlin, h1, integral_neg, neg_eq_zero] at h0
      exact h0)
  obtain ⟨j, hj, hhj⟩ := exists_gaugeDirectionField_eq_of_isNondegenerate he hu hE hη hxs hx0 hc hnd
    hhs fun y => by rw [hlin y, hG, Pi.zero_apply, neg_zero]
  refine ⟨fun y => -j y, hj.neg, doubledPair_injective ?_⟩
  simp only [doubledPair_orbitDirection x hj.neg, neg_neg]
  exact funext hhj

/-- Gauge equivalent monopoles of the Seiberg-Witten equations come from pairs of one orbit. -/
theorem exists_eq_gaugeField {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hx' : IsSmoothField x') {c c' : Configuration he}
    (hc : ∀ᵐ y ∂frameVolume e, c.1 y = doubledJet e x y)
    (hc' : ∀ᵐ y ∂frameVolume e, c'.1 y = doubledJet e x' y) (h : GaugeEquivalent he u c c') :
    ∃ g ∈ gaugeGroup Y, x' = gaugeField he u g x := by
  obtain ⟨γ, hγ, hγ1, hg⟩ := exists_smooth_of_gaugeEquivalent (by simp)
    (contMDiff_doubledPair hx) (contMDiff_doubledPair hx') hc hc' h
  have hd : ∀ k y, frameDeriv e k (fun z => conj (γ z)) y = conj (frameDeriv e k γ y) := fun k y =>
    frameDeriv_clm_apply e k (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hγ.mdifferentiableAt (by simp))
  refine ⟨fun y => conj (γ y), ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hγ, fun y => by
    simp [hγ1]⟩, Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)⟩
  · refine ((hg y).2 k).trans ?_
    rw [← Complex.conj_conj (conj (γ y) * frameDeriv e k γ y), Complex.conj_im, map_mul, ← hd,
      ← Complex.inv_eq_conj (show ‖conj (γ y)‖ = 1 by simp [hγ1])]
    simp only [gaugeField, doubledPair]
    ring
  · refine smul_right_injective ℍ[ℝ] (two_ne_zero (α := ℝ)) ((hg y).1.trans ?_)
    simp only [gaugeField, doubledPair, spinorSMul_smul]

/-- The critical points of a perturbation off the wall are irreducible. -/
theorem radius_ne_zero {k : ℕ}
    (h : frameTwoForm he (exactForm he ξ) ∈ restrictedPerturbations he u k) {c : BlownUp Y}
    (hc : IsCriticalPoint he u (exactPerturbation he ξ) c) : c.radius ≠ 0 := fun hr => by
  refine h.2 ⟨FrameHodge.smoothJet he hc.1.1.1, ?_⟩
  filter_upwards [FrameHodge.coeFn_smoothJet he hc.1.1.1] with y hy k
  have h1 : (gradient he u (exactPerturbation he ξ) c.blowDown).1 y k = 0 :=
    congrFun (congrFun (congrArg (fun v : MonopoleFloer.Tangent Y => v.1) hc.2) y) k
  have hd : ∀ i j, frameDeriv e i c.form y j = frameDeriv e i (fun z => c.form z j) y := fun i j =>
    (frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) j)
      (hc.1.1.1.mdifferentiableAt (by simp))).symm
  have hq : (quadratic (direction he u y) 0 (Pi.single k 1)).im = 0 := by
    simp [quadratic, spinorInner, clifford, spinorSMul]
  simp only [gradient, BlownUp.blowDown, hr, zero_smul, Pi.zero_apply, hq, exactPerturbation,
    MonopoleFloer.starCurvature, mul_zero, sub_zero] at h1
  rw [hy, frameTwoForm_apply_succ]
  simpa only [curvature, hd] using h1

include hu hξ in
/-- **Monopoles of a suitable exact perturbation in monopole Floer theory.**  The critical points
are irreducible and non-degenerate, and there are finitely many of them up to gauge. -/
theorem isNondegenerate_of_isSuitable {k : ℕ}
    (h : IsSuitable he u k (frameTwoForm he (exactForm he ξ))) :
    (∀ c, IsCriticalPoint he u (exactPerturbation he ξ) c → c.radius ≠ 0 ∧
      MonopoleFloer.IsNondegenerate he u (exactPerturbation he ξ) c) ∧
    ∃ R : Finset (MonopoleFloer.Field Y), (∀ x ∈ R, IsMonopole he u (exactPerturbation he ξ) x) ∧
      ∀ x, IsMonopole he u (exactPerturbation he ξ) x → ∃ r ∈ R, ∃ g ∈ gaugeGroup Y,
        x = gaugeField he u g r := by
  classical
  refine ⟨fun c hc => ?_, ?_⟩
  · have hr := radius_ne_zero h.1 hc
    have hx := (isCriticalPoint_iff hc.1 hr).1 hc
    obtain ⟨c', hc', hm⟩ := hx.exists_configuration
    refine ⟨hr, (isNondegenerate_iff (contMDiff_direction he u hu.1 hu.2)
      (isTame_exactPerturbation (u := u) hξ).smooth hc hr).2 ?_⟩
    rintro v hv ⟨f, hf, hfv⟩
    exact hx.exists_eq_orbitDirection hu hξ hc' (h.2.1 c' hm).2 hv hf hfv
  · obtain ⟨R, hR⟩ := h.2.2.1
    -- a monopole in the class of each configuration that has one
    let P : Configuration he → MonopoleFloer.Field Y → Prop := fun r x =>
      IsMonopole he u (exactPerturbation he ξ) x ∧
        ∃ c : Configuration he, (∀ᵐ y ∂frameVolume e, c.1 y = doubledJet e x y) ∧
          GaugeEquivalent he u c r
    refine ⟨(R.filter fun r => ∃ x, P r x).image fun r => Classical.epsilon (P r), fun x hx => ?_,
      fun x hx => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
      exact (Classical.epsilon_spec (Finset.mem_filter.1 hr).2).1
    · obtain ⟨c, hc, hm⟩ := hx.exists_configuration
      obtain ⟨r, hr, hcr⟩ := hR c hm
      have hP : ∃ x, P r x := ⟨x, hx, c, hc, hcr⟩
      obtain ⟨h1, c', hc', hcr'⟩ := Classical.epsilon_spec hP
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hr, hP⟩),
        exists_eq_gaugeField h1.smooth hx.smooth hc' hc (hcr'.trans (by simp) hcr.symm)⟩

end Kernel

end FurtherProofs.MonopoleKnot
