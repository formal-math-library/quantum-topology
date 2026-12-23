/-
The two-form `d ∂̄ f` of a function on a complex manifold.
-/
import Canon.Lemmas.Links3.Complex.RestrictScalars
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.Dolbeault.Naturality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The form `d ∂̄ f` of a function

* `Published3.dolbeault_functionForm_apply`: `∂̄ f (v) = (df (v) + i df (i v)) / 2`.
* `Published3.extDeriv_dolbeault_functionForm`: the values of `d ∂̄ f`, by the second derivative of
  `f` in a chart.
* `Published3.extDeriv_dolbeault_log_norm_sq`: `d ∂̄ log |g|² = 0` for a holomorphic function `g`
  without zeros.
-/

open Complex Filter Set
open scoped ComplexConjugate Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- A function as a form of degree zero. -/
def functionForm (f : M → ℂ) : (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℂ := fun x =>
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) (f x)

/-- The real derivative of a holomorphic map is complex linear. -/
theorem mfderiv_I_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : Type*}
    [TopologicalSpace N] [ChartedSpace F N] {φ : M → N} {x : M}
    (hφ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) φ x) (v : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x (I • v) : F) =
      I • (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x v) := by
  let D : E →L[ℂ] F := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) φ x
  have h : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ x (D.restrictScalars ℝ) :=
    ⟨hφ.hasMFDerivAt.1, hφ.hasMFDerivAt.2.restrictScalars ℝ⟩
  have h' : ∀ w : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x w : F) = D w := fun w =>
    congrArg (fun L : E →L[ℝ] F => L w) h.mfderiv
  rw [h']
  exact (D.map_smul I v).trans (congrArg (I • ·) (h' v).symm)

/-- The real derivative of a holomorphic function is complex linear. -/
theorem mvfderiv_I_smul {f : M → ℂ} {x : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) f x) (v : E) :
    mvfderiv 𝓘(ℝ, E) f x (I • v) = I * mvfderiv 𝓘(ℝ, E) f x v :=
  mfderiv_I_smul hf v

/-- The derivative of the conjugate of a function. -/
theorem hasMFDerivAt_conj {f : M → ℂ} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => conj (f y)) x
      ((conjCLE : ℂ →L[ℝ] ℂ).comp (mvfderiv 𝓘(ℝ, E) f x)) :=
  ⟨continuous_conj.continuousAt.comp hf.continuousAt,
    conjCLE.hasFDerivAt.comp_hasFDerivWithinAt _ hf.hasMFDerivAt.2⟩

variable [IsManifold 𝓘(ℂ, E) ω M]

/-- On one-forms, the conjugate linear part has the values `(η v + i η (i v)) / 2`. -/
theorem antilinearPart_one (η : E [⋀^Fin 1]→L[ℝ] ℂ) (v : E) :
    Manifold.antilinearPart η ![v] = (2 : ℂ)⁻¹ * (η ![v] + I * η ![I • v]) := by
  rw [Manifold.antilinearPart_apply]
  have h : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have h2 : (fun i : Fin 1 => if i ∈ ({0} : Finset (Fin 1)) then I • (![v] : Fin 1 → E) i
      else (![v] : Fin 1 → E) i) = ![I • v] := by
    funext i
    fin_cases i
    simp
  have h3 : (fun _ : Fin 1 => v) = ![v] := by
    funext i
    fin_cases i
    rfl
  rw [h, Finset.sum_pair (by decide), h2]
  simp [h3]

/-- On a function, `∂̄ f` is the conjugate linear part of `df`. -/
theorem dolbeault_functionForm (f : M → ℂ) (x : M) :
    (show E [⋀^Fin 1]→L[ℝ] ℂ from Manifold.dolbeault (functionForm f) x) =
      Manifold.antilinearPart
        (show E [⋀^Fin 1]→L[ℝ] ℂ from Manifold.extDeriv 𝓘(ℝ, E) (functionForm f) x) := by
  have h0 : Manifold.rotateForm (-I) (functionForm (E := E) f) = functionForm f := by
    funext y
    ext w
    rfl
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  rw [antilinearPart_one]
  have h2 : (fun i => I • (![v] : Fin 1 → E) i) = ![I • v] := by
    funext i
    fin_cases i
    rfl
  change (2 : ℂ)⁻¹ * (Manifold.extDeriv 𝓘(ℝ, E) (functionForm f) x ![v] +
    I * Manifold.extDeriv 𝓘(ℝ, E) (Manifold.rotateForm (-I) (functionForm f)) x
      (fun i => I • (![v] : Fin 1 → E) i)) = _
  rw [h0, h2]
  rfl

/-- On a function, `∂̄ f (v) = (df (v) + i df (i v)) / 2`. -/
theorem dolbeault_functionForm_apply {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x) (v : E) :
    Manifold.dolbeault (functionForm (E := E) f) x ![v] =
      (2 : ℂ)⁻¹ * (mvfderiv 𝓘(ℝ, E) f x v + I * mvfderiv 𝓘(ℝ, E) f x (I • v)) := by
  refine (congrArg (fun η : E [⋀^Fin 1]→L[ℝ] ℂ => η ![v]) (dolbeault_functionForm f x)).trans ?_
  refine (antilinearPart_one _ v).trans ?_
  exact congrArg₂ (fun a b : ℂ => (2 : ℂ)⁻¹ * (a + I * b))
    (Manifold.extDeriv_constOfIsEmpty_apply f x hf v)
    (Manifold.extDeriv_constOfIsEmpty_apply f x hf (I • v))

/-- The form `d ∂̄ f` at a point depends only on `f` near the point. -/
theorem extDeriv_dolbeault_congr {f g : M → ℂ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm f)) x =
      Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm g)) x := by
  refine Manifold.extDeriv_congr_of_eventuallyEq (h.eventually_nhds.mono fun y hy => ?_)
  have h1 : Manifold.extDeriv 𝓘(ℝ, E) (functionForm (E := E) f) y =
      Manifold.extDeriv 𝓘(ℝ, E) (functionForm g) y :=
    Manifold.extDeriv_congr_of_eventuallyEq (hy.mono fun z hz => by simp only [functionForm, hz])
  refine (dolbeault_functionForm f y).trans (Eq.trans ?_ (dolbeault_functionForm g y).symm)
  exact congrArg (Manifold.antilinearPart (E := E)) h1

/-- The form `∂̄ f` of a function that is differentiable at the point of coordinates `z`, read in a
chart. -/
theorem formInChartB_dolbeault_functionForm {f : M → ℂ} {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f ((extChartAt 𝓘(ℝ, E) x₀).symm z)) :
    Manifold.formInChartB 𝓘(ℝ, E) x₀ (Manifold.dolbeault (functionForm f)) z =
      Manifold.antilinearPart (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
        (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z)) := by
  have e : Manifold.dolbeault (functionForm f) = fun x => show E [⋀^Fin 1]→L[ℝ] ℂ from
      Manifold.antilinearPart
        (show E [⋀^Fin 1]→L[ℝ] ℂ from Manifold.extDeriv 𝓘(ℝ, E) (functionForm f) x) :=
    funext (dolbeault_functionForm f)
  rw [e]
  refine (Manifold.formInChartB_antilinearPart (Manifold.extDeriv 𝓘(ℝ, E) (functionForm f)) x₀
    hz).trans (congrArg Manifold.antilinearPart ?_)
  refine (Manifold.formInChart_extDeriv_of_differentiableWithinAt x₀ hz ?_).trans ?_
  · exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).differentiable _
      |>.comp_differentiableWithinAt _ hf.hasMFDerivAt.2.differentiableWithinAt
  · rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
    exact extDeriv_constOfIsEmpty _ _

/-- The form `∂̄ f` of a function, read in the chart at a point near which the function is twice
continuously differentiable. -/
theorem formInChartB_dolbeault_eventuallyEq {f : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 f x) :
    Manifold.formInChartB 𝓘(ℝ, E) x (Manifold.dolbeault (functionForm f))
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] fun z =>
        Manifold.antilinearPart (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
          (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) z)) := by
  have h1 : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf).mono fun y hy =>
      hy.mdifferentiableAt two_ne_zero
  have h2 : Tendsto (extChartAt 𝓘(ℝ, E) x).symm (𝓝 (extChartAt 𝓘(ℝ, E) x x)) (𝓝 x) := by
    have := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x
    rwa [ContinuousAt, extChartAt_to_inv] at this
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x, h2.eventually h1] with z hz hy
  exact formInChartB_dolbeault_functionForm hz hy

omit [IsManifold 𝓘(ℂ, E) ω M] in
/-- The derivative of a twice continuously differentiable function, read in a chart, is
differentiable. -/
theorem contDiffAt_comp_extChartAt_symm {f : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 f x) :
    ContDiffAt ℝ 2 (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
  have := (contMDiffAt_iff.1 hf).2
  rwa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at this

/-- The form `∂̄ f` is differentiable in the chart. -/
theorem differentiableAt_formInChartB_dolbeault {f : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 f x) :
    DifferentiableAt ℝ (Manifold.formInChartB 𝓘(ℝ, E) x (Manifold.dolbeault (functionForm f)))
      (extChartAt 𝓘(ℝ, E) x x) := by
  obtain ⟨L, hL⟩ := Manifold.exists_continuousLinear_antilinearPart (E := E) (k := 1) (V := ℂ)
  let S : (E →L[ℝ] ℂ) ≃ₗᵢ[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (formInChartB_dolbeault_eventuallyEq hf)
  refine DifferentiableAt.congr_of_eventuallyEq (L.differentiableAt.comp _
    ((S.differentiable _).comp _ (((contDiffAt_comp_extChartAt_symm hf).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero))) (Eventually.of_forall fun z => ?_)
  exact (hL _).symm

/-- The values of the two-form `d ∂̄ f`, by the second derivative of `f` in the chart. -/
theorem extDeriv_dolbeault_functionForm {f : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 f x) (u v : E) :
    Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm f)) x ![u, v] =
      (2 : ℂ)⁻¹ * I *
        (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm)) (extChartAt 𝓘(ℝ, E) x x) u (I • v) -
          fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm)) (extChartAt 𝓘(ℝ, E) x x) v
            (I • u)) := by
  set F : E → ℂ := f ∘ (extChartAt 𝓘(ℝ, E) x).symm with hF
  set z₀ : E := extChartAt 𝓘(ℝ, E) x x with hz₀
  set A : E → E [⋀^Fin 1]→L[ℝ] ℂ :=
    Manifold.formInChartB 𝓘(ℝ, E) x (Manifold.dolbeault (functionForm f)) with hA
  have hc : ContDiffAt ℝ 2 F z₀ := contDiffAt_comp_extChartAt_symm hf
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z₀ :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hAv : ∀ w, (fun z => A z ![w]) =ᶠ[𝓝 z₀]
      fun z => (2 : ℂ)⁻¹ * (fderiv ℝ F z w + I * fderiv ℝ F z (I • w)) := fun w =>
    (formInChartB_dolbeault_eventuallyEq hf).mono fun z hz => by
      refine (congrArg (fun η : E [⋀^Fin 1]→L[ℝ] ℂ => η ![w]) hz).trans ?_
      exact antilinearPart_one _ w
  have hAd : ∀ w u, fderiv ℝ (fun z => A z ![w]) z₀ u =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) z₀ u w + I * fderiv ℝ (fderiv ℝ F) z₀ u (I • w)) := by
    intro w u
    have h1 : ∀ w', HasFDerivAt (fun z => fderiv ℝ F z w')
        ((fderiv ℝ (fderiv ℝ F) z₀).flip w') z₀ := fun w' =>
      ((ContinuousLinearMap.apply ℝ ℂ w').hasFDerivAt).comp z₀ hd.hasFDerivAt
    have h2 := ((h1 w).add ((h1 (I • w)).const_mul I)).const_mul (2 : ℂ)⁻¹
    rw [(hAv w).fderiv_eq]
    exact congrArg (fun D : E →L[ℝ] ℂ => D u) h2.fderiv
  have hsymm : fderiv ℝ (fderiv ℝ F) z₀ u v = fderiv ℝ (fderiv ℝ F) z₀ v u :=
    hc.isSymmSndFDerivAt (by simp) u v
  have h0 : Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm f)) x =
      _root_.extDeriv A z₀ := by
    change extDerivWithin A (range 𝓘(ℝ, E)) z₀ = _
    rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  refine (congrArg (fun η : E [⋀^Fin 2]→L[ℝ] ℂ => η ![u, v]) h0).trans ?_
  have h3 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have h4 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  rw [_root_.extDeriv_apply (differentiableAt_formInChartB_dolbeault hf), Fin.sum_univ_two, h3, h4]
  change (-1 : ℤ) ^ 0 • fderiv ℝ (fun z => A z ![v]) z₀ u +
    (-1 : ℤ) ^ 1 • fderiv ℝ (fun z => A z ![u]) z₀ v = _
  rw [hAd, hAd, hsymm]
  simp only [pow_zero, one_smul, pow_one, neg_smul]
  ring

/-- The form `∂̄ f` of a smooth function is smooth in the chart. -/
theorem contDiffAt_formInChartB_dolbeault {f : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f x) :
    ContDiffAt ℝ ∞ (Manifold.formInChartB 𝓘(ℝ, E) x (Manifold.dolbeault (functionForm f)))
      (extChartAt 𝓘(ℝ, E) x x) := by
  obtain ⟨L, hL⟩ := Manifold.exists_continuousLinear_antilinearPart (E := E) (k := 1) (V := ℂ)
  let S : (E →L[ℝ] ℂ) ≃ₗᵢ[ℝ] E [⋀^Fin 1]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  have hc : ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
    have := (contMDiffAt_iff.1 hf).2
    rwa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at this
  refine ContDiffAt.congr_of_eventuallyEq ?_
    (formInChartB_dolbeault_eventuallyEq (hf.of_le ENat.LEInfty.out))
  refine ContDiffAt.congr_of_eventuallyEq (L.contDiff.contDiffAt.comp _
    (S.contDiff.contDiffAt.comp _ (hc.fderiv_right (m := ∞) (by simp))))
    (Eventually.of_forall fun z => ?_)
  exact (hL _).symm

/-- The form `d ∂̄ f` is additive in the function. -/
theorem extDeriv_dolbeault_add {f g : M → ℂ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 f x)
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 g x) :
    Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm fun y => f y + g y)) x =
      Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm f)) x +
        Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm g)) x := by
  refine ContinuousAlternatingMap.ext_fin_two (E := E) fun u v => ?_
  have hc := contDiffAt_comp_extChartAt_symm hf
  have hd := contDiffAt_comp_extChartAt_symm hg
  have h1 : fderiv ℝ ((fun y => f y + g y) ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)] fun z =>
        fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) z +
          fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ, E) x).symm) z := by
    filter_upwards [hc.eventually (by simp), hd.eventually (by simp)] with z hz hz'
    exact fderiv_add (hz.differentiableAt two_ne_zero) (hz'.differentiableAt two_ne_zero)
  have h2 := h1.fderiv_eq.trans (fderiv_add
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero))
  have hfg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 (fun y => f y + g y) x := hf.add hg
  refine (extDeriv_dolbeault_functionForm hfg u v).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (extDeriv_dolbeault_functionForm hf u v)
    (extDeriv_dolbeault_functionForm hg u v)).symm
  rw [h2]
  simp only [add_apply]
  ring

/-- The form `d ∂̄ c` of a constant vanishes. -/
theorem extDeriv_dolbeault_const (c : ℂ) (x : M) :
    Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm fun _ => c)) x = 0 := by
  refine ContinuousAlternatingMap.ext_fin_two (E := E) fun u v => ?_
  refine (extDeriv_dolbeault_functionForm contMDiffAt_const u v).trans ?_
  have h : fderiv ℝ ((fun _ : M => c) ∘ (extChartAt 𝓘(ℝ, E) x).symm) = 0 := by
    funext z
    exact fderiv_const_apply c
  rw [h, fderiv_zero]
  simp
  rfl

/-- The form `d ∂̄ (-f)` is `-d ∂̄ f`. -/
theorem extDeriv_dolbeault_neg {f : M → ℂ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 f x) :
    Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm fun y => -f y)) x =
      -Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm f)) x := by
  have hn : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 (fun y => -f y) x :=
    contDiff_neg.contDiffAt.contMDiffAt.comp x hf
  have h := extDeriv_dolbeault_add hn hf
  have h0 : (fun y => -f y + f y) = fun _ => 0 := funext fun y => neg_add_cancel (f y)
  rw [h0, extDeriv_dolbeault_const] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The form `d ∂̄ f` of a finite sum of functions. -/
theorem extDeriv_dolbeault_sum {κ : Type*} (s : Finset κ) {f : κ → M → ℂ} {x : M}
    (hf : ∀ k, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 (f k) x) :
    Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm fun y => ∑ k ∈ s, f k y)) x =
      ∑ k ∈ s, Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm (f k))) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact extDeriv_dolbeault_const 0 x
  | insert a s ha ih =>
    have h1 : (fun y => ∑ k ∈ insert a s, f k y) = fun y => f a y + ∑ k ∈ s, f k y :=
      funext fun y => Finset.sum_insert ha
    rw [h1, extDeriv_dolbeault_add (hf a) (contMDiffAt_finsetSum fun k _ => hf k), ih,
      Finset.sum_insert ha]

/-- The form `d ∂̄ f` is natural for holomorphic maps. -/
theorem extDeriv_dolbeault_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : Type*}
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ω N] {φ : N → M}
    (hφ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ω φ) {f : M → ℂ} {y : N}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 f (φ y)) :
    Manifold.extDeriv 𝓘(ℝ, F) (Manifold.dolbeault (functionForm (f ∘ φ))) y =
      Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, E) φ
        (Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault (functionForm f))) y := by
  have hφr := contMDiff_real hφ
  have hev : ∀ᶠ y' in 𝓝 y, Manifold.dolbeault (functionForm (f ∘ φ)) y' =
      Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, E) φ (Manifold.dolbeault (functionForm f)) y' := by
    have h1 : ∀ᶠ x' in 𝓝 (φ y), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 f x' :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
    filter_upwards [hφ.continuous.continuousAt.eventually h1] with y' hy'
    have hf' := hy'.mdifferentiableAt two_ne_zero
    have hφ' : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) φ y' := (hφr y').mdifferentiableAt (by simp)
    have hc : ∀ v : F, mvfderiv 𝓘(ℝ, F) (f ∘ φ) y' v =
        mvfderiv 𝓘(ℝ, E) f (φ y') (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ y' v) := fun v =>
      mfderiv_comp_apply y' hf' hφ' v
    refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
    refine (dolbeault_functionForm_apply (hf'.comp y' hφ') v).trans ?_
    rw [hc v, hc (I • (show F from v)), mfderiv_I_smul ((hφ y').mdifferentiableAt (by simp))]
    refine (dolbeault_functionForm_apply hf' _).symm.trans ?_
    refine congrArg (Manifold.dolbeault (functionForm f) (φ y')) ?_
    funext i
    fin_cases i
    rfl
  rw [Manifold.extDeriv_congr_of_eventuallyEq hev]
  refine Manifold.extDeriv_pullback_apply (Eventually.of_forall fun x' => hφr x') ?_
  exact (differentiableAt_formInChartB_dolbeault hf).differentiableWithinAt

/-- The form `∂̄ log |g|²` of a holomorphic function without zeros is closed. -/
theorem extDeriv_dolbeault_log_norm_sq {g : M → ℂ} {x : M}
    (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω g x) (h0 : g x ≠ 0) :
    Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault
      (functionForm fun y => ((Real.log (‖g y‖ ^ 2) : ℝ) : ℂ))) x = 0 := by
  set l : M → ℂ := fun y => log (g y / g x) with hl
  have hev : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω g y ∧ g y / g x ∈ slitPlane := by
    refine ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg).and ?_
    refine (hg.continuousAt.div_const (g x)).eventually_mem (isOpen_slitPlane.mem_nhds ?_)
    rw [div_self h0]
    exact one_mem_slitPlane
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hev
  have hlU : ∀ y ∈ U, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω l y := fun y hy => by
    have h1 : ContDiffAt ℂ ω (fun w => log (w / g x)) (g y) :=
      (contDiffAt_log (hU y hy).2).comp (g y) (contDiffAt_id.div_const _)
    exact h1.contMDiffAt.comp y (hU y hy).1
  have hlr : ∀ y ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) l y := fun y hy =>
    (contMDiffWithinAt_real (hlU y hy)).mdifferentiableWithinAt (by simp)
  have hfl : ∀ y ∈ U, ((Real.log (‖g y‖ ^ 2) : ℝ) : ℂ) =
      l y + (conj (l y) + ((Real.log (‖g x‖ ^ 2) : ℝ) : ℂ)) := fun y hy => by
    have hy0 : g y ≠ 0 := fun h => slitPlane_ne_zero (hU y hy).2 (by rw [h, zero_div])
    rw [← add_assoc, add_conj, ← ofReal_add, hl, log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.2 hy0) (norm_ne_zero_iff.2 h0), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have key : ∀ y ∈ U, Manifold.dolbeault
      (functionForm fun y => ((Real.log (‖g y‖ ^ 2) : ℝ) : ℂ)) y =
      Manifold.extDeriv 𝓘(ℝ, E) (functionForm fun y => conj (l y)) y := fun y hy => by
    let D : E →L[ℝ] ℂ := mvfderiv 𝓘(ℝ, E) l y
    let D' : E →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ).comp D
    have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => conj (l y)) y D' :=
      hasMFDerivAt_conj (hlr y hy)
    have hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => ((Real.log (‖g y‖ ^ 2) : ℝ) : ℂ)) y
        (show E →L[ℝ] ℂ from D + (D' + 0)) :=
      ((hlr y hy).hasMFDerivAt.add (hd.add (hasMFDerivAt_const _ y))).congr_of_eventuallyEq
        (eventually_of_mem (hUo.mem_nhds hy) hfl)
    have hf' : ∀ v : E, mvfderiv 𝓘(ℝ, E) (fun y => ((Real.log (‖g y‖ ^ 2) : ℝ) : ℂ)) y v =
        D v + conj (D v) := fun v => by
      refine (congrArg (fun L : E →L[ℝ] ℂ => L v) hf.mfderiv).trans ?_
      change D v + (conj (D v) + 0) = _
      rw [add_zero]
    have hI : ∀ v : E, D (I • v) = I * D v :=
      mvfderiv_I_smul ((hlU y hy).mdifferentiableAt (by simp))
    refine _root_.ContinuousAlternatingMap.ext_fin_one fun v => ?_
    refine (dolbeault_functionForm_apply hf.mdifferentiableAt v).trans ?_
    rw [hf' v, hf' (I • (show E from v)), hI]
    refine Eq.trans ?_ ((Manifold.extDeriv_constOfIsEmpty_apply _ y hd.mdifferentiableAt v).trans
      (congrArg (fun L : E →L[ℝ] ℂ => L v) hd.mfderiv)).symm
    change _ = conj (D v)
    rw [map_mul, conj_I]
    linear_combination (2 : ℂ)⁻¹ * (D v - conj (D v)) * I_mul_I
  rw [Manifold.extDeriv_congr_of_eqOn hUo key hxU]
  refine Manifold.extDeriv_extDeriv_apply hUo (fun y hy => ?_) hxU
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => conj (l y)) y :=
    conjCLE.contDiff.contDiffAt.contMDiffAt.comp y (contMDiffWithinAt_real (hlU y hy))
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).contDiff.contDiffAt
    |>.comp_contDiffWithinAt _ (contMDiffAt_iff.1 h1).2

omit [IsManifold 𝓘(ℂ, E) ω M] in
/-- The logarithm of a positive smooth function is smooth. -/
theorem contMDiffAt_log {h : M → ℝ} {x : M} (hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ h x) (h0 : h x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => ((Real.log (h y) : ℝ) : ℂ)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => ((Real.log t : ℝ) : ℂ)) (h x) :=
    ofRealCLM.contDiff.contDiffAt.comp _ (Real.contDiffAt_log.2 h0)
  exact h1.contMDiffAt.comp x hh

/-- The form `d ∂̄ log h` does not change when `h` is multiplied by the squared absolute value of a
holomorphic function without zeros. -/
theorem extDeriv_dolbeault_log_mul {g : M → ℂ} {h h' : M → ℝ} {x : M}
    (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω g x) (g0 : g x ≠ 0) (hh' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ h' x)
    (h0 : h' x ≠ 0) (he : ∀ᶠ y in 𝓝 x, h y = ‖g y‖ ^ 2 * h' y) :
    Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault
        (functionForm fun y => ((Real.log (h y) : ℝ) : ℂ))) x =
      Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault
        (functionForm fun y => ((Real.log (h' y) : ℝ) : ℂ))) x := by
  have hev : (fun y => ((Real.log (h y) : ℝ) : ℂ)) =ᶠ[𝓝 x] fun y =>
      ((Real.log (‖g y‖ ^ 2) : ℝ) : ℂ) + ((Real.log (h' y) : ℝ) : ℂ) := by
    filter_upwards [he, hg.continuousAt.eventually_ne g0, hh'.continuousAt.eventually_ne h0]
      with y hy hy1 hy2
    rw [hy, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hy1)) hy2, ofReal_add]
  have hgs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => ‖g y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp x (contMDiffWithinAt_real hg)
  rw [extDeriv_dolbeault_congr hev, extDeriv_dolbeault_add
    ((contMDiffAt_log hgs (pow_ne_zero 2 (norm_ne_zero_iff.2 g0))).of_le ENat.LEInfty.out)
    ((contMDiffAt_log hh' h0).of_le ENat.LEInfty.out), extDeriv_dolbeault_log_norm_sq hg g0]
  exact zero_add _

/-- On the plane, the value of `d ∂̄ f` on `1` and `i` is `-i / 2` times the Laplacian of `f`. -/
theorem extDeriv_dolbeault_plane {f : ℂ → ℂ} {z : ℂ} (hf : ContDiff ℝ 2 f) :
    Manifold.extDeriv 𝓘(ℝ, ℂ) (Manifold.dolbeault (functionForm f)) z ![(1 : ℂ), I] =
      -((2 : ℂ)⁻¹ * I) * (fderiv ℝ (fun w => fderiv ℝ f w 1) z 1 +
        fderiv ℝ (fun w => fderiv ℝ f w I) z I) := by
  have h1 := extDeriv_dolbeault_functionForm (x := z) hf.contDiffAt.contMDiffAt 1 I
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h2 : ∀ w u, fderiv ℝ (fun y => fderiv ℝ f y w) z u = fderiv ℝ (fderiv ℝ f) z u w :=
    fun w u => congrArg (fun D : ℂ →L[ℝ] ℂ => D u)
      (((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt).comp z hd.hasFDerivAt).fderiv
  refine h1.trans ?_
  rw [extChartAt_model_space_eq_id]
  change (2 : ℂ)⁻¹ * I * (fderiv ℝ (fderiv ℝ f) z 1 (I • I) - fderiv ℝ (fderiv ℝ f) z I (I • 1)) = _
  rw [h2, h2, smul_eq_mul, smul_eq_mul, I_mul_I, mul_one, map_neg]
  ring

end Published3
