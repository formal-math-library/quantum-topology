/-
Integrals over chains of families of forms that depend smoothly on parameters.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.Geometry.Manifold.ChainIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals of smooth families of forms

A family of forms is smooth when its readings in charts are smooth in the parameter and the
coordinates together.  The integral over a chain of such a family is smooth in the parameter, its
derivative is the integral of the derivative, and for a real parameter it commutes with the
integral over an interval.

## Main definitions

* `Manifold.IsSmoothFormFamily`: smooth families of forms.
* `Manifold.formDerivAlong`: the derivative of a family in the parameter.
* `Manifold.formIntegral`: the integral of a family over an interval.

## Main results

* `Manifold.IsSmoothFormFamily.contDiff_chainIntegral`
* `Manifold.IsSmoothFormFamily.fderiv_chainIntegral`
* `Manifold.IsSmoothFormFamily.chainIntegral_formIntegral`
-/

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

variable (I) in
/-- A family of forms is smooth when its readings in charts are smooth in the parameter and the
coordinates together. -/
def IsSmoothFormFamily (β : V → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ x₀ : M, ContDiffOn ℝ ∞ (fun p : V × E => formInChartB I x₀ (β p.1) p.2)
    (univ ×ˢ (extChartAt I x₀).target)

/-- The derivative at `v` along `u` of a family of forms, taken point by point. -/
def formDerivAlong (β : V → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (v u : V) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin k]→L[ℝ] ℝ from
    fderiv ℝ (fun v' => show E [⋀^Fin k]→L[ℝ] ℝ from β v' x) v u

/-- The integral from `a` to `b` of a family of forms with a real parameter, taken point by
point. -/
def formIntegral (γ : ℝ → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (a b : ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin k]→L[ℝ] ℝ from ∫ s in a..b, show E [⋀^Fin k]→L[ℝ] ℝ from γ s x

/-- A form read in a chart is a continuous linear image of its value. -/
theorem formInChartB_eq_compCLM (x₀ : M) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (z : E) :
    formInChartB I x₀ η z = ContinuousAlternatingMap.compContinuousLinearMapCLM
      (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))
      (show E [⋀^Fin k]→L[ℝ] ℝ from η ((extChartAt I x₀).symm z)) :=
  rfl

/-- The pull-back of a form along a map of a vector space, computed in a chart of the target. -/
theorem pullback_eq_formInChartB {n : ℕ} {f : (Fin n → ℝ) → M} {z : Fin n → ℝ} {y₀ : M}
    (hfz : f z ∈ (extChartAt I y₀).source) (hf : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I f z)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (w : Fin k → Fin n → ℝ) :
    (show (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ from pullback 𝓘(ℝ, Fin n → ℝ) I f η z) w =
      formInChartB I y₀ η (extChartAt I y₀ (f z))
        fun i => fderiv ℝ (extChartAt I y₀ ∘ f) z (w i) := by
  have hz' : f z ∈ (chartAt H y₀).source := by rwa [← extChartAt_source (I := I)]
  have hd : fderiv ℝ (extChartAt I y₀ ∘ f) z =
      (tangentCoordChange I (f z) y₀ (f z)).comp
        (show (Fin n → ℝ) →L[ℝ] E from mfderiv 𝓘(ℝ, Fin n → ℝ) I f z) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (mdifferentiableAt_extChartAt hz') hf,
      mfderiv_extChartAt_eq_tangentCoordChange hz']
    rfl
  rw [formInChart_apply, (extChartAt I y₀).left_inv hfz]
  refine congrArg (fun u : Fin k → E => (show E [⋀^Fin k]→L[ℝ] ℝ from η (f z)) u)
    (funext fun i => ?_)
  rw [hd]
  exact ((tangentCoordChange_comp (I := I) ⟨⟨mem_extChartAt_source (f z), hfz⟩,
    mem_extChartAt_source (f z)⟩).trans
      (tangentCoordChange_self (I := I) (mem_extChartAt_source (f z)))).symm

namespace IsSmoothFormFamily

variable {β : V → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

/-- The forms of a smooth family are smooth. -/
theorem isSmoothForm (hβ : IsSmoothFormFamily I β) (v : V) : IsSmoothForm I (β v) := fun x₀ =>
  (hβ x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz => ⟨mem_univ v, hz⟩

/-- A smooth family composed with a smooth map of parameters is smooth. -/
theorem comp (hβ : IsSmoothFormFamily I β) {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {r : U → V} (hr : ContDiff ℝ ∞ r) : IsSmoothFormFamily I fun u => β (r u) := fun x₀ =>
  (hβ x₀).comp ((hr.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hz => ⟨mem_univ _, hz.2⟩

/-- The values of a smooth family at a point are smooth in the parameter. -/
theorem contDiff_eval (hβ : IsSmoothFormFamily I β) (x : M) :
    ContDiff ℝ ∞ fun v => show E [⋀^Fin k]→L[ℝ] ℝ from β v x := by
  have e : (fun v => show E [⋀^Fin k]→L[ℝ] ℝ from β v x) =
      fun v => formInChartB I x (β v) (extChartAt I x x) := by
    funext v
    ext w
    exact (formInChart_self x (β v) w).symm
  rw [e]
  exact contDiffOn_univ.1 ((hβ x).comp
    (contDiff_id.prodMk (contDiff_const (c := extChartAt I x x))).contDiffOn
    fun v _ => ⟨mem_univ v, mem_extChartAt_target x⟩)

/-- The derivative of a family read in a chart is the derivative of the readings. -/
theorem formInChartB_formDerivAlong (hβ : IsSmoothFormFamily I β) (x₀ : M) {z : E}
    (v u : V) :
    formInChartB I x₀ (formDerivAlong β v u) z =
      fderiv ℝ (fun v' => formInChartB I x₀ (β v') z) v u := by
  set L : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM
      (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))
  have hd : DifferentiableAt ℝ
      (fun v' => show E [⋀^Fin k]→L[ℝ] ℝ from β v' ((extChartAt I x₀).symm z)) v :=
    (hβ.contDiff_eval _).differentiable (by simp) v
  rw [show (fun v' => formInChartB I x₀ (β v') z) =
      L ∘ fun v' => show E [⋀^Fin k]→L[ℝ] ℝ from β v' ((extChartAt I x₀).symm z) from rfl,
    fderiv_comp v L.differentiableAt hd, L.fderiv]
  rfl

/-- The derivative of a smooth family along a fixed vector is a smooth family. -/
theorem formDerivAlong (hβ : IsSmoothFormFamily I β) (u : V) :
    IsSmoothFormFamily I fun v => Manifold.formDerivAlong β v u := by
  intro x₀
  have hu : UniqueDiffOn ℝ ((univ : Set V) ×ˢ (extChartAt I x₀).target) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_extChartAt_target x₀)
  refine (((hβ x₀).fderivWithin hu (by simp)).clm_apply
    (contDiffOn_const (c := ((u, 0) : V × E)))).congr fun z hz => ?_
  obtain ⟨v₀, z₀⟩ := z
  rw [hβ.formInChartB_formDerivAlong x₀ v₀ u]
  have h1 := (((hβ x₀).differentiableOn (by simp)) (v₀, z₀) hz).hasFDerivWithinAt.comp
    (f := fun v => (v, z₀)) v₀
    (hasFDerivAt_prodMk_left v₀ z₀).hasFDerivWithinAt (s := univ)
    (t := (univ : Set V) ×ˢ (extChartAt I x₀).target) fun v _ => ⟨mem_univ v, hz.2⟩
  rw [hasFDerivWithinAt_univ] at h1
  exact congrArg (fun T : V →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ => T u) h1.fderiv

/-- The pull-backs of a smooth family along a map are smooth in the parameter and the point
together. -/
theorem contDiffOn_pullback (hβ : IsSmoothFormFamily I β) {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {f : (Fin n → ℝ) → M} (hf : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ f U)
    (w : Fin k → Fin n → ℝ) :
    ContDiffOn ℝ ∞ (fun z : V × (Fin n → ℝ) =>
      (show (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ from pullback 𝓘(ℝ, Fin n → ℝ) I f (β z.1) z.2) w)
      (univ ×ˢ U) := by
  refine contDiffOn_of_locally_contDiffOn fun z₀ hz₀ => ?_
  set y₀ := f z₀.2
  set W : Set (Fin n → ℝ) := U ∩ f ⁻¹' (extChartAt I y₀).source
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source y₀)
  refine ⟨univ ×ˢ W, isOpen_univ.prod hW, ⟨mem_univ _, hz₀.2, mem_extChartAt_source y₀⟩,
    ContDiffOn.mono ?_ inter_subset_right⟩
  have hF : ContDiffOn ℝ ∞ (extChartAt I y₀ ∘ f) W := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (I := I) (x := y₀)).comp (hf.mono inter_subset_left) fun q hq => by
      rw [← extChartAt_source (I := I)]
      exact hq.2)
  have hF' : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (extChartAt I y₀ ∘ f) q) W :=
    hF.fderiv_of_isOpen hW (by simp)
  have hsnd : MapsTo (Prod.snd : V × (Fin n → ℝ) → Fin n → ℝ) (univ ×ˢ W) W := fun _ h => h.2
  have hG : ContDiffOn ℝ ∞ (fun z : V × (Fin n → ℝ) =>
      formInChartB I y₀ (β z.1) (extChartAt I y₀ (f z.2))) (univ ×ˢ W) :=
    (hβ y₀).comp (contDiff_fst.contDiffOn.prodMk (hF.comp contDiff_snd.contDiffOn hsnd))
      fun z hz => ⟨mem_univ _, (extChartAt I y₀).map_source hz.2.2⟩
  refine ((ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ w).contDiff.comp_contDiffOn
    (contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (hG.prodMk (hF'.comp contDiff_snd.contDiffOn hsnd)))).congr fun z hz => ?_
  exact pullback_eq_formInChartB hz.2.2
    (((hf z.2 hz.2.1).contMDiffAt (hU.mem_nhds hz.2.1)).mdifferentiableAt (by simp)) (β z.1) w

variable [FiniteDimensional ℝ V]

/-- The integral of a smooth family over a simplex is smooth, and its derivative is the integral
of the derivative. -/
theorem simplexIntegral (hβ : IsSmoothFormFamily I β) (σ : SmoothSimplex I M k) :
    ContDiff ℝ ∞ (fun v => σ.integral I (β v)) ∧
      ∀ v u, fderiv ℝ (fun v' => σ.integral I (β v')) v u =
        σ.integral I (Manifold.formDerivAlong β v u) := by
  obtain ⟨U, f, hU, hsub, hf, hσ⟩ := σ.exists_contMDiffOn_affine
  let g : V × (Fin k → ℝ) → ℝ := fun z =>
    (show (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ from pullback 𝓘(ℝ, Fin k → ℝ) I f (β z.1) z.2)
      fun j => Pi.single j (1 : ℝ)
  have hg : ContDiffOn ℝ ∞ g (univ ×ˢ U) := hβ.contDiffOn_pullback hU hf _
  have heq : ∀ v, σ.integral I (β v) = ∫ q in affineSimplex k, (1 : ℝ) • g (v, q) := fun v =>
    setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet fun q hq =>
      (σ.integrand_eq (β v) hU hsub hf hσ hq).trans (one_smul ℝ _).symm
  refine ⟨?_, fun v u => ?_⟩
  · simp_rw [heq]
    exact contDiffOn_univ.1 (ParametricSetIntegral.contDiffOn_setIntegral isOpen_univ
      hU.uniqueDiffOn (AffineSimplex.isCompact k) hsub (continuousOn_const (c := (1 : ℝ))) hg)
  simp_rw [heq]
  refine (ParametricSetIntegral.fderiv_setIntegral_apply isOpen_univ hU.uniqueDiffOn
    (AffineSimplex.isCompact k) hsub (continuousOn_const (c := (1 : ℝ))) (hg.of_le (by simp))
    (mem_univ v) u).trans ?_
  refine setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet
    fun q (hq : q ∈ affineSimplex k) => ?_
  refine ((one_smul ℝ _).trans ?_).trans
    (σ.integrand_eq (Manifold.formDerivAlong β v u) hU hsub hf hσ hq).symm
  have hopen : IsOpen ((univ : Set V) ×ˢ U) := isOpen_univ.prod hU
  have h1 := ((hg.differentiableOn (by simp)).differentiableAt
    (hopen.mem_nhds ⟨mem_univ v, hsub hq⟩)).hasFDerivAt.comp v (hasFDerivAt_prodMk_left v q)
  let w : Fin k → E := fun j => mfderiv 𝓘(ℝ, Fin k → ℝ) I f q (Pi.single j (1 : ℝ))
  rw [fderivWithin_of_isOpen hopen ⟨mem_univ v, hsub hq⟩]
  have h2 := (ContinuousAlternatingMap.apply ℝ E ℝ w).hasFDerivAt.comp v
    (((hβ.contDiff_eval (f q)).differentiable (by simp)) v).hasFDerivAt
  exact congrArg (fun T : V →L[ℝ] ℝ => T u) (h1.unique h2)

/-- The integral of a smooth family over a chain is smooth in the parameter. -/
theorem contDiff_chainIntegral (hβ : IsSmoothFormFamily I β) (c : SmoothSimplex I M k →₀ ℤ) :
    ContDiff ℝ ∞ fun v => chainIntegral I (β v) c := by
  induction c using Finsupp.induction_linear with
  | zero => simpa using contDiff_const
  | add c d hc hd => simpa only [map_add] using hc.add hd
  | single σ n => simpa only [chainIntegral_single] using contDiff_const.mul (hβ.simplexIntegral σ).1

/-- The derivative of the integral of a smooth family is the integral of the derivative. -/
theorem fderiv_chainIntegral (hβ : IsSmoothFormFamily I β) (c : SmoothSimplex I M k →₀ ℤ)
    (v u : V) :
    fderiv ℝ (fun v' => chainIntegral I (β v') c) v u =
      chainIntegral I (Manifold.formDerivAlong β v u) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add]
    rw [fderiv_fun_add ((hβ.contDiff_chainIntegral c).differentiable (by simp) v)
      ((hβ.contDiff_chainIntegral d).differentiable (by simp) v), ← hc, ← hd]
    rfl
  | single σ n =>
    simp only [chainIntegral_single]
    rw [fderiv_const_mul ((hβ.simplexIntegral σ).1.differentiable (by simp) v),
      ← (hβ.simplexIntegral σ).2 v u]
    rfl

omit [FiniteDimensional ℝ V] in
variable {γ : ℝ → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} in
/-- The integral of a family over an interval, read in a chart. -/
theorem formInChartB_formIntegral (hγ : IsSmoothFormFamily I γ) (a b : ℝ) (x₀ : M) (z : E) :
    formInChartB I x₀ (formIntegral γ a b) z = ∫ s in a..b, formInChartB I x₀ (γ s) z := by
  simp only [formInChartB_eq_compCLM]
  exact (ContinuousLinearMap.intervalIntegral_comp_comm _
    ((hγ.contDiff_eval _).continuous.intervalIntegrable a b)).symm

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {γ : ℝ → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ V] in
/-- The primitive of a smooth family with a real parameter is a smooth family. -/
theorem formIntegral (hγ : IsSmoothFormFamily I γ) (a : ℝ) :
    IsSmoothFormFamily I fun t => Manifold.formIntegral γ a t := by
  intro x₀
  have hU : IsOpen ((univ : Set ℝ) ×ˢ (extChartAt I x₀).target) :=
    isOpen_univ.prod (isOpen_extChartAt_target x₀)
  have h : ContDiffOn ℝ ∞ (fun y : (ℝ × E) × ℝ =>
      formInChartB I x₀ (γ (a + (y.1.1 - a) * y.2)) y.1.2)
      (((univ : Set ℝ) ×ˢ (extChartAt I x₀).target) ×ˢ univ) :=
    (hγ x₀).comp (((contDiff_const.add ((contDiff_fst.fst.sub contDiff_const).mul contDiff_snd))
      ).prodMk contDiff_fst.snd).contDiffOn fun y hy => ⟨mem_univ _, hy.1.2⟩
  refine ((contDiff_fst.sub (contDiff_const (c := a))).contDiffOn.smul
    (ParametricInterval.contDiffOn_integral (a := (0 : ℝ)) (b := 1) hU h)).congr fun z _ => ?_
  rw [hγ.formInChartB_formIntegral]
  show _ = (z.1 - a) • ∫ t in (0 : ℝ)..1, formInChartB I x₀ (γ (a + (z.1 - a) * t)) z.2
  rw [intervalIntegral.smul_integral_comp_add_mul (fun s => formInChartB I x₀ (γ s) z.2),
    mul_zero, add_zero, mul_one, add_sub_cancel]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The derivative of the primitive is the family. -/
theorem formDerivAlong_formIntegral (hγ : IsSmoothFormFamily I γ) (a t : ℝ) :
    Manifold.formDerivAlong (fun t => Manifold.formIntegral γ a t) t 1 = γ t := by
  funext x
  have hc := (hγ.contDiff_eval x).continuous
  show fderiv ℝ (fun t => ∫ s in a..t, show E [⋀^Fin k]→L[ℝ] ℝ from γ s x) t 1 = _
  rw [fderiv_eq_smul_deriv, one_smul]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).deriv

omit [FiniteDimensional ℝ V] in
/-- The integral over a chain commutes with the integral over an interval. -/
theorem chainIntegral_formIntegral (hγ : IsSmoothFormFamily I γ) (a b : ℝ)
    (c : SmoothSimplex I M k →₀ ℤ) :
    chainIntegral I (Manifold.formIntegral γ a b) c =
      ∫ s in a..b, chainIntegral I (γ s) c := by
  have hη := hγ.formIntegral a
  have hd : ∀ t, HasDerivAt (fun t => chainIntegral I (Manifold.formIntegral γ a t) c)
      (chainIntegral I (γ t) c) t := fun t => by
    have h := ((hη.contDiff_chainIntegral c).differentiable (by simp) t).hasDerivAt
    rwa [← fderiv_apply_one_eq_deriv, hη.fderiv_chainIntegral c t 1,
      hγ.formDerivAlong_formIntegral a t] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hγ.contDiff_chainIntegral c).continuous.intervalIntegrable a b)]
  have h0 : Manifold.formIntegral γ a a =
      (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) := by
    funext x
    exact intervalIntegral.integral_same (E := E [⋀^Fin k]→L[ℝ] ℝ)
  rw [h0, chainIntegral_zero, sub_zero]

end IsSmoothFormFamily

end Manifold

end
