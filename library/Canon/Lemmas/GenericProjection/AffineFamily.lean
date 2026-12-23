/-
General position in families of maps that depend affinely on the parameter.
-/
import Canon.Lemmas.Reidemeister.ParametricTransversality
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parametric transversality for affine families

A family `p ↦ fun x ↦ S x + L x p` of systems of equations on an open set `Ω`, affine in the
parameter `p`, with `L x` onto at every point `x` of `Ω`.

* `GenericProjection.ae_affine_injective`: with as many equations as unknowns, the zeros are
  nondegenerate for almost every parameter.
* `GenericProjection.ae_affine_ne_zero`: with more equations than unknowns, there is no zero for
  almost every parameter.
* `GenericProjection.ae_affine_countable`: with as many equations as unknowns, there are
  countably many zeros for almost every parameter.
-/

open MeasureTheory Set Filter Topology Module

namespace GenericProjection

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace P] [BorelSpace P]
  {S : X → Y} {L : X → P →L[ℝ] Y} {Ω : Set X}

omit [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] in
/-- The total map of an affine family is as smooth as the family. -/
theorem contDiffOn_affine (hS : ContDiffOn ℝ 1 S Ω) (hL : ContDiffOn ℝ 1 L Ω) :
    ContDiffOn ℝ 1 (fun z : P × X => S z.2 + L z.2 z.1) ((univ : Set P) ×ˢ Ω) := by
  have h2 : MapsTo (Prod.snd : P × X → X) ((univ : Set P) ×ˢ Ω) Ω := fun z hz => hz.2
  exact (hS.comp contDiffOn_snd h2).add ((hL.comp contDiffOn_snd h2).clm_apply contDiffOn_fst)

omit [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] in
/-- The derivative of an affine family in the parameter is its linear part. -/
theorem fderiv_affine_inl (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 1 S Ω) (hL : ContDiffOn ℝ 1 L Ω)
    {p : P} {x : X} (hx : x ∈ Ω) :
    fderiv ℝ (fun z : P × X => S z.2 + L z.2 z.1) (p, x) ∘L ContinuousLinearMap.inl ℝ P X
      = L x := by
  have hd : DifferentiableAt ℝ (fun z : P × X => S z.2 + L z.2 z.1) (p, x) :=
    ((contDiffOn_affine hS hL).differentiableOn (by norm_num)).differentiableAt
      ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, hx⟩)
  have h1 : HasFDerivAt ((fun z : P × X => S z.2 + L z.2 z.1) ∘ fun q => (q, x)) (L x) p :=
    (L x).hasFDerivAt.const_add (S x)
  have h2 := HasFDerivAt.comp (g := fun z : P × X => S z.2 + L z.2 z.1) (f := fun q => (q, x)) p
    hd.hasFDerivAt (hasFDerivAt_prodMk_left p x)
  exact h2.unique h1

omit [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] in
/-- The derivative of an affine family in the unknown is that of the member of the family. -/
theorem fderiv_affine_inr (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ 1 S Ω) (hL : ContDiffOn ℝ 1 L Ω)
    {p : P} {x : X} (hx : x ∈ Ω) :
    fderiv ℝ (fun z : P × X => S z.2 + L z.2 z.1) (p, x) ∘L ContinuousLinearMap.inr ℝ P X
      = fderiv ℝ (fun y => S y + L y p) x := by
  have hd : DifferentiableAt ℝ (fun z : P × X => S z.2 + L z.2 z.1) (p, x) :=
    ((contDiffOn_affine hS hL).differentiableOn (by norm_num)).differentiableAt
      ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, hx⟩)
  exact (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv.symm

/-- For almost every parameter the zeros of a square affine system are nondegenerate. -/
theorem ae_affine_injective (μ : Measure P) [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω)
    (hS : ContDiffOn ℝ 1 S Ω) (hL : ContDiffOn ℝ 1 L Ω) (hXY : finrank ℝ X = finrank ℝ Y)
    (hsurj : ∀ x ∈ Ω, Function.Surjective (L x)) :
    ∀ᵐ p ∂μ, ∀ x ∈ Ω, S x + L x p = 0 →
      Function.Injective (fderiv ℝ (fun y => S y + L y p) x) := by
  have h := ParamTransversality.ae_injective_fderiv_inr μ (isOpen_univ.prod hΩ)
    (contDiffOn_affine hS hL) hXY (by
      rintro ⟨p, x⟩ hz -
      rw [fderiv_affine_inl hΩ hS hL hz.2]
      exact hsurj x hz.2)
  filter_upwards [h] with p hp x hx h0
  have := hp x ⟨mem_univ _, hx⟩ h0
  rwa [fderiv_affine_inr hΩ hS hL hx] at this

/-- For almost every parameter an overdetermined affine system has no zero. -/
theorem ae_affine_ne_zero (μ : Measure P) [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω)
    (hS : ContDiffOn ℝ 1 S Ω) (hL : ContDiffOn ℝ 1 L Ω) (hXY : finrank ℝ X < finrank ℝ Y)
    (hsurj : ∀ x ∈ Ω, Function.Surjective (L x)) :
    ∀ᵐ p ∂μ, ∀ x ∈ Ω, S x + L x p ≠ 0 := by
  have h := ParamTransversality.ae_ne_zero μ (isOpen_univ.prod hΩ) (contDiffOn_affine hS hL) hXY
    (by
      rintro ⟨p, x⟩ hz -
      rw [fderiv_affine_inl hΩ hS hL hz.2]
      exact hsurj x hz.2)
  filter_upwards [h] with p hp x hx
  exact hp x ⟨mem_univ _, hx⟩

omit [FiniteDimensional ℝ Y] in
/-- Nondegenerate zeros of a square system are isolated, so there are only countably many. -/
theorem countable_zeros_of_injective {g : X → Y} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hinj : ∀ x ∈ Ω, g x = 0 → Function.Injective (fderiv ℝ g x)) :
    {x ∈ Ω | g x = 0}.Countable := by
  have hd : IsDiscrete {x ∈ Ω | g x = 0} := by
    refine isDiscrete_iff_nhdsNE.2 fun x hx => ?_
    rw [inf_principal_eq_bot]
    have hd : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hg.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx.1)).hasFDerivAt
    obtain ⟨C, -, hC⟩ := (fderiv ℝ g x).toLinearMap.injective_iff_antilipschitz.1
      (hinj x hx.1 hx.2)
    filter_upwards [hd.eventually_ne ⟨C, hC⟩ (c := g x)] with y hy hy'
    exact hy (hy'.2.trans hx.2.symm)
  have := hd.to_subtype
  exact countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

/-- For almost every parameter a square affine system has countably many zeros. -/
theorem ae_affine_countable (μ : Measure P) [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω)
    (hS : ContDiffOn ℝ 1 S Ω) (hL : ContDiffOn ℝ 1 L Ω) (hXY : finrank ℝ X = finrank ℝ Y)
    (hsurj : ∀ x ∈ Ω, Function.Surjective (L x)) :
    ∀ᵐ p ∂μ, {x ∈ Ω | S x + L x p = 0}.Countable := by
  filter_upwards [ae_affine_injective μ hΩ hS hL hXY hsurj] with p hp
  exact countable_zeros_of_injective hΩ (hS.add (hL.clm_apply contDiffOn_const)) hp

end GenericProjection
