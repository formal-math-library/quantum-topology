/-
The normalised holomorphic forms of a canonical system of loops and their matrix of periods.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.Coefficient
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The period matrix

For a canonical system of loops `A i`, `B i` on a compact connected Riemann surface the periods
along the loops `A i` determine a holomorphic form and may be prescribed.  The periods along the
loops `B i` of the forms dual to the `A i` are a symmetric matrix with positive definite imaginary
part.

## Main results

* `eq_of_integralAlong_eq`, `exists_integralAlong_eq`: the periods along the first loops.
* `isSymm_and_posDef_periods`: the period matrix.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface TopologicalRecursion Complex
open scoped Topology ContDiff Manifold ComplexConjugate Matrix

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {g : ℕ}

/-- The integrals of holomorphic forms along curves of class `C¹`. -/
def loopPeriods {γ : Fin g → ℝ → X} (hγ : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ i)) :
    holomorphicOneForms X →ₗ[ℂ] Fin g → ℂ where
  toFun θ i := loopIntegral θ.1 (γ i)
  map_add' θ φ := funext fun i => by
    rw [Pi.add_apply, loopIntegral, loopIntegral, loopIntegral, ← intervalIntegral.integral_add
      ((continuous_formAlong_of_mem θ.2 (hγ i)).intervalIntegrable 0 1)
      ((continuous_formAlong_of_mem φ.2 (hγ i)).intervalIntegrable 0 1)]
    exact congrArg (intervalIntegral · 0 1 _) (funext fun t => add_mul _ _ _)
  map_smul' c θ := funext fun i => by
    rw [Pi.smul_apply, loopIntegral, loopIntegral, RingHom.id_apply,
      ← intervalIntegral.integral_smul]
    exact congrArg (intervalIntegral · 0 1 _) (funext fun t => mul_assoc _ _ _)

variable [CompactSpace X]

/-- The Hermitian product of holomorphic forms is positive. -/
theorem hermitianProduct_self_pos {f : holomorphicOneForms X} (hf : f ≠ 0) :
    0 < (hermitianProduct X f f).re := by
  have h1 : 0 ≤ (hermitianProduct X f f).re := by
    obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
    choose t ht0 ht using C.nonneg
    rw [hermitianProduct_apply, formPairing, hC, Cutoffs.integral, re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    have h2 : ∀ z, C.fn j ((C.chart j).1.symm z) *
        (conj (f.1 (C.chart j) z) * f.1 (C.chart j) z) =
        ((t j ((C.chart j).1.symm z) * normSq (f.1 (C.chart j) z) : ℝ) : ℂ) := fun z => by
      simp only [ht, ofReal_mul, normSq_eq_conj_mul_self]
    simp only [h2, integral_complex_ofReal, ofReal_re]
    exact MeasureTheory.integral_nonneg fun z => mul_nonneg (ht0 _ _) (normSq_nonneg _)
  refine h1.lt_of_ne fun h2 => hf (Subtype.ext (eq_zero_of_formPairing_conj_eq_zero f.2 ?_))
  exact Complex.ext h2.symm (conj_eq_iff_im.1 (conj_hermitianProduct f f))

variable [ConnectedSpace X] {A B : Fin g → ℝ → X}

/-- The periods along the first loops determine a holomorphic form and may be prescribed. -/
theorem loopPeriods_bijective (hg : Module.finrank ℂ (holomorphicOneForms X) = g)
    (h : IsCanonicalLoopSystem A B) :
    Function.Bijective (loopPeriods fun i => (h.isSimpleLoop_A i).contMDiff) := by
  have h1 : Function.Injective (loopPeriods fun i => (h.isSimpleLoop_A i).contMDiff) := by
    refine (injective_iff_map_eq_zero _).2 fun θ hθ => ?_
    by_contra h0
    have h2 := (riemann_bilinear hg h θ.2 θ.2).2
    have h3 : ∀ i, loopIntegral θ.1 (A i) = 0 := congrFun hθ
    simp only [h3, map_zero, zero_mul, mul_zero, sub_zero, Finset.sum_const_zero] at h2
    have h4 := hermitianProduct_self_pos h0
    rw [hermitianProduct_apply, (mul_eq_zero.1 h2.symm).resolve_left (by simp)] at h4
    exact lt_irrefl 0 h4
  exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hg.trans (Module.finrank_fin_fun ℂ).symm)).1 h1⟩

/-- A holomorphic form is determined by its periods along the first loops. -/
theorem eq_of_integralAlong_eq (hg : Module.finrank ℂ (holomorphicOneForms X) = g)
    (h : IsCanonicalLoopSystem A B) {η η' : X → ℂ}
    (hη : ∀ p, AnalyticAt ℂ (chartCoeff η p) (extChartAt 𝓘(ℂ) p p))
    (hη' : ∀ p, AnalyticAt ℂ (chartCoeff η' p) (extChartAt 𝓘(ℂ) p p))
    (hA : ∀ i, integralAlong η (A i) = integralAlong η' (A i)) : η = η' := by
  have h1 : (⟨formOf η, formOf_mem hη⟩ : holomorphicOneForms X) =
      ⟨formOf η', formOf_mem hη'⟩ :=
    (loopPeriods_bijective hg h).1 (funext fun i => by
      simp only [loopPeriods, LinearMap.coe_mk, AddHom.coe_mk, loopIntegral_formOf, hA])
  funext p
  rw [← formOf_self η p, show formOf η = formOf η' from congrArg Subtype.val h1,
    formOf_self]

/-- The periods of a holomorphic form along the first loops may be prescribed. -/
theorem exists_integralAlong_eq (hg : Module.finrank ℂ (holomorphicOneForms X) = g)
    (h : IsCanonicalLoopSystem A B) (c : Fin g → ℂ) :
    ∃ η : X → ℂ, (∀ p, AnalyticAt ℂ (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)) ∧
      ∀ i, integralAlong η (A i) = c i := by
  obtain ⟨θ, hθ⟩ := (loopPeriods_bijective hg h).2 c
  refine ⟨_, analyticAt_chartCoeff θ.2, fun i => ?_⟩
  rw [← loopIntegral_formOf, formOf_coefficient θ.2]
  exact congrFun hθ i

/-- **The period matrix** is symmetric with positive definite imaginary part. -/
theorem isSymm_and_posDef_periods (hg : Module.finrank ℂ (holomorphicOneForms X) = g)
    (h : IsCanonicalLoopSystem A B) {η : Fin g → X → ℂ}
    (hη : ∀ j p, AnalyticAt ℂ (chartCoeff (η j) p) (extChartAt 𝓘(ℂ) p p))
    (hA : ∀ j k, integralAlong (η j) (A k) = if j = k then 1 else 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : ∀ j k, τ j k = integralAlong (η j) (B k)) :
    τ.IsSymm ∧ (τ.map im).PosDef := by
  set θ : Fin g → holomorphicOneForms X := fun j => ⟨formOf (η j), formOf_mem (hη j)⟩
  have hθA : ∀ j k, loopIntegral (θ j).1 (A k) = if j = k then 1 else 0 := fun j k =>
    (loopIntegral_formOf _ _).trans (hA j k)
  have hθB : ∀ j k, loopIntegral (θ j).1 (B k) = τ j k := fun j k =>
    (loopIntegral_formOf _ _).trans (hτ j k).symm
  have hsymm : τ.IsSymm := Matrix.IsSymm.ext fun j k => by
    have h1 := (riemann_bilinear hg h (θ j).2 (θ k).2).1
    simp only [hθA, hθB] at h1
    simpa [Finset.sum_sub_distrib, sub_eq_zero] using h1
  refine ⟨hsymm, .of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · exact Matrix.IsHermitian.ext fun j k => by simp [hsymm.apply j k]
  · set f : holomorphicOneForms X := ∑ j, (x j : ℂ) • θ j
    have hfA : ∀ k, loopIntegral f.1 (A k) = x k := fun k => by
      have h1 := congrFun (map_sum (loopPeriods fun i => (h.isSimpleLoop_A i).contMDiff)
        (fun j => (x j : ℂ) • θ j) Finset.univ) k
      refine h1.trans ?_
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp [loopPeriods, hθA]
    have hfB : ∀ k, loopIntegral f.1 (B k) = ∑ j, x j * τ j k := fun k => by
      have h1 := congrFun (map_sum (loopPeriods fun i => (h.isSimpleLoop_B i).contMDiff)
        (fun j => (x j : ℂ) • θ j) Finset.univ) k
      refine h1.trans ?_
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp [loopPeriods, hθB]
    have hf : f ≠ 0 := fun h0 => hx (funext fun k => by
      have h1 := hfA k
      rw [h0] at h1
      simpa [loopIntegral, formAlong] using h1.symm)
    have h1 := congrArg im (riemann_bilinear hg h f.2 f.2).2
    have h2 := hermitianProduct_self_pos hf
    rw [hermitianProduct_apply] at h2
    simp only [hfA, hfB, conj_ofReal] at h1
    have h3 : (∑ k, ((x k : ℂ) * ∑ j, x j * τ j k - conj (∑ j, x j * τ j k) * x k)).im =
        2 * (star x ⬝ᵥ (τ.map im *ᵥ x)) := by
      rw [im_sum, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h4 : (∑ j, (x j : ℂ) * τ j k).im = (τ.map im *ᵥ x) k := by
        simp [Matrix.mulVec, dotProduct, mul_comm, hsymm.apply]
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, conj_im, conj_re, h4, Pi.star_apply,
        star_trivial]
      ring
    rw [h3] at h1
    have h5 : ∀ w : ℂ, (2 * I * w).im = 2 * w.re := fun w => by simp [mul_assoc]
    rw [h5] at h1
    linarith

end FurtherTheory.RiemannRelations
