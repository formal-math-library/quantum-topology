/-
Forms on the parameter and the pairs of points.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.FamilyInterface
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Components
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus

/-!
# Forms with a parameter

The derivative of the parameter times a form of degree one of the points is the wedge of the
differential of the parameter with the form plus the parameter times the derivative of the form.
A family with values in bilinear forms is smooth, and closed, as soon as its components are.

## Main definitions and results

* `Gauge.AxelrodSinger.timeWedge`: the wedge with the differential of the parameter.
* `Gauge.AxelrodSinger.extDeriv_time_smul`: the derivative of the product.
* `Gauge.AxelrodSinger.familyPairComponent`: the components of a family.
* `Gauge.AxelrodSinger.smooth_closed_of_components`: smoothness and closedness by components.
* `Gauge.AxelrodSinger.familyPlace`: the parameter and the first point.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Manifold Module
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section TimeWedge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The wedge of the differential of the parameter with a form of degree one of the points. -/
def timeWedge (A : X [⋀^Fin 1]→L[ℝ] V) : (ℝ × X) [⋀^Fin 2]→L[ℝ] V :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.fst ℝ ℝ X).smulRight
      (A.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ X)))

theorem timeWedge_apply (A : X [⋀^Fin 1]→L[ℝ] V) (v : Fin 2 → ℝ × X) :
    timeWedge A v = (v 0).1 • A ![(v 1).2] - (v 1).1 • A ![(v 0).2] := by
  have h0 : (fun j : Fin 1 => (Fin.removeNth 0 v j).2) = ![(v 1).2] := by
    funext j
    fin_cases j
    rfl
  have h1 : (fun j : Fin 1 => (Fin.removeNth 1 v j).2) = ![(v 0).2] := by
    funext j
    fin_cases j
    rfl
  rw [timeWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
  show (v 0).1 • A (fun j => (Fin.removeNth 0 v j).2) +
      -((v 1).1 • A fun j => (Fin.removeNth 1 v j).2) = _
  rw [h0, h1]

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {N : Type*} [TopologicalSpace N] [ChartedSpace HX N]
  [IsManifold J ∞ N]

/-- **The derivative of the parameter times a form.** -/
theorem extDeriv_time_smul {O : Set N} (hO : IsOpen O)
    {η : (x : N) → TangentSpace J x [⋀^Fin 1]→L[ℝ] ℝ} (hη : Manifold.IsSmoothFormOn J O η)
    {z : ℝ × N} (hz : z.2 ∈ O) :
    Manifold.extDeriv (𝓘(ℝ, ℝ).prod J)
        (fun y : ℝ × N => y.1 • Manifold.pullback (𝓘(ℝ, ℝ).prod J) J Prod.snd η y) z =
      (show TangentSpace (𝓘(ℝ, ℝ).prod J) z [⋀^Fin (1 + 1)]→L[ℝ] ℝ from
          timeWedge (X := EX) (η z.2)) +
        z.1 • Manifold.pullback (𝓘(ℝ, ℝ).prod J) J Prod.snd (Manifold.extDeriv J η) z := by
  have hV : IsOpen (Prod.snd ⁻¹' O : Set (ℝ × N)) := hO.preimage continuous_snd
  have hp : Manifold.IsSmoothFormOn (𝓘(ℝ, ℝ).prod J) (Prod.snd ⁻¹' O : Set (ℝ × N))
      (Manifold.pullback (𝓘(ℝ, ℝ).prod J) J Prod.snd η) :=
    hη.pullback hV (fun y _ => contMDiffAt_snd) fun _ hy => hy
  rw [hp.extDeriv_smul_fun_apply hz mdifferentiableAt_fst,
    hη.extDeriv_pullback hV (fun y _ => contMDiffAt_snd) (fun _ hy => hy) hz]
  refine congrArg₂ (· + ·) ?_ rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hd : ∀ w : ℝ × EX, differential (𝓘(ℝ, ℝ).prod J) (fun y : ℝ × N => y.1) z ![w] = w.1 :=
    fun w => (differential_apply mdifferentiableAt_fst w).trans
      (congrArg (fun L : ℝ × EX →L[ℝ] ℝ => L w) mfderiv_fst)
  have hs : ∀ u : Fin 1 → ℝ × EX,
      Manifold.pullback (𝓘(ℝ, ℝ).prod J) J Prod.snd η z u = η z.2 fun i => (u i).2 := fun u =>
    (Manifold.pullback_apply (I := 𝓘(ℝ, ℝ).prod J) (Prod.snd : ℝ × N → N) η z u).trans
      (congrArg (η z.2) (funext fun i =>
        congrArg (fun L : ℝ × EX →L[ℝ] EX => L (u i)) mfderiv_snd))
  refine Eq.trans ?_ (timeWedge_apply (X := EX) (η z.2) v).symm
  rw [wedgeOne_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg,
    ContinuousLinearMap.mul_apply', smul_eq_mul]
  have h0 : (fun j : Fin 1 => (Fin.removeNth 0 v j).2) = ![(v 1).2] := by
    funext j
    fin_cases j
    rfl
  have h1 : (fun j : Fin 1 => (Fin.removeNth 1 v j).2) = ![(v 0).2] := by
    funext j
    fin_cases j
    rfl
  exact congrArg₂ (· + ·) (congrArg₂ (· * ·) (hd _) ((hs _).trans (congrArg (η z.2) h0)))
    (congrArg Neg.neg (congrArg₂ (· * ·) (hd _) ((hs _).trans (congrArg (η z.2) h1))))

end TimeWedge

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

/-- A function with values in forms with bilinear values is smooth if its components are. -/
theorem contDiffWithinAt_of_components {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → X [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)} {S : Set P} {x : P}
    (h : ∀ ξ ζ, ContDiffWithinAt ℝ ∞
      (fun y => (componentAt ξ ζ).compContinuousAlternatingMap (g y)) S x) :
    ContDiffWithinAt ℝ ∞ g S x := by
  classical
  set b := finBasis ℝ E
  set f : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun c => LinearMap.toContinuousLinearMap (b.coord c)
  set Λ : Fin (finrank ℝ E) → Fin (finrank ℝ E) →
      (X [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] X [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := fun c d =>
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ X ℝ (E →L[ℝ] E →L[ℝ] ℝ) (Fin k)
      (ContinuousLinearMap.toSpanSingleton ℝ ((f c).smulRight (f d)))
  have hg : g = fun y => ∑ c, ∑ d,
      Λ c d ((componentAt (b c) (b d)).compContinuousAlternatingMap (g y)) := by
    funext y
    refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
      ContinuousLinearMap.ext fun ζ => ?_
    have key : g y v ξ ζ = ∑ c, ∑ d, b.coord c ξ * b.coord d ζ * g y v (b c) (b d) := by
      conv_lhs => rw [← b.sum_repr ξ, ← b.sum_repr ζ]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Basis.coord_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [key]
    simp [Λ, f, mul_comm, mul_assoc]
  rw [hg]
  exact ContDiffWithinAt.sum fun c _ => ContDiffWithinAt.sum fun d _ =>
    (Λ c d).contDiff.comp_contDiffWithinAt (h (b c) (b d))

end Bilinear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {P : PrincipalBundle G M} {k : ℕ}

/-- The component along `ξ ⊗ ζ` of a family, read along two sections. -/
def familyPairComponent
    (Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (s t : M → P.E) (ξ ζ : E) :
    (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin k]→L[ℝ] ℝ :=
  fun z => (componentAt ξ ζ).compContinuousAlternatingMap (Ω z.1 (s z.2.1) (t z.2.2))

/-- **Smoothness and closedness by components.** -/
theorem smooth_closed_of_components [FiniteDimensional ℝ E]
    (Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (s t : M → P.E) {S : Set (ℝ × (M × M))}
    (hs : ∀ ξ ζ, Manifold.IsSmoothFormOn familyModel S (familyPairComponent Ω s t ξ ζ))
    (hd : ∀ ξ ζ, ∀ z ∈ S, Manifold.extDeriv familyModel (familyPairComponent Ω s t ξ ζ) z = 0) :
    (∀ p₀ : ℝ × (M × M), ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) familyModel p₀
        (familySectionForm Ω s t))
      ((extChartAt familyModel p₀).target ∩ (extChartAt familyModel p₀).symm ⁻¹' S)) ∧
    ∀ z ∈ S, Manifold.extDeriv familyModel (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
      (familySectionForm Ω s t) z = 0 := by
  have hc : ∀ (ξ ζ : E) (p₀ : ℝ × (M × M)),
      formInChartB familyModel p₀ (familyPairComponent Ω s t ξ ζ) = fun y =>
        (componentAt ξ ζ).compContinuousAlternatingMap
          (formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) familyModel p₀ (familySectionForm Ω s t) y) :=
    fun ξ ζ p₀ => formInChartB_comp_continuousLinearMap (componentAt ξ ζ)
      (familySectionForm Ω s t) p₀
  have hat : ∀ z ∈ S, ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) familyModel z
        (familySectionForm Ω s t)) (range familyModel) (extChartAt familyModel z z) := fun z hz =>
    contDiffWithinAt_of_components fun ξ ζ => by
      have h := hs ξ ζ z hz
      rw [hc ξ ζ z] at h
      exact h
  refine ⟨fun p₀ y hy => (Manifold.contDiffWithinAt_formInChart p₀ hy.1 (hat _ hy.2)).mono
    (inter_subset_left.trans (extChartAt_target_subset_range p₀)), fun z hz => ?_⟩
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  have h := hd ξ ζ z hz
  rw [show familyPairComponent Ω s t ξ ζ = fun y =>
      (componentAt ξ ζ).compContinuousAlternatingMap (familySectionForm Ω s t y) from rfl,
    Manifold.extDeriv_comp_apply (componentAt ξ ζ)
      ((hat z hz).differentiableWithinAt (by simp))] at h
  exact congrArg (fun A : (ℝ × (E₃ × E₃)) [⋀^Fin 3]→L[ℝ] ℝ => A v) h

/-- The parameter and the first point of polar coordinates. -/
def familyPlace (x₀ : M) (q : ℝ × PolarSpace) : ℝ × M :=
  (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1)

/-- The differential of the place. -/
theorem hasMFDerivAt_familyPlace {x₀ : M} {q : ℝ × PolarSpace}
    (hq : q.2.1 ∈ (extChartAt (𝓡 3) x₀).target) :
    HasMFDerivAt 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) q
      (placeDifferential x₀ q) := by
  set φ := extChartAt (𝓡 3) x₀
  have hψ : MDifferentiableAt 𝓘(ℝ, E₃) (𝓡 3) φ.symm q.2.1 :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hq)).mdifferentiableAt (by simp)
  have h1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3)
    (show φ.symm q.2.1 ∈ (chartAt E₃ x₀).source by
      rw [← extChartAt_source (𝓡 3)]; exact φ.map_target hq)
  rw [show φ (φ.symm q.2.1) = q.2.1 from φ.right_inv hq,
    ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h1
  have h2 := hψ.hasMFDerivAt
  rw [h1] at h2
  exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).hasMFDerivAt).prodMk
    (h2.comp q ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).hasMFDerivAt)


end Gauge.AxelrodSinger

end
