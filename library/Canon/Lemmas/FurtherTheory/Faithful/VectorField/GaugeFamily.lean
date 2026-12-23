/-
Families of representations that come from one representation by gauge transformations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Along
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentForm

/-!
# Gauge families

A smooth family of representations over a complex vector space, given by equivariant invertible
matrices `u`, is a holomorphic map to the irreducible locus when the connection forms `u⁻¹ ∂u` are
holomorphic in the parameter.

## Main definitions

* `FurtherTheory.Faithful.IsGaugeFamily`: families given by equivariant matrices.
* `FurtherTheory.Faithful.gaugeVariation`: their logarithmic derivatives.

## Main result

* `FurtherTheory.Faithful.IsGaugeFamily.isHolomorphicInto`
-/

open Complex Matrix Set Filter Function Topology FlatConnection QuantumRep.SUn
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivatives in parameters commute with `∂`. -/
theorem dz_cderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {U : E × ℂ → V} {a : E}
    {z : ℂ} (hU : ContDiffAt ℝ ∞ U (a, z)) (ξ : E × E) :
    dz (fun w => cderiv ξ (fun b => U (b, w)) a) z =
      cderiv ξ (fun b => dz (fun w => U (b, w)) z) a := by
  have hd : ∀ᶠ p in 𝓝 (a, z), DifferentiableAt ℝ U p :=
    ((hU.of_le (by norm_cast) : ContDiffAt ℝ 1 U (a, z)).eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by simp)
  have h1 : (fun w => cderiv ξ (fun b => U (b, w)) a) =ᶠ[𝓝 z]
      fun w => cderiv (paramVector ξ) U (a, w) :=
    ((Continuous.prodMk_right a).continuousAt.eventually hd).mono fun w hw =>
      (cderiv_paramVector hw).symm
  have h2 : (fun b => dz (fun w => U (b, w)) z) =ᶠ[𝓝 a]
      fun b => cderiv (conjVector (barVector E)) U (b, z) :=
    ((Continuous.prodMk_left z).continuousAt.eventually hd).mono fun b hb =>
      (cderiv_conj_barVector hb).symm
  rw [(dz_congr h1).1, cderiv_congr h2,
    ← cderiv_conj_barVector ((contDiffAt_cderiv hU).differentiableAt (by simp)), cderiv_comm hU,
    cderiv_paramVector ((contDiffAt_cderiv hU).differentiableAt (by simp))]

/-- The smooth family `F` of representations comes from the representation `ρ₀` by the gauge
transformations `u a` over the surface marked by `h`. -/
structure IsGaugeFamily (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ₀ : IrreducibleRep g n d)
    (F : E → IrreducibleRep g n d) (u : E → ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  isSmoothFamilyAt : ∀ a, IsSmoothFamilyAt 𝓘(ℝ, E) F a
  contDiffOn : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ upperHalfPlaneSet)
  isUnit : ∀ a, ∀ z ∈ upperHalfPlaneSet, IsUnit (u a z)
  apply_moebius : ∀ a x, ∀ z ∈ upperHalfPlaneSet, u a (moebius (markedGenerator h x) z) =
    (F a).holonomy (FreeGroup.of x) * u a z * star (ρ₀.holonomy (FreeGroup.of x))

/-- The logarithmic derivative of a family of matrix functions along a complexified vector. -/
def gaugeVariation (u : E → ℂ → Matrix (Fin n) (Fin n) ℂ) (ξ : E × E) (a : E) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  cderiv ξ (fun b => u b z) a * (u a z)⁻¹

namespace IsGaugeFamily

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ₀ : IrreducibleRep g n d}

section Variation

variable {F : E → IrreducibleRep g n d} {u : E → ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hu : IsGaugeFamily h ρ₀ F u)

include hu

theorem contDiffAt (a : E) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (uncurry u) (a, z) :=
  hu.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨mem_univ a, hz⟩)

theorem inv_mul (a : E) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : (u a z)⁻¹ * u a z = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hu.isUnit a z hz))

theorem mul_inv (a : E) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : u a z * (u a z)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hu.isUnit a z hz))

theorem contDiffAt_inv (a : E) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => (u p.1 p.2)⁻¹) (a, z) := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  obtain ⟨U, hU⟩ := hu.isUnit a z hz
  exact ContDiffAt.comp (g := Ring.inverse) (f := uncurry u) (a, z)
    (by rw [uncurry_apply_pair, ← hU]; exact contDiffAt_ringInverse ℝ U) (hu.contDiffAt a hz)

/-- The logarithmic derivative of the gauge transformations is smooth. -/
theorem contDiffAt_gaugeVariation (ξ : E × E) (a : E) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (gaugeVariation u ξ a) z := by
  have h1 : ContDiffAt ℝ ∞ (fun p : E × ℂ => cderiv (paramVector ξ) (uncurry u) p *
      (u p.1 p.2)⁻¹) (a, z) :=
    (contDiffAt_cderiv (hu.contDiffAt a hz)).mul (hu.contDiffAt_inv a hz)
  refine (h1.comp z (f := fun w => (a, w)) (by fun_prop)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  rw [gaugeVariation, Function.comp_apply, cderiv_paramVector ((hu.contDiffAt a hw).differentiableAt
    (by simp))]
  rfl

theorem differentiableAt_param (a : E) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℝ (fun b => u b z) a :=
  DifferentiableAt.comp (g := uncurry u) (f := fun b => (b, z)) a
    ((hu.contDiffAt a hz).differentiableAt (by simp)) (by fun_prop)

/-- The logarithmic derivative of the gauge transformations changes under the marked generators by
that of the representations. -/
theorem isAffineSection (ξ : E × E) (a : E) :
    IsAffineSection h (F a) (logVariation F ξ a) (gaugeVariation u ξ a) := by
  refine ⟨fun z hz => (hu.contDiffAt_gaugeVariation ξ a hz).contDiffWithinAt, fun x z hz => ?_⟩
  have hF : DifferentiableAt ℝ (fun b => (F b).holonomy (FreeGroup.of x)) a :=
    ((hu.isSmoothFamilyAt a).contDiffAt_matrix _).differentiableAt (by simp)
  have h0 : star (ρ₀.holonomy (FreeGroup.of x)) * ρ₀.holonomy (FreeGroup.of x) = 1 :=
    mul_eq_one_comm.1 (ρ₀.holonomy_mul_star _)
  have h1 : (u a (moebius (markedGenerator h x) z))⁻¹ = ρ₀.holonomy (FreeGroup.of x) * (u a z)⁻¹ *
      star ((F a).holonomy (FreeGroup.of x)) := by
    rw [hu.apply_moebius a x z hz]
    refine Matrix.inv_eq_right_inv ?_
    simp only [mul_assoc]
    rw [← mul_assoc (star (ρ₀.holonomy _)), h0, one_mul, ← mul_assoc (u a z), hu.mul_inv a hz,
      one_mul, (F a).holonomy_mul_star]
  have h2 := cderiv_mul (ξ := ξ) (hF.mul (hu.differentiableAt_param a hz))
    (differentiableAt_const (star (ρ₀.holonomy (FreeGroup.of x))))
  rw [gaugeVariation, h1, gaugeVariation, logVariation]
  simp only [hu.apply_moebius _ x z hz]
  refine (congrArg (· * _) h2).trans ?_
  rw [cderiv_const, mul_zero, add_zero]
  refine (congrArg (· * _ * _) (cderiv_mul hF (hu.differentiableAt_param a hz))).trans ?_
  simp only [mul_assoc, add_mul]
  rw [← mul_assoc (star (ρ₀.holonomy _)), h0, one_mul, ← mul_assoc (u a z), hu.mul_inv a hz,
    one_mul]

/-- The derivative of the logarithmic derivative. -/
theorem dz_gaugeVariation (ξ : E × E) (a : E) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    dz (gaugeVariation u ξ a) z =
      u a z * cderiv ξ (fun b => (u b z)⁻¹ * dz (u b) z) a * (u a z)⁻¹ := by
  have hd := (hu.contDiffAt_gaugeVariation ξ a hz).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (u a) z := DifferentiableAt.comp (g := uncurry u)
    (f := fun w => (a, w)) z ((hu.contDiffAt a hz).differentiableAt (by simp)) (by fun_prop)
  have hβ : DifferentiableAt ℝ (fun b => (u b z)⁻¹ * dz (u b) z) a := by
    have h1 := (hu.contDiffAt_inv a hz).mul (contDiffAt_dz_param (f := u) (hu.contDiffAt a hz)).1
    exact DifferentiableAt.comp (f := fun b => (b, z)) a (h1.differentiableAt (by simp))
      (by fun_prop)
  -- both sides come from the mixed derivative of `u`
  have h1 : dz (fun w => gaugeVariation u ξ a w * u a w) z =
      cderiv ξ (fun b => u b z * ((u b z)⁻¹ * dz (u b) z)) a := by
    have e1 : (fun w => gaugeVariation u ξ a w * u a w) =ᶠ[𝓝 z]
        fun w => cderiv ξ (fun b => u b w) a := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      rw [gaugeVariation, mul_assoc, hu.inv_mul a hw, mul_one]
    simp only [← mul_assoc, hu.mul_inv _ hz, one_mul]
    rw [(dz_congr e1).1]
    exact dz_cderiv (U := uncurry u) (hu.contDiffAt a hz) ξ
  rw [(dz_mul hd hw).1, cderiv_mul (hu.differentiableAt_param a hz) hβ] at h1
  have h2 : gaugeVariation u ξ a z * dz (u a) z =
      cderiv ξ (fun b => u b z) a * ((u a z)⁻¹ * dz (u a) z) := mul_assoc _ _ _
  rw [h2, add_comm, add_right_inj] at h1
  rw [← h1, mul_assoc, hu.mul_inv a hz, mul_one]

end Variation

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g) {hh : IsTeichmullerPoint h}
  {J : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m)) {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] {F : V → IrreducibleRep g n d} {u : V → ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hu : IsGaugeFamily h ρ₀ F u)
  (hβ : ∀ z ∈ upperHalfPlaneSet, Differentiable ℂ fun a => (u a z)⁻¹ * dz (u a) z)

include hA hg hJ hu hβ

/-- The derivative of the classes commutes with the complex structures. -/
theorem mfderiv_I_smul (a v : V) :
    (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (F b).toModuli) a (I • v) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) =
    J (F a).toModuli (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (F b).toModuli) a v) := by
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by lia) (F a)
  have hd : MDifferentiableAt 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (F b).toModuli) a :=
    (hA.contMDiffAt_toModuli (by lia) (hu.isSmoothFamilyAt a)).mdifferentiableAt (by simp)
  have h1 := fun v => IsTangentForm.of_family hL (.of_forall hu.isSmoothFamilyAt) hd
    (hu.isAffineSection (v, 0) a)
  refine (h1 (I • v)).eq hg hh ((h1 v).I_smul hg hh (hJ _)) fun z hz => ?_
  have h2 : ∀ v, cderiv (v, 0) (fun b => (u b z)⁻¹ * dz (u b) z) a =
      fderiv ℂ (fun b => (u b z)⁻¹ * dz (u b) z) a v := fun v => by
    rw [cderiv, map_zero, smul_zero, add_zero, (hβ z hz a).fderiv_restrictScalars ℝ]
    rfl
  rw [hu.dz_gaugeVariation _ a hz, hu.dz_gaugeVariation _ a hz, h2, h2, map_smul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **Families with holomorphic connection forms are holomorphic** maps to the irreducible locus. -/
theorem isHolomorphicInto : IsHolomorphicInto (𝓡 (moduliDim g n)) (fun m => J m)
    fun a => (F a).toModuli := by
  have hs : ContMDiff 𝓘(ℝ, V) (𝓡 (moduliDim g n)) ∞ fun a => (F a).toModuli := fun a =>
    hA.contMDiffAt_toModuli (by lia) (hu.isSmoothFamilyAt a)
  refine ⟨hs.continuous, fun f a hf => ?_⟩
  have hf' := hf.self_of_nhds
  have hd : DifferentiableAt ℝ (fun b => f (F b).toModuli) a :=
    (hf'.1.comp a (hs a)).contDiffAt.differentiableAt (by simp)
  have h1 : ∀ v, fderiv ℝ (fun b => f (F b).toModuli) a v = dComplex (𝓡 (moduliDim g n)) f
      (F a).toModuli (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (F b).toModuli) a v) :=
    fun v => congrArg (fun L : V →L[ℝ] ℂ => L v) (mfderiv_eq_fderiv.symm.trans
      (mfderiv_comp a (hf'.1.mdifferentiableAt (by simp)) ((hs a).mdifferentiableAt (by simp))))
  refine differentiableAt_of_fderiv_I_smul hd fun v => ?_
  rw [h1, h1, mfderiv_I_smul hA hg hJ hu hβ]
  exact hf'.2 _

end IsGaugeFamily

end FurtherTheory.Faithful
