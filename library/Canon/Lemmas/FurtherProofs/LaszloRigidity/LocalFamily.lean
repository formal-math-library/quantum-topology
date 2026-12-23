/-
Families of representations over open sets that come from one representation by gauge
transformations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.GaugeFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Gauge families over open sets

A smooth family of irreducible representations over an open set of a complex vector space, given by
equivariant invertible matrices `u`, is holomorphic when the forms `u⁻¹ ∂u` are holomorphic in the
parameter.

## Main definition

* `LaszloRigidity.IsGaugeFamilyOn`

## Main results

* `LaszloRigidity.IsGaugeFamilyOn.isTangentForm`: the forms of the derivatives of the family.
* `LaszloRigidity.IsGaugeFamilyOn.differentiableAt_comp`: holomorphic functions along the family.
-/

open Complex Matrix Set Filter Function Topology FlatConnection QuantumRep.SUn
open FurtherTheory FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ} {d : ZMod n}

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Over the open set `U` the smooth family `F` of representations comes from the representation
`ρ₀` by the gauge transformations `u a` over the surface marked by `h`. -/
structure IsGaugeFamilyOn (U : Set E) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (ρ₀ : IrreducibleRep g n d) (F : E → IrreducibleRep g n d)
    (u : E → ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  isOpen : IsOpen U
  isSmoothFamilyAt : ∀ a ∈ U, IsSmoothFamilyAt 𝓘(ℝ, E) F a
  contDiffOn : ContDiffOn ℝ ∞ (uncurry u) (U ×ˢ upperHalfPlaneSet)
  isUnit : ∀ a ∈ U, ∀ z ∈ upperHalfPlaneSet, IsUnit (u a z)
  apply_moebius : ∀ a ∈ U, ∀ x, ∀ z ∈ upperHalfPlaneSet, u a (moebius (markedGenerator h x) z) =
    (F a).holonomy (FreeGroup.of x) * u a z * star (ρ₀.holonomy (FreeGroup.of x))

/-- A neighbourhood of a point is the image of the whole space under a smooth map that is the
identity near the point. -/
theorem exists_retraction [FiniteDimensional ℝ E] {U : Set E} {a : E} (hU : U ∈ 𝓝 a) :
    ∃ φ : E → E, ContDiff ℝ ∞ φ ∧ (∀ b, φ b ∈ U) ∧ φ =ᶠ[𝓝 a] id := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  let f : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun b => a + f b • (b - a), contDiff_const.add (f.contDiff.smul (by fun_prop)),
    fun b => hrU ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg f.nonneg]
    by_cases hb : dist b a < r
    · rw [dist_eq_norm] at hb
      exact (mul_le_of_le_one_left (norm_nonneg _) f.le_one).trans_lt hb
    · rw [f.zero_of_le_dist (not_lt.1 hb), zero_mul]
      exact hr
  · filter_upwards [f.eventuallyEq_one] with b hb
    rw [hb, Pi.one_apply, one_smul, add_sub_cancel, id]

/-- Over the whole space such a family is a gauge family. -/
theorem IsGaugeFamilyOn.comp {U : Set E} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ₀ : IrreducibleRep g n d} {F : E → IrreducibleRep g n d}
    {u : E → ℂ → Matrix (Fin n) (Fin n) ℂ} (hu : IsGaugeFamilyOn U h ρ₀ F u) {φ : E → E}
    (hφ : ContDiff ℝ ∞ φ) (hφU : ∀ b, φ b ∈ U) :
    IsGaugeFamily h ρ₀ (fun b => F (φ b)) fun b => u (φ b) where
  isSmoothFamilyAt := fun b => (hu.isSmoothFamilyAt _ (hφU b)).comp hφ.contMDiff.contMDiffAt
  contDiffOn := hu.contDiffOn.comp (f := fun p : E × ℂ => (φ p.1, p.2))
    ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun p hp => ⟨hφU p.1, hp.2⟩
  isUnit := fun b => hu.isUnit _ (hφU b)
  apply_moebius := fun b => hu.apply_moebius _ (hφU b)

end Real

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {J : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {U : Set V}
  {ρ₀ : IrreducibleRep g n d} {F : V → IrreducibleRep g n d} {u : V → ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hu : IsGaugeFamilyOn U h ρ₀ F u) {a : V} (ha : a ∈ U)

include hA hg hu ha

omit [FiniteDimensional ℂ V] in
/-- The family of classes is smooth. -/
theorem IsGaugeFamilyOn.contMDiffAt : ContMDiffAt 𝓘(ℝ, V) (𝓡 (moduliDim g n)) ∞
    (fun b => (F b).toModuli) a :=
  hA.contMDiffAt_toModuli (by lia) (hu.isSmoothFamilyAt a ha)

/-- **The forms of the derivatives of the family.** -/
theorem IsGaugeFamilyOn.isTangentForm (v : V) : IsTangentForm h (F a)
    (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (F b).toModuli) a v) fun z =>
      u a z * fderiv ℝ (fun b => (u b z)⁻¹ * dz (u b) z) a v * (u a z)⁻¹ := by
  have := FiniteDimensional.complexToReal V
  obtain ⟨φ, hφ, hφU, hφa⟩ := exists_retraction (hu.isOpen.mem_nhds ha)
  have hφa' : φ a = a := hφa.self_of_nhds
  have hu' := hu.comp hφ hφU
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by lia) (F (φ a))
  have hd : MDifferentiableAt 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (F (φ b)).toModuli) a :=
    (hA.contMDiffAt_toModuli (by lia) (hu'.isSmoothFamilyAt a)).mdifferentiableAt (by simp)
  have h1 := IsTangentForm.of_family (F := fun b => F (φ b)) (p := a) hL
    (.of_forall hu'.isSmoothFamilyAt) hd (hu'.isAffineSection (v, 0) a)
  have h2 : (fun b => (F (φ b)).toModuli) =ᶠ[𝓝 a] fun b => (F b).toModuli :=
    hφa.mono fun b hb => by simp only [hb, id]
  rw [h2.mfderiv_eq, hφa'] at h1
  refine h1.congr fun z hz => ?_
  have h3 : (fun b => (u (φ b) z)⁻¹ * dz (u (φ b)) z) =ᶠ[𝓝 a] fun b => (u b z)⁻¹ * dz (u b) z :=
    hφa.mono fun b hb => by simp only [hb, id]
  rw [hu'.dz_gaugeVariation _ a hz, hφa', cderiv_congr h3, Faithful.cderiv, map_zero, smul_zero,
    add_zero]

omit [FiniteDimensional ℂ V] in
/-- The derivatives of functions along the family. -/
theorem IsGaugeFamilyOn.fderiv_comp {f : irreducibleModuli g n d → ℂ}
    (hf : ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f (F a).toModuli) (v : V) :
    fderiv ℝ (fun b => f (F b).toModuli) a v = dComplex (𝓡 (moduliDim g n)) f (F a).toModuli
      (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (F b).toModuli) a v) :=
  congrArg (fun L : V →L[ℝ] ℂ => L v) (mfderiv_eq_fderiv.symm.trans
    (mfderiv_comp a (hf.mdifferentiableAt (by simp))
      ((hu.contMDiffAt hA hg ha).mdifferentiableAt (by simp))))

variable (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))
  (hβ : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℂ (fun b => (u b z)⁻¹ * dz (u b) z) a)

include hJ hβ

/-- **The derivatives of the family are complex linear.** -/
theorem IsGaugeFamilyOn.mfderiv_I_smul (v : V) :
    (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (F b).toModuli) a (I • v) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) =
    J (F a).toModuli (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (F b).toModuli) a v) := by
  have h1 := hu.isTangentForm hA hg ha
  refine (h1 (I • v)).eq hg hh ((h1 v).I_smul hg hh (hJ _)) fun z hz => ?_
  have h2 : ∀ v, fderiv ℝ (fun b => (u b z)⁻¹ * dz (u b) z) a v =
      fderiv ℂ (fun b => (u b z)⁻¹ * dz (u b) z) a v := fun v => by
    rw [(hβ z hz).fderiv_restrictScalars ℝ]
    rfl
  rw [h2, h2, map_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Holomorphic functions are holomorphic along the family.** -/
theorem IsGaugeFamilyOn.differentiableAt_comp {f : irreducibleModuli g n d → ℂ}
    (hf : IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (fun m => J m) f (F a).toModuli) :
    DifferentiableAt ℂ (fun b => f (F b).toModuli) a := by
  have hs := hu.contMDiffAt hA hg ha
  have hd : DifferentiableAt ℝ (fun b => f (F b).toModuli) a :=
    (hf.1.comp a hs).contDiffAt.differentiableAt (by simp)
  refine differentiableAt_of_fderiv_I_smul hd fun v => ?_
  rw [hu.fderiv_comp hA hg ha hf.1, hu.fderiv_comp hA hg ha hf.1,
    hu.mfderiv_I_smul hA hg ha hJ hβ]
  exact hf.2 _

end LaszloRigidity

end
