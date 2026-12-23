/-
Functionals on the tangent spaces of the irreducible locus as inner products with holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointForm
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentForm

/-!
# Inner products of tangent vectors and holomorphic forms

Over a marked surface, the inner product of a form of a tangent vector with a holomorphic form does
not depend on the choice of the form of the vector.  All linear functionals on the tangent space are
of this kind.

## Main definitions

* `FurtherTheory.Faithful.formInner`: the inner product of one-forms with matrix values.

## Main results

* `FurtherTheory.Faithful.IsTangentForm.formInner_eq`: the inner product depends on the vector.
* `FurtherTheory.Faithful.exists_formInner_eq`: all functionals are inner products.
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open MeasureTheory
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {ι : RelatorGroup g →* SL(2, ℝ)} {χ : ℂ → ℝ} {ψ b b' e : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The inner product over the cut-off of two one-forms with matrix values. -/
def formInner (χ : ℂ → ℝ) (ψ b : ℂ → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∫ z, inner ℂ (toVec (ψ z)) (χ z • toVec (b z))

variable (n) in
/-- The matrices read as vectors, as a continuous linear map. -/
def toVecCLM : Matrix (Fin n) (Fin n) ℂ →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
  LinearMap.toContinuousLinearMap toVec.toLinearMap

/-- The value of the map. -/
@[simp]
theorem toVecCLM_apply (Y : Matrix (Fin n) (Fin n) ℂ) : toVecCLM n Y = toVec Y :=
  rfl

/-- Only the values on the half-plane count. -/
theorem IsCutoff.formInner_congr (hχ : IsCutoff ι χ) (hb : EqOn b b' upperHalfPlaneSet) :
    formInner χ ψ b = formInner χ ψ b' :=
  integral_congr_ae (Eventually.of_forall fun z => by
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [hb hz]
    · have h0 : χ z = 0 := by_contra fun hn => hz (hχ.tsupport_subset (subset_tsupport _ hn))
      simp [h0])

/-- The inner product is linear in the second form. -/
theorem IsCutoff.formInner_add_smul (hχ : IsCutoff ι χ) (hψ : ContinuousOn ψ upperHalfPlaneSet)
    (hb : ContinuousOn b upperHalfPlaneSet) (hb' : ContinuousOn b' upperHalfPlaneSet) (c : ℂ) :
    formInner χ ψ (fun z => b z + c • b' z) = formInner χ ψ b + c * formInner χ ψ b' := by
  have h1 : ∀ {b}, ContinuousOn b upperHalfPlaneSet →
      Integrable fun z => inner ℂ (toVec (ψ z)) (χ z • toVec (b z)) := fun hb =>
    hχ.integrable_inner ((toVecCLM n).continuous.comp_continuousOn hψ)
      ((toVecCLM n).continuous.comp_continuousOn hb)
  rw [formInner, formInner, formInner, ← integral_const_mul,
    ← integral_add (h1 hb) ((h1 hb').const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_add, map_smul, smul_add, inner_add_right, smul_comm _ c, inner_smul_right]

/-- The inner product with a multiple of a form. -/
theorem formInner_smul (χ : ℂ → ℝ) (ψ b : ℂ → Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    formInner χ ψ (fun z => c • b z) = c * formInner χ ψ b := by
  rw [formInner, formInner, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_smul, smul_comm _ c, inner_smul_right]

/-- The inner product is Hermitian. -/
theorem conj_formInner (χ : ℂ → ℝ) (ψ b : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    conj (formInner χ b ψ) = formInner χ ψ b := by
  rw [formInner, formInner, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [← Complex.coe_smul, inner_smul_right, map_mul, conj_ofReal, inner_conj_symm]

variable (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)

include hι

/-- Sections of the adjoint bundle are equivariant maps. -/
theorem IsAffineSection.mem_equivariantMaps (he : IsAffineSection h ρ 0 e) :
    (fun z => toVec (e z)) ∈ equivariantMaps ι (adjointRep ρ) := by
  refine ⟨fun γ z hz => ?_, ((toVecCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn he.contDiffOn⟩
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
  have e1 : ι.comp (PresentedGroup.mk _) = FreeGroup.lift (markedGenerator h) :=
    FreeGroup.ext_hom _ _ fun x => by simpa [PresentedGroup.of] using hι x
  rw [adjointRep_mk, ← equivariant_of_generators (Z := e) (h := h) (fun x w hw => by
    simpa using he.apply_moebius x w hw) v hz, ← e1, Pi.zero_apply, zero_add]
  rfl

variable (hpc : IsProperCocompact ι) (hχ : IsCutoff ι χ)

include hpc hχ

/-- Derivatives of sections are orthogonal to the holomorphic forms. -/
theorem formInner_dz (hψ : IsAdjointDifferential h ρ ψ) (he : IsAffineSection h ρ 0 e) :
    formInner χ ψ (dz e) = 0 := by
  have h1 := he.mem_equivariantMaps hι
  refine Eq.trans ?_ (hχ.integral_inner_smul_dz_eq_zero (F := fun z => toVec (ψ z)) hpc
    (toVec_smul_moebius hι hψ) ((toVecCLM n).differentiable.comp_differentiableOn
      (differentiableOn_of_isAdjointDifferential hψ)) h1.1 h1.2)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · have := (dz_clm (toVecCLM n) (he.differentiableAt hz)).1
    simp only [toVecCLM_apply] at this
    simp only [this]
  · have h0 : χ z = 0 := by_contra fun hn => hz (hχ.tsupport_subset (subset_tsupport _ hn))
    simp [h0]

omit hpc in
/-- A holomorphic form orthogonal to itself vanishes. -/
theorem eq_zero_of_formInner_self (hψ : IsAdjointDifferential h ρ ψ) (h0 : formInner χ ψ ψ = 0)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : ψ z = 0 := by
  have h1 := hχ.eq_zero_of_integral_inner (φ := fun z => toVec (ψ z)) (R := adjointRep ρ)
    ⟨toVec_smul_moebius hι hψ, (toVecCLM n).differentiable.comp_differentiableOn
      (differentiableOn_of_isAdjointDifferential hψ)⟩ h0 hz
  simpa using h1

omit hι hpc hχ

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
  {v v' : EuclideanSpace ℝ (Fin (moduliDim g n))}

/-- The forms of tangent vectors are continuous. -/
theorem IsTangentForm.continuousOn (hb : IsTangentForm h ρ v b) :
    ContinuousOn b upperHalfPlaneSet := by
  obtain ⟨L, c, P, -, -, hP, hd⟩ := hb
  exact (continuousOn_dz isOpen_upperHalfPlaneSet (hP.contDiffOn.of_le (by norm_num))).1.congr
    fun z hz => (hd z hz).symm

/-- Forms of real combinations of tangent vectors. -/
theorem IsTangentForm.add_smul (hb : IsTangentForm h ρ v b) (hb' : IsTangentForm h ρ v' b')
    (r : ℝ) : IsTangentForm h ρ (v + r • v') fun z => b z + (r : ℂ) • b' z := by
  obtain ⟨L, c, P, hL, rfl, hP, hd⟩ := hb
  obtain ⟨L', c', P', hL', rfl, hP', hd'⟩ := hb'
  obtain rfl := hL.unique hL'
  refine ⟨L, c + r • c', fun z => P z + (r : ℂ) • P' z, hL, by simp, ?_, fun z hz => ?_⟩
  · have h1 := hP.add (hP'.const_smul r)
    refine ⟨h1.contDiffOn, fun x z hz => (h1.apply_moebius x z hz).trans ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, Complex.coe_smul]
    rfl
  · have h1 := (dz_add (hP.differentiableAt hz) ((hP'.const_smul r).differentiableAt hz)).1
    rw [(dz_const_smul _ (hP'.differentiableAt hz)).1, hd z hz, hd' z hz] at h1
    exact h1

include hι hpc hχ

/-- **The inner product with a holomorphic form depends on the tangent vector alone.** -/
theorem IsTangentForm.formInner_eq (hψ : IsAdjointDifferential h ρ ψ) (hb : IsTangentForm h ρ v b)
    (hb' : IsTangentForm h ρ v b') : formInner χ ψ b = formInner χ ψ b' := by
  have h1 := hb.sub hb'
  rw [sub_self] at h1
  obtain ⟨e, he, hbe⟩ := h1.exists_eq_dz
  have h2 := hχ.formInner_add_smul (differentiableOn_of_isAdjointDifferential hψ).continuousOn
    hb.continuousOn hb'.continuousOn (-1)
  have h3 : formInner χ ψ (fun z => b z + (-1 : ℂ) • b' z) = 0 := by
    rw [← formInner_dz hι hpc hχ hψ he]
    exact hχ.formInner_congr fun z hz => by
      rw [← hbe z hz, neg_one_smul, sub_eq_add_neg]
  rw [h3] at h2
  linear_combination -h2

variable (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)

include hg hh

/-- A tangent vector orthogonal to all holomorphic forms is zero. -/
theorem IsTangentForm.eq_zero_of_formInner (hb : IsTangentForm h ρ v b)
    (h0 : ∀ ψ, IsAdjointDifferential h ρ ψ → formInner χ ψ b = 0) : v = 0 := by
  obtain ⟨L, -, -, hL, -⟩ := id hb
  obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
  obtain ⟨f, hf, hfv, -, hf0⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
  exact hf0 v fun z hz => eq_zero_of_formInner_self hι hχ (hf v)
    ((IsTangentForm.formInner_eq hι hpc hχ (hf v) (hfv v) hb).trans (h0 _ (hf v))) hz

/-- **Every functional on the tangent space is the inner product with a holomorphic form.** -/
theorem exists_formInner_eq (hL : IsTangentMap ρ L)
    (ℓ : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℝ) :
    ∃ ψ, IsAdjointDifferential h ρ ψ ∧
      ∀ v b, IsTangentForm h ρ v b → ℓ v = (formInner χ ψ b).re := by
  obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
  obtain ⟨f, hf, hfv, -, hf0⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
  have h1 : ∀ v w w' (r : ℝ), (formInner χ (f v) (f (w + r • w'))).re =
      (formInner χ (f v) (f w)).re + r * (formInner χ (f v) (f w')).re := fun v w w' r => by
    rw [IsTangentForm.formInner_eq hι hpc hχ (hf v) (hfv _) ((hfv w).add_smul (hfv w') r),
      hχ.formInner_add_smul (hfv v).continuousOn (hfv w).continuousOn (hfv w').continuousOn, add_re,
      re_ofReal_mul]
  have h2 : ∀ v w, (formInner χ (f v) (f w)).re = (formInner χ (f w) (f v)).re := fun v w => by
    rw [← conj_formInner, conj_re]
  have h3 : ∀ v, (formInner χ (f v) (f 0)).re = 0 := fun v => by
    have := h1 v 0 0 1
    simp only [smul_zero, add_zero, one_mul] at this
    linarith
  let β : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ]
      Module.Dual ℝ (EuclideanSpace ℝ (Fin (moduliDim g n))) :=
    LinearMap.mk₂ ℝ (fun v w => (formInner χ (f v) (f w)).re)
      (fun v v' w => by simpa [h2 _ w] using h1 w v v' 1)
      (fun r v w => by simpa [h2 _ w, h3] using h1 w 0 v r)
      (fun v w w' => by simpa using h1 v w w' 1) (fun r v w => by simpa [h3] using h1 v 0 w r)
  have hβ : Function.Injective β := (injective_iff_map_eq_zero β).2 fun v hv => by
    have h4 : (formInner χ (f v) (f v)).re = 0 := DFunLike.congr_fun hv v
    refine hf0 v fun z hz => eq_zero_of_formInner_self hι hχ (hf v) (Complex.ext h4 ?_) hz
    exact conj_eq_iff_im.1 (conj_formInner _ _ _)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ)).symm).1 hβ ℓ
  exact ⟨f v, hf v, fun w b hb => by
    rw [← hv, IsTangentForm.formInner_eq hι hpc hχ (hf v) hb (hfv w)]
    rfl⟩

/-- **Every complex linear functional on the tangent space**, for the complex structure `J` of the
surface, is the inner product with a holomorphic form. -/
theorem exists_formInner_eq_of_complex (hL : IsTangentMap ρ L) {J}
    (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J)
    {ℓ : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ} (hℓ : ∀ v, ℓ (J v) = I * ℓ v) :
    ∃ ψ, IsAdjointDifferential h ρ ψ ∧ ∀ v b, IsTangentForm h ρ v b → ℓ v = formInner χ ψ b := by
  obtain ⟨ψ, hψ, e⟩ := exists_formInner_eq hι hpc hχ hg hh hL (reLm ∘ₗ ℓ)
  refine ⟨ψ, hψ, fun v b hb => Complex.ext (e v b hb) ?_⟩
  have h1 := e (J v) _ (hb.I_smul hg hh hJ)
  rw [formInner_smul, I_mul_re, LinearMap.comp_apply, hℓ] at h1
  exact neg_injective ((I_mul_re (ℓ v)).symm.trans h1)

end FurtherTheory.Faithful
