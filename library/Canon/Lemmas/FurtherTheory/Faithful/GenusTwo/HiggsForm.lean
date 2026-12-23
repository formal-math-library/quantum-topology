/-
One-forms on the irreducible locus from twisted holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentPairing

/-!
# One-forms of twisted holomorphic forms

Over a marked surface a twisted holomorphic form `b dz` at an irreducible representation is a
cotangent vector of the irreducible locus at its class.  A field of such forms that is compatible
with conjugation is a one-form on the locus, complex linear for the complex structure of the
surface.

## Main definitions

* `FurtherTheory.Faithful.IsHiggsField`: fields of twisted holomorphic forms.
* `FurtherTheory.Faithful.higgsPairing`: the pairing of a form with a variation.

## Main results

* `FurtherTheory.Faithful.exists_higgsCovector`: the cotangent vector of a form.
* `FurtherTheory.Faithful.exists_higgsForm`: the one-form of a field.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge MeasureTheory Set Filter
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {ι : RelatorGroup g →* SL(2, ℝ)} {χ χ' : ℂ → ℝ} {b f p : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The inner product as the integral of a density. -/
theorem formInner_eq_integral (χ : ℂ → ℝ) (b f : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    formInner χ b f = ∫ z, χ z • inner ℂ (toVec (b z)) (toVec (f z)) :=
  integral_congr_ae (Eventually.of_forall fun z => by
    simp only [← Complex.coe_smul, inner_smul_right, smul_eq_mul])

/-- The inner product of twisted holomorphic forms does not depend on the cut-off. -/
theorem formInner_congr_cutoff (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hpc : IsProperCocompact ι) (hχ : IsCutoff ι χ) (hχ' : IsCutoff ι χ')
    (hb : IsAdjointDifferential h ρ b) (hf : IsAdjointDifferential h ρ f) :
    formInner χ b f = formInner χ' b f := by
  have hc : ∀ {f}, IsAdjointDifferential h ρ f →
      ContinuousOn (fun z => toVec (f z)) upperHalfPlaneSet := fun hf =>
    (toVecCLM n).continuous.comp_continuousOn
      (differentiableOn_of_isAdjointDifferential hf).continuousOn
  rw [formInner_eq_integral, formInner_eq_integral]
  refine integral_cutoff_congr hpc hχ hχ' ((hc hb).inner (hc hf)) fun γ z hz => ?_
  rw [← (adjointRep ρ γ).inner_map_map (toVec (b z)), ← toVec_smul_moebius hι hb γ z hz,
    ← toVec_smul_moebius hι hf γ z hz, inner_smul_left, inner_smul_right, ← mul_assoc, conj_mul',
    Complex.real_smul, ofReal_pow]

/-- Conjugation does not change the inner product. -/
theorem formInner_conj (k : Matrix.specialUnitaryGroup (Fin n) ℂ) (χ : ℂ → ℝ)
    (b f : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    formInner χ (fun z => k.1 * b z * star k.1) (fun z => k.1 * f z * star k.1) =
      formInner χ b f := by
  simp only [formInner_eq_integral, ← adjointIso_toVec, LinearIsometryEquiv.inner_map_map]

/-- The pairing of a one-form `b dz` with `∂̄p`, integrated over the surface. -/
def higgsPairing (χ : ℂ → ℝ) (b p : ℂ → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ z, χ z • (b z * dzbar p z).trace

/-- The pairing with a variation as an inner product. -/
theorem conj_higgsPairing (hχ : IsCutoff ι χ)
    (hp : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ p z) :
    conj (higgsPairing χ b p) = -(π : ℂ)⁻¹ * formInner χ b (dz fun z => -star (p z)) := by
  rw [higgsPairing, map_mul, map_inv₀, conj_ofReal, ← integral_conj, formInner_eq_integral, neg_mul,
    ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · have h1 := (dz_eq_of_hasFDerivAt (a := -star (dzbar p z)) (b := -star (dz p z))
      ((-(starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).toContinuousLinearMap).hasFDerivAt.comp z
        (hp z hz).hasFDerivAt) fun v => by
          simp [fderiv_apply_eq_dz, star_smul, add_comm]).1
    have h2 : dz (fun z => -star (p z)) z = -star (dzbar p z) := h1
    simp only [h2, ← Complex.coe_smul, smul_eq_mul, map_mul, conj_ofReal]
    rw [map_neg, inner_neg_right, inner_toVec, mul_neg, neg_neg, ← StarMul.star_mul,
      Matrix.trace_mul_comm]
    exact congrArg _ (Matrix.trace_conjTranspose _).symm
  · have h0 : χ z = 0 := by_contra fun hn => hz (hχ.tsupport_subset (subset_tsupport _ hn))
    simp [h0]

/-- A field of twisted holomorphic forms `b ρ`, for the representations with classes in `O`, that is
compatible with conjugation. -/
structure IsHiggsField (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (O : Set (irreducibleModuli g n d)) (b : IrreducibleRep g n d → ℂ → Matrix (Fin n) (Fin n) ℂ) :
    Prop where
  isAdjointDifferential : ∀ ρ : IrreducibleRep g n d, ρ.toModuli ∈ O →
    IsAdjointDifferential h ρ (b ρ)
  conj_eq : ∀ (ρ ρ' : IrreducibleRep g n d) (k : Matrix.specialUnitaryGroup (Fin n) ℂ),
    ρ.toModuli ∈ O → (∀ w, ρ'.holonomy w = k.1 * ρ.holonomy w * star k.1) →
    ∀ z ∈ upperHalfPlaneSet, b ρ' z = k.1 * b ρ z * star k.1

section

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- **The cotangent vector of a twisted holomorphic form.** -/
theorem exists_higgsCovector (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L) {J}
    (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J) (hb : IsAdjointDifferential h ρ b) :
    ∃ β : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ, (∀ v, β (J v) = I * β v) ∧
      ∀ χ, IsCutoff (markingHom h) χ → ∀ v f, IsTangentForm h ρ v f → β v = formInner χ b f := by
  have hι := markingHom_of hg hh
  have hpc := isProperCocompact_markingHom hg hh
  obtain ⟨χ₀, hχ₀⟩ := exists_isCutoff hpc
  obtain ⟨f, hf, hfv, hfJ, -⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
  have h1 : ∀ v w (r : ℝ), formInner χ₀ b (f (v + r • w)) =
      formInner χ₀ b (f v) + r * formInner χ₀ b (f w) := fun v w r => by
    rw [IsTangentForm.formInner_eq hι hpc hχ₀ hb (hfv _) ((hfv v).add_smul (hfv w) r),
      hχ₀.formInner_add_smul (differentiableOn_of_isAdjointDifferential hb).continuousOn
        (hfv v).continuousOn (hfv w).continuousOn]
  have h2 : formInner χ₀ b (f 0) = 0 := by simpa using h1 0 0 1
  let β : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ :=
    { toFun := fun v => formInner χ₀ b (f v)
      map_add' := fun v w => by simpa using h1 v w 1
      map_smul' := fun r v => by simpa [h2] using h1 0 v r }
  refine ⟨β.toContinuousLinearMap, fun v => ?_, fun χ hχ v e he => ?_⟩
  · exact (hχ₀.formInner_congr (hfJ v)).trans (formInner_smul χ₀ b (f v) I)
  · exact (formInner_congr_cutoff hι hpc hχ₀ hχ hb (hf v)).trans
      (IsTangentForm.formInner_eq hι hpc hχ hb (hfv v) he)

end

/-- **The one-form of a field of twisted holomorphic forms.** -/
theorem exists_higgsForm (Q : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) {O : Set (irreducibleModuli g n d)}
    {b : IrreducibleRep g n d → ℂ → Matrix (Fin n) (Fin n) ℂ} (hb : IsHiggsField h O b) :
    ∃ β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ,
      (∀ m ∈ O, ∀ X, β m (Q.complexStructure h hh m X) = I * β m X) ∧
      ∀ (γ : ℝ → IrreducibleRep g n d) (χ : ℂ → ℝ) (p : ℂ → Matrix (Fin n) (Fin n) ℂ)
        (ι : RelatorGroup g →* SL(2, ℝ)), IsSmoothRepCurve γ → (γ 0).toModuli ∈ O →
        (∀ x, ι (PresentedGroup.of x) = markedGenerator h x) → IsCutoff ι χ →
        IsAffineSection h (γ 0) (fun x => velocity γ (FreeGroup.of x)) p →
        letI := Q.charted
        β (γ 0).toModuli (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) = conj (higgsPairing χ (b (γ 0)) p) := by
  let := Q.charted
  let := Q.isManifold
  have hg := Q.two_le_genus
  have hT := fun ρ : IrreducibleRep g n d =>
    IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) ρ
  have key : ∀ m ∈ O, ∃ β : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ,
      (∀ X, β (Q.complexStructure h hh m X) = I * β X) ∧
      ∀ ρ : IrreducibleRep g n d, ρ.toModuli = m → ∀ χ, IsCutoff (markingHom h) χ → ∀ v f,
        IsTangentForm h ρ v f → β v = -(π : ℂ)⁻¹ * formInner χ (b ρ) f := fun m hm => by
    obtain ⟨ρ₀, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
    obtain ⟨L, hL⟩ := hT ρ₀
    obtain ⟨β, hJ, hβ⟩ := exists_higgsCovector hg hh hL (Q.complexStructureData h hh _).2
      (hb.isAdjointDifferential ρ₀ hm)
    refine ⟨-(π : ℂ)⁻¹ • β, fun X => ?_, fun ρ hρ χ hχ v f hf => ?_⟩
    · have := hJ X
      change -(π : ℂ)⁻¹ * β _ = I * (-(π : ℂ)⁻¹ * β X)
      rw [mul_left_comm, ← this]
      rfl
    · obtain ⟨k, rfl⟩ := toModuli_eq_iff.1 hρ
      change -(π : ℂ)⁻¹ * β v = _
      rw [hβ χ hχ v _ (hf.conjugate k hL), ← formInner_conj k χ (b ρ), ← conj_formInner,
        hχ.formInner_congr (hb.conj_eq ρ _ k (hρ ▸ hm) (holonomy_conjugate k ρ)), conj_formInner]
  choose! β hJ hβ using key
  refine ⟨β, hJ, fun γ χ p ι hγ hm hι hχ hp => ?_⟩
  obtain ⟨L, hL⟩ := hT (γ 0)
  obtain rfl : ι = markingHom h := PresentedGroup.ext fun x => by rw [markingHom_of hg hh, hι]
  rw [conj_higgsPairing hχ fun z => hp.differentiableAt]
  refine hβ _ hm (γ 0) rfl χ hχ _ _ ⟨L, hγ.velocityCocycle rfl, fun z => -star (p z), hL,
    (hL.mfderiv_eq γ hγ rfl).symm, ⟨?_, fun x z hz => ?_⟩, fun _ _ => rfl⟩
  · exact ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff.comp_contDiffOn hp.contDiffOn).neg
  · have h1 : star (velocity γ (FreeGroup.of x)) = -velocity γ (FreeGroup.of x) :=
      ((hγ.velocityCocycle rfl).2.1 (FreeGroup.of x)).1
    rw [hp.apply_moebius x z hz, star_add, h1, star_mul, star_mul, star_star, neg_add, neg_neg,
      mul_neg, neg_mul, mul_assoc]
    rfl

end FurtherTheory.Faithful
