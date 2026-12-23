/-
Directions of Teichmüller space in which Hitchin's tensors are not zero.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.PairingFormula
import Canon.Lemmas.FurtherNotions.HitchinFormula.MarkingCurve
import Canon.Lemmas.FurtherNotions.HitchinFormula.Rotation

/-!
# Directions of Teichmüller space

The tensor of the variation of the complex structure of the moduli space in a direction of
Teichmüller space, at two twisted holomorphic forms, is the pairing of the velocity with the
quadratic differential that is the trace of their product.  For finitely many quadratic
differentials other than zero there is one direction in which all the pairings are not zero.

## Main results

* `FurtherNotions.HitchinOperator.exists_sum_variationPairing_eq`: the tensor in the direction of a
  quadratic differential.
* `FurtherNotions.HitchinOperator.exists_sum_variationPairing_ne_zero`: the direction.
-/

open Complex FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge MeasureTheory
open FurtherNotions.HitchinFormula QuantumRep.SUn Set Filter
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups Real

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- For finitely many quadratic differentials other than zero there is one that is orthogonal to
none of them. -/
theorem exists_forall_integral_ne_zero {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
    (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (s : Finset (quadraticDifferentials ι))
    (hs : ∀ p ∈ s, p ≠ 0) : ∃ q : quadraticDifferentials ι, ∀ p ∈ s,
      ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (p.1 z)) ≠ 0 := by
  have hi : ∀ p q : quadraticDifferentials ι,
      Integrable fun z => χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (p.1 z)) := fun p q =>
    integrable_cutoff hχ (((by fun_prop : Continuous fun z : ℂ =>
      2 * (z.im : ℂ) ^ 2).continuousOn.mul (continuousOn_quadraticDifferential q)).mul
        (continuous_conj.comp_continuousOn (continuousOn_quadraticDifferential p)))
  let L (p : quadraticDifferentials ι) : Module.Dual ℂ (quadraticDifferentials ι) :=
    { toFun := fun q => ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (p.1 z))
      map_add' := fun q q' => by
        rw [← integral_add (hi p q) (hi p q')]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp [mul_add, add_mul]
      map_smul' := fun a q => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp
        ring }
  obtain ⟨q, hq⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun p : s => L p)
    fun p => ⟨p, fun h0 => hs p p.2 (eq_zero_of_integral_eq_zero h hχ (by
      rw [show ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * p.1.1 z * conj (p.1.1 z)) = 0 from h0, zero_re]))⟩
  exact ⟨q, fun p hp => hq ⟨p, hp⟩⟩

variable {g n N : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) {χ : ℂ → ℝ}

/-- The vector that represents the real part of the covector of a twisted holomorphic form. -/
theorem isTangentForm_formVector {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hχ : IsCutoff (markingHom h) χ) {ρ : IrreducibleRep g n d}
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f)
    {mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hmu : letI := Q.charted; ∀ v e, IsTangentForm h ρ v e → mu v = formInner χ f e) :
    letI := Q.charted
    IsTangentForm h ρ (formVector Q ρ.toModuli (reCLM.comp mu)) fun z =>
      (-(π / (2 * ampleMultiple n d) : ℝ) * I) • f z := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) ρ
  obtain ⟨F, hF, hFv, -, -⟩ := IsTangentForm.exists_holomorphic hL hg hh
    (Q.complexStructureData _ hh _).2
  have hA : (ampleMultiple n d : ℝ) ≠ 0 :=
    (pos_of_mul_pos_right (ampleMultiple_pos Q) zero_le_two).ne'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = π / (2 * ampleMultiple n d) := ⟨_, rfl⟩
  rw [← hr]
  have ha := IsAdjointDifferential.const_smul hf (-r * I)
  obtain ⟨X, hX⟩ := IsTangentForm.exists_of_isAdjointDifferential hg hh hL ha
  have h1 : ∀ w, curvatureMap Q ρ.toModuli X w = (mu w).re := fun w => by
    have h2 : curvatureMap Q ρ.toModuli X w = 2 * π * Q.form ρ.toModuli X w := rfl
    rw [h2, form_eq_formInner hh hχ ha (hF w) hX (hFv w), ← conj_formInner, formInner_smul,
      map_mul, conj_formInner, ← hmu w _ (hFv w)]
    have h3 : (conj (-r * I) * mu w).im = r * (mu w).re := by simp
    rw [h3, hr]
    field_simp
  have h2 : formVector Q ρ.toModuli (reCLM.comp mu) = X :=
    sub_eq_zero.1 (eq_zero_of_curvatureMap Q ρ.toModuli _ fun w => by
      rw [map_sub, _root_.sub_apply, curvatureMap_formVector, h1]
      exact sub_self _)
  rwa [h2]

variable (C : TeichmullerCoordinates g N) (y : EuclideanSpace ℝ (Fin N))
  (hχ : IsCutoff (markingHom (C.lift y)) χ)

include hχ

/-- **The tensor in the direction of a quadratic differential** `q`, at the covectors of two twisted
holomorphic forms. -/
theorem exists_sum_variationPairing_eq (q : quadraticDifferentials (markingHom (C.lift y))) :
    ∃ v : Fin N → ℝ, ∀ (ρ : IrreducibleRep g n d) (f f' : ℂ → Matrix (Fin n) (Fin n) ℂ),
      IsAdjointDifferential (C.lift y) ρ f → IsAdjointDifferential (C.lift y) ρ f' →
      ∀ lam mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ,
      (letI := Q.charted; ∀ v e, IsTangentForm (C.lift y) ρ v e → lam v = formInner χ f e) →
      (letI := Q.charted; ∀ v e, IsTangentForm (C.lift y) ρ v e → mu v = formInner χ f' e) →
      ∑ i, (v i : ℂ) * variationPairing Q C y i ρ.toModuli lam mu = π / ampleMultiple n d *
        ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (f' z * f z).trace) := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hh := C.isTeichmullerPoint_lift y
  obtain ⟨b, hb, hb0, hbq⟩ := exists_markingCurve hg hh (η := eichlerCocycle q)
    (trace_eichlerCocycle q) (eichlerCocycle_mul q)
  have hy : C.coord (b 0) = y := (congrArg C.coord hb0).trans (C.coord_lift y)
  refine ⟨C.dcoord (b 0) (markingVelocity b 0), fun ρ f f' hf hf' lam mu hlam hmu => ?_⟩
  set r : ℝ := π / (2 * ampleMultiple n d) with hr
  have hX := isTangentForm_formVector Q hh hχ hf' hmu
  set X := formVector Q ρ.toModuli (reCLM.comp mu)
  have h1 := apply_complexStructureVariation (Q := Q) hb hb0 hχ
    (IsAdjointDifferential.const_smul hf' _) hf hX hlam
  rw [funext (complexStructureVariation_eq_sum (C := C) (fun h h' e => complexStructure_congr Q e)
    (differentiable_complexStructure_lift Q C) hb 0 ρ.toModuli), hy, map_sum] at h1
  have h2 : ∫ z, χ z • (beltramiVelocity b χ z * conj (((-r * I : ℂ) • f' z) * f z).trace) =
      r * I * ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (f' z * f z).trace) := by
    have h3 : ∀ μ : ℂ → ℂ, ∫ z, χ z • (μ z * conj (f' z * f z).trace) = ∫ z, χ z • (μ z *
        conj (upperHalfPlaneSet.indicator (fun z => (f' z * f z).trace) z)) := fun μ => by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ upperHalfPlaneSet
      · simp [indicator_of_mem hz]
      · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
    rw [h3, ← integral_beltramiVelocity_eq_of_cocycle hg hb hb0 hχ q hbq
      ⟨_, indicator_mem_quadraticDifferentials hg hh hf' hf⟩, ← h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp
    ring
  rw [h2] at h1
  have h3 : ∑ i, (C.dcoord (b 0) (markingVelocity b 0) i : ℂ) *
      variationPairing Q C y i ρ.toModuli lam mu = -(2 * I * (r * I *
        ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (f' z * f z).trace))) := by
    rw [← h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variationPairing, map_smul, real_smul, mul_neg]
  rw [h3, hr]
  push_cast
  linear_combination (-(π / ampleMultiple n d) * ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z *
    conj (f' z * f z).trace) : ℂ) * I_mul_I

/-- **A direction of Teichmüller space** in which the tensors are not zero at any two twisted
holomorphic forms whose product has as its trace one of finitely many quadratic differentials. -/
theorem exists_sum_variationPairing_ne_zero
    (s : Finset (quadraticDifferentials (markingHom (C.lift y)))) (hs : ∀ q ∈ s, q ≠ 0) :
    ∃ v : Fin N → ℝ, ∀ (ρ : IrreducibleRep g n d) (f f' : ℂ → Matrix (Fin n) (Fin n) ℂ),
      IsAdjointDifferential (C.lift y) ρ f → IsAdjointDifferential (C.lift y) ρ f' →
      ∀ lam mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ,
      (letI := Q.charted; ∀ v e, IsTangentForm (C.lift y) ρ v e → lam v = formInner χ f e) →
      (letI := Q.charted; ∀ v e, IsTangentForm (C.lift y) ρ v e → mu v = formInner χ f' e) →
      (∃ q ∈ s, ∃ a : ℂ, a ≠ 0 ∧ ∀ z ∈ upperHalfPlaneSet, (f' z * f z).trace = a * q.1 z) →
      ∑ i, (v i : ℂ) * variationPairing Q C y i ρ.toModuli lam mu ≠ 0 := by
  have hp := isProperCocompact_markingHom Q.two_le_genus (C.isTeichmullerPoint_lift y)
  obtain ⟨q, hq⟩ := exists_forall_integral_ne_zero hp hχ s hs
  obtain ⟨v, hv⟩ := exists_sum_variationPairing_eq Q C y hχ q
  refine ⟨v, fun ρ f f' hf hf' lam mu hlam hmu ⟨p, hps, a, ha, hpa⟩ => ?_⟩
  have hA : (ampleMultiple n d : ℂ) ≠ 0 := by
    have := (pos_of_mul_pos_right (ampleMultiple_pos Q) zero_le_two).ne'
    exact_mod_cast this
  rw [hv ρ f f' hf hf' lam mu hlam hmu]
  refine mul_ne_zero (div_ne_zero (by simp [Real.pi_ne_zero]) hA) ?_
  have h1 : ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (f' z * f z).trace) =
      conj a * ∫ z, χ z • (2 * (z.im : ℂ) ^ 2 * q.1 z * conj (p.1 z)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [hpa z hz, map_mul, real_smul]
      ring
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  rw [h1]
  exact mul_ne_zero ((map_ne_zero _).2 ha) (hq p hps)

end FurtherNotions.HitchinOperator

end
