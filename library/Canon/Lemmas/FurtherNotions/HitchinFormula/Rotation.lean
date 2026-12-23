/-
The turned tangent vector of Teichmüller space turns the derivative of the complex structures.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.FormInner
import Canon.Lemmas.FurtherNotions.HitchinFormula.EichlerVelocity

/-!
# Turned variations of the complex structures

The derivative of the complex structures of the moduli space along a path in Teichmüller space
depends only on the pairing of the velocity of the path with the quadratic differentials.  When this
pairing is multiplied by `√-1`, the derivative is turned by the complex structure.

## Main results

* `FurtherNotions.HitchinFormula.apply_complexStructureVariation`: the derivative as a pairing.
* `FurtherNotions.HitchinFormula.isRotatedVariation_of_integral`: turned variations.
-/

open Complex MeasureTheory Set Filter FlatConnection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ : IrreducibleRep g n d} {f b : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The trace of the product of two twisted holomorphic forms is a quadratic differential. -/
theorem indicator_mem_quadraticDifferentials (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hf : IsAdjointDifferential h ρ f) (hb : IsAdjointDifferential h ρ b) :
    upperHalfPlaneSet.indicator (fun z => (f z * b z).trace) ∈
      quadraticDifferentials (markingHom h) := by
  refine ⟨?_, fun γ z hz => ?_, fun z hz => indicator_of_notMem hz _⟩
  · refine DifferentiableOn.congr ?_ fun z hz => indicator_of_mem hz _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
      (hf.1 i j).mul (hb.1 j i)
  rw [indicator_of_mem (moebius_mem _ hz), indicator_of_mem hz]
  have key := apply_moebius_of_generators (ι := markingHom h) (W := fun z => (f z * b z).trace) (-2)
    (fun x z hz => ?_) γ z hz
  · rw [key, deriv_moebius_eq _ hz]
    simp [zpow_neg, ← pow_mul]
  have hR := mul_eq_one_comm.1 (ρ.holonomy_mul_star (FreeGroup.of x))
  have h1 : ∀ {f}, IsAdjointDifferential h ρ f → f (moebius (markedGenerator h x) z) =
      (deriv (moebius (markedGenerator h x)) z)⁻¹ •
        (ρ.holonomy (FreeGroup.of x) * f z * star (ρ.holonomy (FreeGroup.of x))) := fun {f} hf => by
    have h0 := automorphyFactor_ne_zero (markedGenerator h x) hz
    rw [← hf.2.2 x ⟨z, hz⟩, deriv_moebius_eq _ hz, ← moebius_coe, inv_inv, smul_smul]
    simp [h0]
  have h2 : ∀ R A B S : Matrix (Fin n) (Fin n) ℂ, S * R = 1 →
      (R * A * S * (R * B * S)).trace = (A * B).trace := fun R A B S h => by
    rw [mul_assoc (R * A), ← mul_assoc S, ← mul_assoc S, h, one_mul, mul_assoc R,
      Matrix.trace_mul_comm, mul_assoc A, mul_assoc B, h, mul_one]
  rw [markingHom_of hg hh, h1 hf, h1 hb, smul_mul_smul_comm, Matrix.trace_smul, h2 _ _ _ _ hR,
    smul_eq_mul, zpow_neg, ← mul_inv, ← pow_two]
  rfl

variable {Q : QuantumModuli g n d} {c c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- The derivative of the complex structures along a path in Teichmüller space, paired with a
twisted holomorphic form. -/
theorem apply_complexStructureVariation (hc : IsSmoothMarkingCurve c) (h0 : c 0 = h)
    (hχ : IsCutoff (markingHom h) χ) (hf : IsAdjointDifferential h ρ f)
    (hb : IsAdjointDifferential h ρ b) {X : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : letI := Q.charted; IsTangentForm h ρ X f)
    {β : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hβ : letI := Q.charted; ∀ v e, IsTangentForm h ρ v e → β v = formInner χ b e) :
    β (Q.complexStructureVariation c hc 0 ρ.toModuli X) =
      2 * I * ∫ z, χ z • (beltramiVelocity c χ z * conj (f z * b z).trace) := by
  subst h0
  let := Q.charted
  have := Q.isManifold
  have h1 := IsTangentForm.hasDerivAt_rotation Q.two_le_genus hc hχ
    (fun t => (Q.complexStructureData (c t) (hc.1 t) ρ.toModuli).2) hb hβ hf hX
  have h2 := β.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((contDiff_complexStructure
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 ρ.toModuli X).differentiable
      (by simp) 0).hasDerivAt
  refine (h2.unique h1).trans (congrArg (2 * I * ·) ?_)
  rw [formInner_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h4 : conj (f z * b z).trace = (star (b z) * star (f z)).trace := by
    rw [← star_mul]
    exact (Matrix.trace_conjTranspose _).symm
  simp only [map_smul, inner_smul_right, inner_toVec, h4]

/-- **Turned variations**: when the velocity of a second path pairs with the quadratic differentials
as `√-1` times that of the first one does, the derivative of the complex structures along it is that
along the first one, turned by the complex structure. -/
theorem isRotatedVariation_of_integral (Q : QuantumModuli g n d) (hc : IsSmoothMarkingCurve c)
    (hc' : IsSmoothMarkingCurve c') (h0 : c' 0 = c 0) (hχ : IsCutoff (markingHom (c 0)) χ)
    (H : ∀ p : quadraticDifferentials (markingHom (c 0)),
      ∫ z, χ z • (beltramiVelocity c' χ z * conj (p.1 z)) =
        I * ∫ z, χ z • (beltramiVelocity c χ z * conj (p.1 z))) (m : irreducibleModuli g n d) :
    IsRotatedVariation (Q.complexStructure (c 0) (hc.1 0) m) (Q.complexStructureVariation c hc 0 m)
      (Q.complexStructureVariation c' hc' 0 m) := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  intro X
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) ρ
  have hJ := (Q.complexStructureData _ (hc.1 0) ρ.toModuli).2
  obtain ⟨F, hF, hFv, -, -⟩ := IsTangentForm.exists_holomorphic hL hg (hc.1 0) hJ
  refine sub_eq_zero.1 (eq_zero_of_curvatureMap Q ρ.toModuli _ fun w => ?_)
  obtain ⟨β, hβJ, hβ⟩ := exists_higgsCovector hg (hc.1 0) hL hJ (hF w)
  have h1 : ∀ μ : ℂ → ℂ, ∫ z, χ z • (μ z * conj (F X z * F w z).trace) = ∫ z, χ z • (μ z *
      conj (upperHalfPlaneSet.indicator (fun z => (F X z * F w z).trace) z)) := fun μ => by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp [indicator_of_mem hz]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  set D := Q.complexStructureVariation c' hc' 0 ρ.toModuli X -
    Q.complexStructure (c 0) (hc.1 0) ρ.toModuli (Q.complexStructureVariation c hc 0 ρ.toModuli X)
  have h2 : β D = 0 := by
    rw [map_sub, apply_complexStructureVariation hc' h0 hχ (hF X) (hF w) (hFv X) (hβ χ hχ)]
    refine sub_eq_zero.2 (Eq.trans ?_ (hβJ _).symm)
    rw [apply_complexStructureVariation hc rfl hχ (hF X) (hF w) (hFv X) (hβ χ hχ), h1, h1,
      H ⟨_, indicator_mem_quadraticDifferentials hg (hc.1 0) (hF X) (hF w)⟩, mul_left_comm]
  have h3 : Q.form ρ.toModuli D w = 0 := by
    rw [form_swap, form_eq_formInner (hc.1 0) hχ (hF w) (hF D) (hFv w) (hFv D),
      ← hβ χ hχ _ _ (hFv D), h2, zero_im, mul_zero, neg_zero]
  exact (congrArg (2 * Real.pi * ·) h3).trans (mul_zero _)

end FurtherNotions.HitchinFormula
