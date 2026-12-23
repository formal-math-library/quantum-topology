/-
The lower bound for the adjoint of the linearised equation at products with cut-offs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.NearOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Regularity

/-!
# Dual bounds and cut-offs

If the adjoint of the linearised equation is bounded below on a set, then this bound can be used for
products with functions that commute with the perturbation, up to the differential of the function.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.HasDualBound.eLpNorm_smul_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A a : M → FormSpace} {ψ : M → ℝ} {x : M}

/-- The adjoint of the symbol at the differential of a function. -/
private def adjointSymbol (T : MetricFrame I M 4) (ψ : M → ℝ) (η : M → FormSpace) (x : M) :
    FormSpace :=
  ∑ i, frameDeriv T.frame i ψ x • ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i) (η x)

variable {η q : M → FormSpace}

omit [FiniteDimensional ℝ E] in
private theorem inner_adjointSymbol (p : FormSpace) :
    ⟪p, adjointSymbol T ψ η x⟫ =
      ⟪∑ i, frameDeriv T.frame i ψ x • valueSymbol ℍ[ℝ] i p, η x⟫ := by
  simp [adjointSymbol, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]

omit [FiniteDimensional ℝ E] in
private theorem norm_adjointSymbol_le {D : ℝ≥0}
    (hD : ∀ x, ∑ i, frameDeriv T.frame i ψ x ^ 2 ≤ D ^ 2) :
    ‖adjointSymbol T ψ η x‖ ≤ D * ‖(tsupport ψ).indicator η x‖ := by
  by_cases hx : x ∈ tsupport ψ
  · have h1 := (isDiracSymbol_valueSymbol (V := ℍ[ℝ])).adjoint.norm_sum_smul
      (WithLp.toLp 2 fun i => frameDeriv T.frame i ψ x) (η x)
    simp only [neg_apply, smul_neg, Finset.sum_neg_distrib, norm_neg] at h1
    rw [indicator_of_mem hx]
    refine h1.trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (sq_le_sq₀ (norm_nonneg _) D.coe_nonneg).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    simpa using hD x
  · rw [indicator_of_notMem hx, adjointSymbol, Finset.sum_eq_zero fun i _ => by
      rw [frameDeriv_eq_zero_of_notMem_tsupport _ _ hx, zero_smul]]
    simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {P : Perturbation F} {U : Set M} {c : ℝ≥0}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The linearised equation at a smooth form is smooth. -/
theorem Perturbation.isSmooth_deformation_add_deriv (hA : F.IsConnection A)
    (ha : F.IsConnection a) :
    F.values.IsSmooth fun x => F.deformation A a x + P.deriv A a x :=
  (MetricBundle.isSmooth_iff.2 fun x => QuaternionBundle.isSmoothAt_deformation
    (hA.1.isSmoothAt x) (ha.1.isSmoothAt x)).add (P.isSmooth_deriv hA ha)

omit [BoundarylessManifold I M] in
/-- The value of the adjoint can be taken with compact support. -/
private theorem Perturbation.exists_hasCompactSupport (hA : F.IsConnection A)
    (hηc : HasCompactSupport η) (hηq : ∀ a, F.IsConnection a → HasCompactSupport a →
      ∫ x, ⟪F.deformation A a x + P.deriv A a x, η x⟫ ∂T.volume = ∫ x, ⟪a x, q x⟫ ∂T.volume) :
    ∃ χ : M → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      ∀ a, F.IsConnection a → HasCompactSupport a →
        ∫ x, ⟪F.deformation A a x + P.deriv A a x, η x⟫ ∂T.volume =
          ∫ x, ⟪a x, χ x • q x⟫ ∂T.volume := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hPL⟩ := P.exists_isCompact hηc.isCompact
  obtain ⟨L', hL', hLL'⟩ := exists_compact_superset (hL.union hηc)
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (hL.union hηc).isClosed hLL'
  refine ⟨χ, χ.contMDiff.continuous, .intro hL' hχ0, hχ, fun a ha hac => ?_⟩
  have h1 (x) (hx : x ∈ L ∪ tsupport η) : (χ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
    hχ1.filter_mono (nhds_le_nhdsSet hx)
  have h2 : F.IsConnection fun x => χ x • a x := ha.smul χ.contMDiff
  have h3 : HasCompactSupport fun x => χ x • a x := .intro hac fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) ((hηq _ h2 h3).trans
    (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · by_cases hx : x ∈ tsupport η
    · have h4 : a =ᶠ[𝓝 x] fun x => χ x • a x := (h1 x (.inr hx)).mono fun y hy => by
        simp only [hy, one_smul]
      have h5 : F.deformation A a x = F.deformation A (fun x => χ x • a x) x := by
        simp only [QuaternionBundle.deformation_eq, (h1 x (.inr hx)).self_of_nhds, one_smul,
          MetricBundle.deriv_congr_of_eventuallyEq h4]
      have h6 : P.deriv A a x = P.deriv A (fun x => χ x • a x) x :=
        deriv_congr hPL hA ha h2 (fun y hy => by
          simp only [(h1 y (.inl hy)).self_of_nhds, one_smul]) hx
      simp only [h5, h6]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · simp only [real_inner_smul_left, real_inner_smul_right]

/-- A lower bound for the adjoint of the linearised equation at the product with a function which
commutes with the perturbation. -/
theorem Perturbation.HasDualBound.eLpNorm_smul_le (h : P.HasDualBound A U c) (hA : F.IsConnection A)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {D : ℝ≥0}
    (hD : ∀ x, ∑ i, frameDeriv T.frame i ψ x ^ 2 ≤ D ^ 2)
    (hP : ∀ a, F.IsConnection a → HasCompactSupport a →
      P.deriv A (fun x => ψ x • a x) = fun x => ψ x • P.deriv A a x)
    {η q : M → FormSpace} (hη : F.values.IsSmooth η) (hη0 : ∀ x i, (η x i).re = 0)
    (hηc : HasCompactSupport η) (hU : tsupport (fun x => ψ x • η x) ⊆ U) (hq : MemLp q 2 T.volume)
    (hηq : ∀ a, F.IsConnection a → HasCompactSupport a →
      ∫ x, ⟪F.deformation A a x + P.deriv A a x, η x⟫ ∂T.volume = ∫ x, ⟪a x, q x⟫ ∂T.volume) :
    eLpNorm (fun x => ψ x • η x) 2 T.volume ≤
      c * (eLpNorm (fun x => ψ x • q x) 2 T.volume +
        D * eLpNorm ((tsupport ψ).indicator η) 2 T.volume) := by
  obtain ⟨χ, hχ, hχc, hχ1, hχq⟩ := exists_hasCompactSupport hA hηc hηq
  have h0 (i) : StronglyMeasurable (frameDeriv T.frame i ψ) :=
    funext (MetricBundle.deriv_trivial (T := T) i ψ) ▸
      (MetricBundle.isSmooth_trivial.2 hψ).stronglyMeasurable_deriv i
  have h1 : MemLp (adjointSymbol T ψ η) 2 T.volume :=
    ((hη.memLp 2 hηc).indicator (isClosed_tsupport ψ).measurableSet).of_le_mul
      (Finset.stronglyMeasurable_fun_sum _ fun i _ => (h0 i).smul
        ((ContinuousLinearMap.continuous _).comp_stronglyMeasurable
          hη.stronglyMeasurable)).aestronglyMeasurable
      (ae_of_all _ fun _ => norm_adjointSymbol_le hD)
  have h2 : MemLp (fun x => ψ x • χ x • q x) 2 T.volume := by
    simp_rw [← smul_assoc]
    exact memLp_smul (hψ.continuous.mul hχ) hχc.mul_left ENNReal.ofNat_ne_top fun K _ =>
      hq.restrict K
  have h3 : HasCompactSupport fun x => ψ x • η x := .intro hηc fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  refine (h _ (fun x => ψ x • χ x • q x - adjointSymbol T ψ η x) (hη.smul hψ) (fun x i => ?_)
    h3 hU (h2.sub h1) fun a ha hac => ?_).trans (mul_le_mul_right ((eLpNorm_sub_le h2.1
      h1.1 one_le_two).trans (add_le_add (eLpNorm_mono fun x => ?_) ?_)) _)
  · simp [hη0]
  · have hb : F.IsConnection fun x => ψ x • a x := ha.smul hψ
    have hbc : HasCompactSupport fun x => ψ x • a x := .intro hac fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
    have h5 : Integrable (fun x => ⟪F.deformation A (fun x => ψ x • a x) x +
        P.deriv A (fun x => ψ x • a x) x, η x⟫) T.volume :=
      ((P.isSmooth_deformation_add_deriv hA hb).contMDiff_inner
        hη).continuous.integrable_of_hasCompactSupport (hηc.mono fun x hx h => hx (by simp [h]))
    have h6 := integrable_inner_of_memLp (ha.1.memLp 2 hac) h1
    have h7 := integrable_inner_of_memLp (ha.1.memLp 2 hac) h2
    have h8 : ∫ x, ⟪a x, ψ x • χ x • q x⟫ ∂T.volume = ∫ x, ⟪ψ x • a x, χ x • q x⟫ ∂T.volume := by
      simp only [real_inner_smul_left, real_inner_smul_right, mul_left_comm]
    simp only [inner_sub_right]
    rw [integral_sub h7 h6, h8, ← hχq _ hb hbc, ← integral_sub h5 h6]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hP a ha hac, inner_adjointSymbol, ← inner_sub_left,
      QuaternionBundle.deformation_smul A hψ (ha.1.isDiffAt x), real_inner_smul_right]
    rw [← real_inner_smul_left]
    congr 1
    module
  · simp only [norm_smul, Real.norm_of_nonneg (hχ1 x).1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x).2)
      (norm_nonneg _)
  · exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun _ =>
      norm_adjointSymbol_le hD) 2

end FurtherProofs.InstantonKnot
