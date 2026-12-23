/-
The product with a function and a one-form on the smooth pairs over a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.FieldTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndFieldExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairProduct

/-!
# Isometries of the smooth pairs

A function and a one-form on a closed three-manifold whose squares add up to one give an isometry of
the smooth pairs of a section and a one-form with imaginary values.  It commutes with gauge
transformations and, up to terms of order zero, with the extended Hessians.

## Main results

* `FurtherProofs.InstantonKnot.norm_smul_add_pairProduct`: the isometry of the fibres.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_pairIsometry`: the isometry.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold MeasureTheory
open FurtherProofs.InstantonKnot.MetricBundle (trivial)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

section Fibre

variable (w : PiLp 2 fun _ : Fin 3 => ℝ)

/-- The square of the product with a one-form. -/
private theorem pairProduct_comp_self (p : pairsIn imaginary (valuesIn 3 imaginary)) :
    pairProduct w (pairProduct w p) = -(‖w‖ ^ 2 • p) := by
  obtain ⟨a, rfl⟩ := imaginaryPair.surjective p
  have h1 : ‖fieldForm w‖ = ‖w‖ := norm_headForm w
  rw [pairProduct_imaginaryPair, pairProduct_imaginaryPair,
    imaginaryProduct_imaginaryProduct (w := fieldForm w) rfl, map_neg, map_smul, h1]

/-- The product with a one-form has real coefficients. -/
private theorem consForm_pairProduct (p : pairsIn imaginary (valuesIn 3 imaginary)) (i : Fin 4) :
    consForm 3 ℍ[ℝ] (pairProduct w p).1 i =
      ∑ k, productMatrix (fieldForm w) i k • consForm 3 ℍ[ℝ] p.1 k := by
  obtain ⟨a, rfl⟩ := imaginaryPair.surjective p
  have h1 (a : ImaginaryForm 4) : consForm 3 ℍ[ℝ] (imaginaryPair a).1 = toForm a :=
    (consForm 3 ℍ[ℝ]).apply_symm_apply _
  rw [pairProduct_imaginaryPair, h1, h1, toForm_imaginaryProduct, formProduct_apply]

theorem pairProduct_neg (p : pairsIn imaginary (valuesIn 3 imaginary)) :
    pairProduct (-w) p = -pairProduct w p := by
  obtain ⟨a, rfl⟩ := imaginaryPair.surjective p
  have h1 : fieldForm (-w) = -fieldForm w := map_neg (headForm 3 ℝ) w
  rw [pairProduct_imaginaryPair, pairProduct_imaginaryPair, h1, map_neg, LinearMap.neg_apply,
    map_neg]

/-- The product with a number and a one-form. -/
private def pairSum (c : ℝ) :
    pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ] pairsIn imaginary (valuesIn 3 imaginary) :=
  c • .id + pairProduct w

private theorem pairSum_neg {c : ℝ} (h : c ^ 2 + ‖w‖ ^ 2 = 1)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) : pairSum w c (pairSum (-w) c p) = p := by
  change c • (c • p + pairProduct (-w) p) + pairProduct w (c • p + pairProduct (-w) p) = p
  rw [pairProduct_neg, map_add, map_neg, map_smul, pairProduct_comp_self, neg_neg]
  nth_rw 5 [← one_smul ℝ p]
  rw [← h]
  module

/-- The product with a number and a one-form whose squares add up to one is an isometry. -/
theorem norm_smul_add_pairProduct {c : ℝ} (h : c ^ 2 + ‖w‖ ^ 2 = 1)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) : ‖c • p + pairProduct w p‖ = ‖p‖ := by
  have h1 : ⟪p, pairProduct w p⟫ = 0 := by
    have h2 := inner_pairProduct w p p
    rw [real_inner_comm] at h2
    linarith
  have h3 : ‖pairProduct w p‖ ^ 2 = ‖w‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_pairProduct, pairProduct_comp_self, inner_neg_right,
      neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_add_sq_real, real_inner_smul_left, h1, norm_smul, mul_pow, h3, Real.norm_eq_abs, sq_abs,
    mul_zero, mul_zero, add_zero, ← add_mul, h, one_mul]

end Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {f : N → ℝ} {v : N → PiLp 2 fun _ : Fin 3 => ℝ}

namespace QuaternionBundle

variable (F : QuaternionBundle T)

/-- The product with a function and a one-form on the smooth pairs. -/
private def pairField (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hv : (trivial T ℝ).forms.IsSmooth v) :
    Module.End ℝ (SmoothSection F.imaginaryPairs) where
  toFun p := .mk F.imaginaryPairs (fun y => pairSum (v y) (f y) (p y)) (by
    have h1 := F.isParallel_imaginaryPair.symm.isSmooth p.isSmooth.comp_snd
    have h2 := F.cylinder.isParallelPairing_imaginaryProduct.isSmooth
      (isBounded_fieldForm hv).isSmooth h1
    exact (p.isSmooth.smul hf).add ((F.isParallel_imaginaryPair.isSmooth h2).slice 0))
  map_add' p q := DFunLike.ext _ _ fun y => map_add (pairSum (v y) (f y)) (p y) (q y)
  map_smul' c p := DFunLike.ext _ _ fun y => map_smul (pairSum (v y) (f y)) c (p y)

/-- **The product with a function and a one-form** whose squares add up to one is an isometry of the
smooth pairs.  It commutes with gauge transformations and, up to terms of order zero, with the
extended Hessians. -/
theorem exists_pairIsometry (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hv : (trivial T ℝ).forms.IsSmooth v)
    (hfv : ∀ y, f y ^ 2 + ‖v y‖ ^ 2 = 1) :
    ∃ V : SmoothSection F.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection F.imaginaryPairs,
      (∀ p y, V p y = f y • p y + pairProduct (v y) (p y)) ∧
      (∀ {u : N → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) (p), V (conjPair hu p) = conjPair hu (V p)) ∧
      ∀ {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.forms.IsSmooth A), ∃ C : ℝ, ∀ p,
        ‖F.hessian hA (V p) - V (F.hessian hA p)‖ ≤ C * ‖p‖ := by
  have h1 (y : N) (p) : pairSum (-v y) (f y) (pairSum (v y) (f y) p) = p := by
    simpa using pairSum_neg (-v y) (by rw [norm_neg, hfv]) p
  let V : SmoothSection F.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection F.imaginaryPairs :=
    ⟨.ofLinearMap (F.pairField hf hv) (F.pairField hf hv.neg)
      (LinearMap.ext fun p => DFunLike.ext _ _ fun y => pairSum_neg (v y) (hfv y) (p y))
      (LinearMap.ext fun p => DFunLike.ext _ _ fun y => h1 y (p y)), fun p => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
          SmoothSection.inner_def]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [real_inner_self_eq_norm_sq]
        exact congrArg (· ^ 2) (norm_smul_add_pairProduct (v y) (hfv y) (p y))⟩
  refine ⟨V, fun _ _ => rfl, fun {u} hu p => DFunLike.ext _ _ fun y => ?_, fun {A} hA => ?_⟩
  · refine Subtype.ext ((consForm 3 ℍ[ℝ]).injective (PiLp.ext fun i => ?_))
    have h2 (q : SmoothSection F.imaginaryPairs) (k : Fin 4) :
        consForm 3 ℍ[ℝ] (conjPair hu q y).1 k = (u y)⁻¹ * consForm 3 ℍ[ℝ] (q y).1 k * u y :=
      Fin.cases rfl (fun _ => rfl) k
    have h3 (q : pairsIn imaginary (valuesIn 3 imaginary)) :
        consForm 3 ℍ[ℝ] (pairSum (v y) (f y) q).1 i = f y • consForm 3 ℍ[ℝ] q.1 i +
          ∑ k, productMatrix (fieldForm (v y)) i k • consForm 3 ℍ[ℝ] q.1 k := by
      change consForm 3 ℍ[ℝ] (f y • q.1 + (pairProduct (v y) q).1) i = _
      rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, consForm_pairProduct]
    refine (h3 _).trans (Eq.trans ?_ (h2 (V p) i).symm)
    refine Eq.trans ?_ (congrArg (fun q => (u y)⁻¹ * q * u y) (h3 (p y)).symm)
    simp only [h2, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  · obtain ⟨_, _, h⟩ := exists_isDirac_hessian hA
    have h3 := ((hasSymbol_hessian hA).isFunctionLinear_commutator (K := F.pairField hf hv)
      (Y := fun y => pairSum (v y) (f y)) (fun _ _ => rfl) fun i y p =>
        (congrArg₂ (· + ·) (map_smul _ (f y) p).symm (pairProduct_hessianSymbol (v y) i p)).trans
          (map_add _ _ _).symm).isBoundedTerm h
    obtain ⟨C, hC⟩ := h3.isScaleBounded_zero
    simp only [pow_zero, LinearEquiv.coe_one, id_eq] at hC
    exact ⟨C, hC⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot
