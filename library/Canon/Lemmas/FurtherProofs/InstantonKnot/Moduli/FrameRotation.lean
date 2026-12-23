/-
Orthonormal bases of the tangent spaces of a space of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Volume

/-!
# Rotations of the bases of tangent spaces

The tangent spaces of a space of solutions have the inner product of `L²` for the metric of the
solution.  Two orthonormal bases of one tangent space differ by a rotation.

## Main results

* `FurtherProofs.InstantonKnot.Problem.exists_linearMap_product`: products with a square
  integrable form.
* `FurtherProofs.InstantonKnot.Problem.IsFrameAt.exists_isometry`: **two orthonormal bases**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Two orthonormal bases of one space** differ by a rotation. -/
private theorem exists_isometry_of_span_eq {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    {B : X → X → ℝ} (hB : ∀ x y, B x y = B y x)
    (hf : ∀ y, ∃ f : X →ₗ[ℝ] ℝ, ∀ x, f x = B x y) {b b' : Fin k → X}
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0)
    (h : Submodule.span ℝ (range b') = Submodule.span ℝ (range b)) :
    ∃ (e : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] X)
      (R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)),
        (∀ i, e (EuclideanSpace.basisFun (Fin k) ℝ i) = b i) ∧
          ∀ i, e (R (EuclideanSpace.basisFun (Fin k) ℝ i)) = b' i := by
  choose f hf using hf
  let e (b : Fin k → X) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] X :=
    Fintype.linearCombination ℝ b ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toLinearMap
  have he (b : Fin k → X) (v) : e b v = ∑ i, v i • b i := rfl
  have hi (b : Fin k → X) (i) : e b (EuclideanSpace.basisFun (Fin k) ℝ i) = b i := by simp [he]
  have hr (b : Fin k → X) : (e b).range = Submodule.span ℝ (range b) := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Fintype.range_linearCombination]
  have hn {b : Fin k → X} (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (v) :
      B (e b v) (e b v) = ‖v‖ ^ 2 := by
    have h1 (i) : B (b i) (e b v) = v i := by
      rw [hB, ← hf, he, map_sum]
      simp only [map_smul]
      simp [hf, hb]
    rw [← hf]
    nth_rw 2 [he]
    rw [map_sum, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hf, h1, smul_eq_mul, sq]
  have hj {b : Fin k → X} (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
      Injective (e b) := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← hn hb, hv, ← hf, map_zero]
  let R := ((LinearEquiv.ofInjective (e b') (hj hb')).trans
    (.ofEq _ _ ((hr b').trans (h.trans (hr b).symm)))).trans (.symm (.ofInjective (e b) (hj hb)))
  have hR (v) : e b (R v) = e b' v :=
    congrArg Subtype.val ((LinearEquiv.ofInjective (e b) (hj hb)).apply_symm_apply _)
  refine ⟨e b, ⟨R, fun v => ?_⟩, hi b, fun i => (hR _).trans (hi b' i)⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← hn hb, hR, hn hb']

/-- The values of a linear function at the images of the standard basis under a rotation. -/
theorem toLp_isometry_eq {k : ℕ} (g : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ)
    (R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    (WithLp.toLp 2 fun i => g (R (EuclideanSpace.basisFun (Fin k) ℝ i)) :
      EuclideanSpace ℝ (Fin k)) =
        R.symm (WithLp.toLp 2 fun i => g (EuclideanSpace.basisFun (Fin k) ℝ i)) := by
  set u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i => g (EuclideanSpace.basisFun (Fin k) ℝ i)
  have h1 (v : EuclideanSpace ℝ (Fin k)) : g v = ⟪u, v⟫ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v, map_sum]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => map_smul g _ _
  ext i
  refine (h1 _).trans ?_
  rw [← R.symm.inner_map_map, R.symm_apply_apply]
  exact (real_inner_comm _ _).trans (EuclideanSpace.basisFun_inner _ _ _ _)

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ} {l : Λ} {K : Set M}

omit [T2Space M] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **The product with a square integrable form** is linear, if the metric is changed on a compact
set alone. -/
theorem exists_linearMap_product (hK : IsCompact K) (h : ∀ x ∉ K, (P.metric l).toFun x = 1)
    {v : Λ × (M → FormSpace)} (hv : F.IsConnection v.2) (hv2 : MemLp v.2 2 T.volume) :
    ∃ f : Λ × F.imaginaryForms.smoothSections →ₗ[ℝ] ℝ, ∀ y, f y = P.product l (direction y) v := by
  obtain ⟨C, hC⟩ := (P.metric l).exists_enorm_components_le ℍ[ℝ] hK h
  obtain ⟨D, hD, hD', -⟩ := (P.metric l).exists_volume_le hK h
  have h1 {a : M → FormSpace} (ha : F.IsConnection a) (ha2 : MemLp a 2 T.volume) :
      MemLp ((P.metric l).components a) 2 (T.stretch (P.metric l)).volume :=
    (ha2.of_measure_le_smul ENNReal.coe_ne_top hD').of_le_mul (c := C)
      ((F.isConnection_components (P.metric l)).2 ha).1.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun x => by
        have h2 := hC a x
        rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h2
        exact_mod_cast h2)
  have h2 (y : Λ × F.imaginaryForms.smoothSections) : Integrable (fun x =>
      ⟪(P.metric l).components (direction y).2 x, (P.metric l).components v.2 x⟫)
        (T.stretch (P.metric l)).volume := by
    have h3 := h1 (QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet y.2).isSmooth)
      (toForm.toContinuousLinearMap.comp_memLp' ((memLp_congr_ae
        (MetricBundle.isJet_smoothJet y.2).fst_ae_eq).1 (Lp.memLp _)))
    have h4 := h1 hv hv2
    refine (L2.integrable_inner (𝕜 := ℝ) h3.toLp h4.toLp).congr ?_
    filter_upwards [h3.coeFn_toLp, h4.coeFn_toLp] with x h5 h6
    rw [h5, h6]
    rfl
  refine ⟨⟨⟨fun y => P.product l (direction y) v, fun y y' => ?_⟩, fun c y => ?_⟩, fun y => rfl⟩
  · refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (add_add_add_comm _ _ _ _)
    · exact (congrArg (⟪·, _⟫) (map_add toEuclidean y.1 y'.1)).trans (inner_add_left _ _ _)
    · refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (integral_add (h2 y) (h2 y'))
      have h3 : (direction (y + y')).2 = (direction y).2 + (direction y').2 :=
        congrArg Prod.snd (map_add direction y y')
      beta_reduce
      rw [h3, (P.metric l).components_add]
      exact inner_add_left _ _ _
  · refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (mul_add c _ _).symm
    · exact (congrArg (⟪·, _⟫) (map_smul toEuclidean c y.1)).trans (real_inner_smul_left _ _ _)
    · refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (integral_const_mul c _)
      have h3 : (direction (c • y)).2 = c • (direction y).2 :=
        congrArg Prod.snd (map_smul direction c y)
      beta_reduce
      rw [h3, (P.metric l).components_smul]
      exact real_inner_smul_left _ _ _

omit [T2Space M] in
/-- **Two orthonormal bases of the tangent space** differ by a rotation. -/
theorem IsFrameAt.exists_isometry {z : Λ × (M → FormSpace)} {k : ℕ}
    {b b' : Fin k → Λ × F.imaginaryForms.smoothSections} (hb : P.IsFrameAt z b)
    (hb' : P.IsFrameAt z b') (hK : IsCompact K) (h : ∀ x ∉ K, (P.metric z.1).toFun x = 1) :
    ∃ (e : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Λ × F.imaginaryForms.smoothSections)
      (R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)),
        (∀ i, e (EuclideanSpace.basisFun (Fin k) ℝ i) = b i) ∧
          ∀ i, e (R (EuclideanSpace.basisFun (Fin k) ℝ i)) = b' i :=
  exists_isometry_of_span_eq (B := fun y y' => P.product z.1 (direction y) (direction y'))
    (fun _ _ => congrArg₂ (· + ·) (real_inner_comm _ _)
      (integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)))
    (fun y => P.exists_linearMap_product hK h
      (QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet y.2).isSmooth)
        (toForm.toContinuousLinearMap.comp_memLp' ((memLp_congr_ae
          (MetricBundle.isJet_smoothJet y.2).fst_ae_eq).1 (Lp.memLp _))))
    hb.product_eq hb'.product_eq (hb'.span_eq.trans hb.span_eq.symm)

end Problem

end FurtherProofs.InstantonKnot
