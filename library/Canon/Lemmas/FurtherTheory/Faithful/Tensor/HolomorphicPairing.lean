/-
The tensor of a variation of the complex structure on the differentials of holomorphic functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.VariationPairing
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.HitchinTensor

/-!
# The tensor of a variation of the complex structure on holomorphic functions

The tensor of a variation of the complex structures of the moduli space is holomorphic: on the
differentials of two holomorphic functions it is a holomorphic function.

## Main results

* `FurtherTheory.Faithful.variationPairing_eq_sum`: the tensor in holomorphic coordinates.
* `FurtherTheory.Faithful.isHolomorphicFunctionAt_variationPairing`
-/

open Complex Filter FlatConnection QuantumRep.SUn Disproofs Topology
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The derivatives of a holomorphic function in the directions of the coordinates. -/
theorem IsHolomorphicChart.dComplex_rawDeriv_symm {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {J : M → E → E} {r : ℕ} {c : OpenPartialHomeomorph M (Fin r → ℂ)}
    (hc : IsHolomorphicChart I J c) {m : M} (hm : m ∈ c.source) {f : M → ℂ}
    (hf : IsHolomorphicFunctionAt I J f m) (w : Fin r → ℂ) :
    dComplex I f m (rawDeriv 𝓘(ℝ, Fin r → ℂ) I c.symm (c m) w) =
      fderiv ℂ (fun s => f (c.symm s)) (c m) w := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℂ) f (c.symm (c m)) := by
    rw [c.left_inv hm]
    exact hf.1.mdifferentiableAt (by simp)
  have h2 := (h1.hasMFDerivAt.comp (c m)
    ((hc.contMDiffAt_symm hm).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv, show f ∘ c.symm = fun s => f (c.symm s) from rfl,
    (hc.differentiableAt hm hf).fderiv_restrictScalars ℝ] at h2
  have h3 : dComplex I f (c.symm (c m)) = dComplex I f m := by rw [c.left_inv hm]
  rw [← h3]
  exact (congrArg (fun A : (Fin r → ℂ) →L[ℝ] ℂ => A w) h2).symm

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {y : EuclideanSpace ℝ (Fin N)} {i : Fin N}

/-- The tensor in holomorphic coordinates. -/
theorem variationPairing_eq_sum {c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ)}
    {G : Matrix (Fin r) (Fin r) ((Fin r → ℂ) → ℂ)}
    (hc : letI := Q.charted; IsHolomorphicChart (𝓡 (moduliDim g n))
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) c)
    (hG : letI := Q.charted; IsVariationTensor (curvatureMap Q) c G (coordVariation Q C y i))
    {x : irreducibleModuli g n d} (hx : x ∈ c.source)
    {lam mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hlam : ∀ v, lam (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) x v) = I * lam v)
    (hmu : ∀ v, mu (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) x v) = I * mu v) :
    letI := Q.charted
    variationPairing Q C y i x lam mu = 2⁻¹ * ∑ k, ∑ e, G e k (c x) *
      lam (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm (c x) (Pi.single k 1)) *
        mu (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm (c x) (Pi.single e 1)) := by
  let := Q.charted
  have := Q.isManifold
  let D : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] Fin r → ℂ :=
    rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) c x
  let D' : (Fin r → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm (c x)
  have hDD : ∀ v, D' (D v) = v := fun v =>
    congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n)) => A v) (hc.mdifferentiable.symm_comp_deriv hx)
  have hI : ∀ w, D' (I • w) =
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) x (D' w) := fun w => by
    have h := hc.rawDeriv_symm_I_smul (c.map_source hx) w
    rw [c.left_inv hx] at h
    exact h
  -- the form in the coordinates
  set B := chartForm (curvatureMap Q) c (c x)
  have hB : ∀ u v, B u v = curvatureMap Q x (D' u) (D' v) := fun u v => by
    change curvatureMap Q (c.symm (c x)) (D' u) (D' v) = _
    rw [c.left_inv hx]
  have hω : ∀ v w, curvatureMap Q x v w = 2 * Real.pi * Q.form x v w := fun _ _ => rfl
  have hBI : ∀ v w, B (I • v) (I • w) = B v w := fun v w => by
    rw [hB, hB, hI, hI, hω, hω, form_complexStructure]
  have hBs : ∀ v w, B v w = -B w v := fun v w => by
    rw [hB, hB, hω, hω, form_swap, mul_neg]
  -- the covectors in the coordinates
  have h1 : ∀ v, lam v = ∑ k, D v k * lam (D' (Pi.single k 1)) := fun v => by
    have h := eq_sum_of_I_smul (L := (lam.comp D').toLinearMap) (fun w => by
      change lam (D' (I • w)) = I * lam (D' w)
      rw [hI, hlam]) (D v)
    refine Eq.trans ?_ h
    change lam v = lam (D' (D v))
    rw [hDD]
  set X := formVector Q x (reCLM.comp mu)
  have h2 : ∀ e, ∑ a, conj (D X a) * metricMatrix (chartForm (curvatureMap Q) c) (c x) e a =
      -(2⁻¹ * mu (D' (Pi.single e 1))) := fun e => by
    refine (sum_conj_mul_hermitianMatrix hBI hBs (D X) e).trans (congrArg Neg.neg ?_)
    rw [typePart, hB, hB, hDD, hI, eq_curvatureMap_sub hmu]
    ring
  rw [variationPairing, h1, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 : D (coordVariation Q C y i x X) k =
      ∑ a, conj (D X a) * variationMatrix (chartForm (curvatureMap Q) c) G (c x) a k :=
    hG.variation x hx X k
  have h4 : D (coordVariation Q C y i x X) k =
      ∑ e, G e k (c x) * -(2⁻¹ * mu (D' (Pi.single e 1))) := by
    simp only [h3, variationMatrix, ← h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h4, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- A smooth function without derivatives of type `(0, 1)` is complex differentiable. -/
theorem differentiableAt_of_typePart {F : (Fin r → ℂ) → ℂ} {s : Fin r → ℂ}
    (hF : DifferentiableAt ℝ F s)
    (h : ∀ e, typePart I (fderiv ℝ F s) (Pi.single e 1) = 0) : DifferentiableAt ℂ F s := by
  refine differentiableAt_of_fderiv_I_smul hF fun w => ?_
  have h1 := (typePart_eq_sum (fderiv ℝ F s).toLinearMap w).2
  simp only [ContinuousLinearMap.coe_coe, h, mul_zero, Finset.sum_const_zero] at h1
  simp only [typePart] at h1
  rw [smul_eq_mul]
  linear_combination (-2 * I) * h1 + fderiv ℝ F s (I • w) * I_mul_I

/-- **The tensor is holomorphic** on the differentials of holomorphic functions. -/
theorem isHolomorphicFunctionAt_variationPairing {φ χ : irreducibleModuli g n d → ℂ}
    {m : irreducibleModuli g n d}
    (hφ : letI := Q.charted; ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) φ x)
    (hχ : letI := Q.charted; ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) χ x) :
    letI := Q.charted
    ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y))
      (fun x => variationPairing Q C y i x (dComplex (𝓡 (moduliDim g n)) φ x)
        (dComplex (𝓡 (moduliDim g n)) χ x)) x := by
  let := Q.charted
  have := Q.isManifold
  have hJ := HasHolomorphicCoordinates.hasHolomorphicFunctionsAt (Q := Q)
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates
    (C.isTeichmullerPoint_lift y) m
  obtain ⟨c, hm, hc⟩ := exists_isHolomorphicChart hJ (finrank_eq_two_mul hJ)
  obtain ⟨G, hG⟩ := hc.exists_isVariationTensor i
  have hGa : ∀ e k, AnalyticAt ℂ (G e k) (c m) := fun e k =>
    StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn c.open_target (fun s hs =>
      (differentiableAt_of_typePart (((hG.contDiffOn e k).contDiffAt
        (c.open_target.mem_nhds hs)).differentiableAt (by simp))
          (hG.holomorphic s hs e k)).differentiableWithinAt) _ (c.map_source hm)
  have hd : ∀ {φ : irreducibleModuli g n d → ℂ}, (∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt
      (𝓡 (moduliDim g n)) (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) φ x) →
      ∀ k, AnalyticAt ℂ (fun s => fderiv ℂ (fun s => φ (c.symm s)) s (Pi.single k 1)) (c m) :=
    fun h k => ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1 : Fin _ → ℂ)).analyticAt _).comp
      (hc.analyticAt hm h).fderiv
  let F : (Fin _ → ℂ) → ℂ := fun s => 2⁻¹ * ∑ k, ∑ e, G e k s *
    fderiv ℂ (fun s => φ (c.symm s)) s (Pi.single k 1) *
      fderiv ℂ (fun s => χ (c.symm s)) s (Pi.single e 1)
  have hF : AnalyticAt ℂ F (c m) := analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun e _ =>
      ((hGa e k).mul (hd hφ k)).mul (hd hχ e))
  have he : ∀ᶠ x in 𝓝 m, variationPairing Q C y i x (dComplex (𝓡 (moduliDim g n)) φ x)
      (dComplex (𝓡 (moduliDim g n)) χ x) = F (c x) := by
    filter_upwards [hφ, hχ, c.open_source.mem_nhds hm] with x h1 h2 hx
    rw [variationPairing_eq_sum hc hG hx h1.2 h2.2]
    simp only [hc.dComplex_rawDeriv_symm hx h1, hc.dComplex_rawDeriv_symm hx h2, F]
  filter_upwards [hc.eventually_comp hm hF, he.eventually_nhds] with x h1 h2
  exact h1.congr_of_eventuallyEq h2

end FurtherTheory.Faithful

end
