/-
The operators that orient a critical point converge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SmoothEigenvector
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndTerm

/-!
# The operators that orient a critical point

The operator on the cylinder that orients a critical point is constant at early and at late times.
If the extended Hessian of the point is the unperturbed one up to terms of order zero and has no
imaginary eigenvalue, then the late limit has no imaginary eigenvalue on the completion.

## Main results

* `FurtherProofs.MonopoleKnot.eq_zero_of_isWeakEigenvector_of_forall`: imaginary eigenvalues.
* `FurtherProofs.MonopoleKnot.exists_isConvergingTerm_of_mem_adjointableTerms`: the operators.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- **The adjoint of the operator of a point** has no imaginary eigenvalue on the completion if the
operator has none on smooth triples. -/
theorem eq_zero_of_isWeakEigenvector_of_forall {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {c : BlownUp Y} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hT : SolvableOperator (freeOperator (he := he) hn)} (hc : HasSmoothCore hT)
    {B B' : End ℝ (FrameFields he SpinorPair)} (hB : ∀ n, hT.IsScaleBounded n n B)
    (hBv : ∀ (w : Extended Y) (v : FrameFields he SpinorPair), extendedSection w = ⇑v →
      extendedSection (extendedHessian he u q c w) = ⇑(B v - freeOperator hn v))
    (h0 : ∀ (w w' : Extended Y) (μ : ℝ), IsSmoothExtended w → IsSmoothExtended w' →
      extendedHessian he u q c w = -μ • w' → extendedHessian he u q c w' = μ • w →
        w = 0 ∧ w' = 0)
    (hBB' : ∀ v w, ⟪B v, w⟫ = ⟪v, B' w⟫) {τ : ℝ} {x y : Completion (FrameFields he SpinorPair)}
    (h : IsWeakEigenvector (-freeOperator hn + B') 0 τ x y) : x = 0 ∧ y = 0 := by
  obtain ⟨v, w, rfl, rfl, hv, hw⟩ := h.exists_coe_eq hc hB hBB'
  have key (v w : FrameFields he SpinorPair) (μ : ℝ) (h : B v - freeOperator hn v = μ • w) :
      extendedHessian he u q c (extendedSection.symm ⇑v) = μ • extendedSection.symm ⇑w := by
    refine extendedSection.injective ?_
    rw [map_smul, LinearEquiv.apply_symm_apply, ← FrameFields.coe_smul, ← h]
    exact hBv _ _ (extendedSection.apply_symm_apply _)
  obtain ⟨h1, h2⟩ := h0 _ _ τ (isSmoothExtended_symm v.contMDiff)
    (isSmoothExtended_symm w.contMDiff) (key v w (-τ) (by simpa using hv))
      (key w v τ (by simpa using hw))
  rw [LinearEquiv.map_eq_zero_iff] at h1 h2
  rw [DFunLike.coe_injective (h1.trans FrameFields.coe_zero.symm),
    DFunLike.coe_injective (h2.trans FrameFields.coe_zero.symm)]
  exact ⟨Completion.coe_zero, Completion.coe_zero⟩

variable [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {c : BlownUp Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

include hu hu0

/-- **The operators that orient a critical point** converge, the late limit has no imaginary
eigenvalue, and the early one is deformed. -/
theorem exists_isConvergingTerm_of_mem_adjointableTerms
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))
    {B : End ℝ (FrameFields e.isFrame SpinorPair)} (hB : B ∈ adjointableTerms hT)
    (hBv : ∀ (w : Extended Y) (v : FrameFields e.isFrame SpinorPair), extendedSection w = ⇑v →
      extendedSection (extendedHessian e.isFrame u q c w) = ⇑(B v - freeOperator hn v))
    (h0 : ∀ (w w' : Extended Y) (μ : ℝ), IsSmoothExtended w → IsSmoothExtended w' →
      extendedHessian e.isFrame u q c w = -μ • w' → extendedHessian e.isFrame u q c w' = μ • w →
        w = 0 ∧ w' = 0) :
    ∃ (K₀ K₁ K₀' K₁' : End ℝ (FrameFields e.isFrame SpinorPair))
      (K K' : ℝ → End ℝ (FrameFields e.isFrame SpinorPair)),
      IsConvergingTerm hT K₀ K₁ K₀' K₁' K K' ∧
      (∀ τ x y, IsWeakEigenvector (-freeOperator hn + K₁') 0 τ x y → x = 0 ∧ y = 0) ∧
      (∀ t (v : FrameFields e.isFrame SpinorPair), extendedSection (deformedHessian e.isFrame u q
        (Real.smoothTransition (-t)) c (extendedSection.symm ⇑v)) =
          ⇑(K t v - freeOperator hn v)) ∧
      ∀ v : FrameFields e.isFrame SpinorPair,
        extendedSection (deformedHessian e.isFrame u q 1 c (extendedSection.symm ⇑v)) =
          ⇑(K₀ v - freeOperator hn v) ∧
        extendedSection (deformedHessian e.isFrame u q 0 c (extendedSection.symm ⇑v)) =
          ⇑(K₁ v - freeOperator hn v) := by
  obtain ⟨J, hJ, hJJ, hJT, hI⟩ := exists_extendedI_eq hu hu0 hn hT
  have hQ := extendedSection_deformedHessian hn hBv hI hJJ
  obtain ⟨Q', hQ', hQQ'⟩ := sub_mem hJ ((adjointableTerms hT).smul_mem (sub_mem (add_mem hB (mul_mem
    (mul_mem hJ hB) hJ)) (mul_mem hJT hJ)) (1 / 2 : ℝ))
  obtain ⟨B', hB', hBB'⟩ := hB
  have hs1 (t : ℝ) (ht : t ≤ -1) : Real.smoothTransition (-t) = 1 :=
    Real.smoothTransition.one_of_one_le (le_neg.1 ht)
  have hs0 (t : ℝ) (ht : 0 ≤ t) : Real.smoothTransition (-t) = 0 :=
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
  refine ⟨_, _, _, _, _, _, (IsConvergingTerm.const (fun n => (hB' n).1) (fun n => (hB' n).2)
    hBB').add ((IsConvergingTerm.const (fun n => (hQ' n).1) (fun n => (hQ' n).2) hQQ').smul
      (s := fun t => Real.smoothTransition (-t)) (s₀ := 1) (s₁ := 0)
        (isBddSmooth_of_eventually_const (Real.smoothTransition.contDiff.comp contDiff_neg)
          (fun t ht => hs1 t ht.le) fun t ht => hs0 t (zero_le_one.trans ht.le))
        (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)), fun τ x y h => ?_,
          fun t v => hQ _ v, fun v => ⟨hQ 1 v, hQ 0 v⟩⟩
  · filter_upwards [eventually_le_atBot (-1)] with t ht using (hs1 t ht).symm
  · filter_upwards [eventually_ge_atTop 0] with t ht using (hs0 t ht).symm
  · rw [zero_smul, add_zero] at h
    exact eq_zero_of_isWeakEigenvector_of_forall (hasSmoothCore_freeOperator hu hu0 hn hT)
      (fun n => (hB' n).1) hBv h0 hBB' h

end FurtherProofs.MonopoleKnot
