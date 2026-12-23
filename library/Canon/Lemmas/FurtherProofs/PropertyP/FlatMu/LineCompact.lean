/-
Multiplication by functions of the time on the forms on a product with the line.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineExhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.ConstantPath
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineModel
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TimeOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallFarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckWeight

/-!
# Functions of the time on a product with the line

The isometry of the forms on the product of the line with a closed three-manifold with the paths of
forms on the slices turns products with functions of the time into such products.  So products with
functions of the time of compact support are compact on forms of class `L²_1`.

## Main results

* `FurtherProofs.PropertyP.IsAdjointPair.isometry`: adjoint pairs and isometries.
* `FurtherProofs.PropertyP.IsProductPart.exists_isSliceIsometry_line`: the isometries.
* `FurtherProofs.PropertyP.IsSliceIsometry.isCompactOperator`: compactness.
* `FurtherProofs.PropertyP.IsProductPart.memLp_deformationPotential_line`: constant paths of
  connections are bounded.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Pair

variable {X Y F F' G G' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [NormedAddCommGroup G']
  [InnerProductSpace ℝ G'] {j : X →L[ℝ] F} {T : X →L[ℝ] G} {j' : Y →L[ℝ] G} {T' : Y →L[ℝ] F}

/-- Adjoint pairs and isometries. -/
theorem IsAdjointPair.isometry (h : IsAdjointPair j T j' T') (Φ : F ≃ₗᵢ[ℝ] F') (Ψ : G ≃ₗᵢ[ℝ] G') :
    IsAdjointPair (Φ.toContinuousLinearEquiv.toContinuousLinearMap ∘L j)
      (Ψ.toContinuousLinearEquiv.toContinuousLinearMap ∘L T)
      (Ψ.toContinuousLinearEquiv.toContinuousLinearMap ∘L j')
      (Φ.toContinuousLinearEquiv.toContinuousLinearMap ∘L T') where
  injective := Φ.injective.comp h.injective
  injective' := Ψ.injective.comp h.injective'
  inner_eq x y := (Ψ.inner_map_map _ _).trans ((h.inner_eq x y).trans (Φ.inner_map_map _ _).symm)
  exists_eq a b hab := by
    obtain ⟨y, h1, h2⟩ := h.exists_eq (Ψ.symm a) (Φ.symm b) fun x => by
      rw [← Ψ.inner_map_map, ← Φ.inner_map_map, Ψ.apply_symm_apply, Φ.apply_symm_apply]
      exact hab x
    exact ⟨y, Ψ.symm_apply_eq.1 h1.symm |>.symm, Φ.symm_apply_eq.1 h2.symm |>.symm⟩

end Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Fintype G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The isometries for the forms and for their images under the deformation operator. -/
theorem IsProductPart.exists_isSliceIsometry_line (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) :
    ∃ Φ Ψ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃ₗᵢ[ℝ]
      Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ),
      IsSliceIsometry (fun y => formTurn (R y)) j Φ ∧
        IsSliceIsometry (fun y => formTurn (valueTurn (R y))) j Ψ := by
  obtain ⟨j₁, h1, -⟩ := h.exists_mono isOpen_Ioi (subset_univ (Ioi 0))
  have h2 := h1.isProductEnd.isTurnField he ht ht'
  have h3 := h1.isProductEnd.isTurnField_value he ht ht'
  have h4 := h.isTurnField_line he ht ht'
  obtain ⟨Φ, hΦ⟩ := exists_isSliceIsometry h hf he ht ht' h4.1 h2.1 h2.2.1
  obtain ⟨Ψ, hΨ⟩ := exists_isSliceIsometry h hf he ht ht' h4.2 h3.1 h3.2.1
  exact ⟨Φ, Ψ, hΦ, hΨ⟩

namespace IsSliceIsometry

variable {S : N → FormSpace →L[ℝ] FormSpace} {φ : ℝ → ℝ}
  {Φ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃ₗᵢ[ℝ]
    Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ)}
  (hΦ : IsSliceIsometry S j Φ) (h : IsProductPart G f e univ τ R j)
  (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
  (ht' : IsTwist f q) (hS : IsTurnField J S (twistForm q) imaginaryForms)
include hΦ h hf he ht ht' hS

/-- **Products with functions of the time.** -/
theorem apply_twistedSmul (hφ : MemLp φ ∞ volume) (hθ : IsBoundedCutoff e fun x => φ (τ x))
    (hθG : ∀ (g : G) (x : M), φ (τ (g • x)) = φ (τ x))
    (a : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :
    Φ (twistedSmul hθ hθG a) = timeSmul _ hφ (Φ a) := by
  refine ((denseRange_twistedValue ht ht.isIsometricAction_twistForm).comp
    (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection h.isExhaustion)
      (twistedValue _ _ he).continuous).induction_on a
        (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  have hw := isSmoothJet_smoothJet w
  have h1 := hΦ _ _ _ hw.coeFn_twistedValue (isSlicePath_linePath h hf he ht' hS w)
    (memLp_linePath h hf he ht' hS w)
  have h2 := coeFn_timeSmul hφ h1
  refine Lp.ext ((hΦ _ (fun x => φ (τ x) • w.1 x) _ ?_ (fun t => ?_)
    ((Lp.memLp _).ae_eq h2)).trans h2.symm)
  · filter_upwards [coeFn_lpSmul hθ (twistedValue _ _ he (smoothJet _ _ he w)).1,
      hw.coeFn_twistedValue] with x h3 h4
    exact h3.trans (congrArg (φ (τ x) • ·) h4)
  · filter_upwards [isSlicePath_linePath h hf he ht' hS w t,
      Lp.coeFn_smul (φ t) (linePath h hf he ht' hS w t).1] with y h3 h4
    rw [h.height (t, y) (mem_univ t), map_smul, ← h3]
    exact h4

/-- **Rellich**: functions of the time with compact support. -/
theorem isCompactOperator (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hm : MemLp φ ∞ volume) :
    IsCompactOperator (timeSmul (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) hm ∘L
      Φ.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        twistedValue (twistForm q) imaginaryForms he) := by
  have hG : ∀ (g : G) (x : M), τ (g • x) = τ x := h.time_smul_line
  have hτ := h.contMDiff_time
  have h1 : HasCompactSupport fun x => φ (τ x) := by
    refine HasCompactSupport.intro (K := j '' (tsupport φ ×ˢ univ))
      ((hφc.isCompact.prod isCompact_univ).image_of_continuousOn
        (j.continuousOn.mono fun p _ => h.mem_source (mem_univ p.1))) fun x hx => ?_
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    exact image_eq_zero_of_notMem_tsupport fun h1 => hx ⟨_, ⟨h1, mem_univ y⟩, hy⟩
  have hθ : IsBoundedCutoff e fun x => φ (τ x) :=
    isBoundedCutoff_of_hasCompactSupport he (hφ.comp_contMDiff hτ) h1
  let C : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ) :=
    timeSmul _ hm ∘L Φ.toContinuousLinearEquiv.toContinuousLinearMap
  have h2 : IsSmallFarOut (r := twistForm q) (V₀ := imaginaryForms) (e := e)
      (Y := Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ))
        (fun x => √(1 + τ x ^ 2)) C := fun ε hε => by
    obtain ⟨r, hr⟩ := hφc.isCompact.isBounded.exists_norm_le
    refine ⟨√(1 + r ^ 2), fun u hu => ?_⟩
    have h2 : twistedSmul hθ (fun g x => by rw [hG]) u = 0 := Subtype.ext (Lp.ext (by
      filter_upwards [coeFn_lpSmul hθ u.1, hu, Lp.coeFn_zero FormSpace 2 (frameVolume e)]
        with x h2 h3 h4
      refine h2.trans (Eq.trans ?_ h4.symm)
      by_cases h5 : φ (τ x) = 0
      · rw [h5, zero_smul]
        rfl
      · have h6 := abs_le.1 (hr _ (subset_tsupport φ h5))
        have h7 := h3 (Real.sqrt_le_sqrt (add_le_add_right (sq_le_sq' h6.1 h6.2) 1))
        exact (congrArg (φ (τ x) • ·) h7).trans (smul_zero _)))
    have h3 : C u = 0 := (hΦ.apply_twistedSmul h hf he ht ht' hS hm hθ _ u).symm.trans
      ((congrArg Φ h2).trans Φ.map_zero)
    exact ((congrArg norm h3).trans Lp.norm_zero).trans_le (mul_nonneg hε.le (norm_nonneg u))
  exact h2.isCompactOperator h.isExhaustion fun g x => by rw [hG]

end IsSliceIsometry

variable {A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold J N] [T2Space N] [Fintype G] in
/-- Constant paths of connections are bounded. -/
theorem IsProductPart.memLp_deformationPotential_line (h : IsProductPart G f e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hB : IsConnection J q B) (hA₀ : IsConnection I q A₀)
    (hA₀0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hA₀B : ∀ t, sliceForm R j A₀ t = B)
    {C : ℝ} (hC : ∀ x i k l, |structureFunction he i k l x| ≤ C) :
    MemLp (deformationPotential he A₀) ∞ (frameVolume e) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun i _ => (hB i).1.continuous.norm.pow 2).continuousOn
  refine memLp_top_deformationPotential (fun i => (hA₀ i).1.continuous) hC (K := √K) fun i x => ?_
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  have h1 := h.norm_toForm A₀ (τ x, y)
  have h2 : ∀ i : Fin 3, productForm R j A₀ i.succ (τ x, y) = B i y := fun i =>
    congrFun (congrFun (hA₀B (τ x)) i) y
  rw [hy, Fin.sum_univ_succ, hA₀0] at h1
  simp only [h2, norm_zero] at h1
  refine (PiLp.norm_apply_le (toForm A₀ x) i).trans (Real.le_sqrt_of_sq_le ?_)
  rw [h1]
  have h3 : ∑ i, ‖B i y‖ ^ 2 ≤ K := (Real.le_norm_self _).trans (hK y (mem_univ y))
  linarith

end FurtherProofs.PropertyP
