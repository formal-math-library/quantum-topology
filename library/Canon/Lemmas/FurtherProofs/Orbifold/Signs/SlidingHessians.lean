/-
Linearised equations along a trajectory over an orbifold which are moved to complex linear ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmoothUnitForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryTerms

/-!
# Equations along a trajectory over an orbifold

The perturbed Hessians along a trajectory over a closed three-orbifold are moved to their complex
linear parts.  The time of the switch and that of the trajectory are two times: the terms of order
zero depend continuously on both, also at infinity.

## Main definition

* `FurtherProofs.Orbifold.complexHomotopy`: the way from an operator to its complex linear part.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_isSlidingTerm_hessian`: the terms of the
  Hessians slide.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.exists_isSlidingTerm`: **the terms
  slide** when they are moved to the complex linear parts.
-/

open scoped Manifold ContDiff NNReal Quaternion
open Set Manifold Module UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (IsBoundedTerm IsOrderZero IsSlidingTerm IsSwitch continuous_of_tendsto
  diagonal_apply exists_isSlidingTerm_path exists_isSlidingTerm_switch isDirac_neg withEnds)

/-- The operator `D` moved by `s` towards its complex linear part for the complex structure `J`. -/
def complexHomotopy {S : Type*} [AddCommGroup S] [Module ℝ S] (J D : End ℝ S) (s : ℝ) : End ℝ S :=
  (1 - s / 2) • D - (s / 2) • (J ∘ₗ D ∘ₗ J)

/-- Operators which differ by terms of order zero slide when they are moved to complex linear
ones. -/
private theorem exists_isSlidingTerm_complexHomotopy {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {T J P P' : End ℝ S} {hT : SpectralFlow.SolvableOperator T}
    {D : EReal → End ℝ S} {b : EReal → Completion S →L[ℝ] Completion S} (hP : P' = P)
    (hbc : Continuous b) (hb : ∀ q (u : S), b q u = (D q u - P u : S))
    (hD : ∃ B, IsOrderZero hT (fun t : ℝ => D t - P') B) (hD₀ : IsBoundedTerm hT (D ⊥ - P'))
    (hD₁ : IsBoundedTerm hT (D ⊤ - P')) (hJ : IsBoundedTerm hT J)
    (hR : IsBoundedTerm hT (P + J ∘ₗ P ∘ₗ J)) {θ : EReal → ℝ} (hθ : IsSwitch θ) :
    ∃ K : C(EReal × EReal, Completion S →L[ℝ] Completion S),
      IsSlidingTerm hT (fun p q => complexHomotopy J (D q) (θ p) - P') K ∧
        ∀ p q {γ : Completion S →L[ℝ] Completion S},
          (∀ u : S, γ u = ((1 / 2 : ℝ) • (D q u - J (D q (J u))) - P u : S)) →
            K (p, q) = (1 - θ p) • b q + θ p • γ := by
  subst hP
  obtain ⟨K, hK⟩ := exists_isSlidingTerm_switch (b := ⟨b, hbc⟩) (Q := fun q => D q - P') hb hD hD₀
    hD₁ hJ (hR.smul (-(1 / 2))) hθ
  have e (p q) : (1 - θ p / 2) • (D q - P') - (θ p / 2) • (J ∘ₗ (D q - P') ∘ₗ J) +
      θ p • (-(1 / 2) : ℝ) • (P' + J ∘ₗ P' ∘ₗ J) = complexHomotopy J (D q) (θ p) - P' :=
    LinearMap.ext fun u => by
      simp only [complexHomotopy, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, map_sub]
      module
  simp only [e] at hK
  refine ⟨K, hK, fun p q γ hγ => DFunLike.coe_injective (Completion.ext (K (p, q)).continuous
    (ContinuousLinearMap.continuous _) fun u => ?_)⟩
  have h1 : K (p, q) u = ((complexHomotopy J (D q) (θ p) - P') u : S) := by
    simpa [diagonal_apply] using (hK.isOrderZero p q).apply_coe 0 u
  rw [h1, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hb, hγ, ← Completion.coe_smul,
    ← Completion.coe_smul, ← Completion.coe_add]
  refine congrArg _ ?_
  simp only [complexHomotopy, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Term

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The terms along a trajectory, also for another perturbation, depend continuously on the time,
also at the ends. -/
private theorem SliceTerm.IsTrajectory.continuous_limitTerm (h : S.IsTrajectory A B a)
    (S' : SliceTerm F) (hE : finrank ℝ E = 3) (hc : ∀ q, F.IsConnection (withEnds A B a q)) :
    Continuous fun q => S'.limitTerm (hc q) := by
  obtain ⟨_, _, hT⟩ := QuaternionBundle.exists_isDirac_hessian F.isConnection_zero.1
  obtain ⟨β, hβ⟩ := S'.exists_isOrderZero_hessian F.isConnection_zero
    h.isFlowLine.isConnectionPath (h.exists_orderSize_path_le hE) (isDirac_neg hT)
  have e (t : ℝ) : β t = S'.limitTerm (hc t) := DFunLike.coe_injective (Completion.ext
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) fun u => by
      rw [hβ.apply_coe, S'.limitTerm_coe, QuaternionBundle.hessian_eq_operator]
      rfl)
  have h1 := h.tendstoUniformly_ends hE
  exact continuous_of_tendsto (β.continuous.congr e)
    (S'.tendsto_limitTerm (fun t => hc t) (hc ⊥) h1.1)
    (S'.tendsto_limitTerm (fun t => hc t) (hc ⊤) h1.2)

/-- The Hessians of two connections differ by a term of order zero. -/
theorem SliceTerm.isBoundedTerm_hessian_sub (S : SliceTerm F) {b c}
    (hT : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-F.hessian F.isConnection_zero.1) b c)
    (hA : F.IsConnection A) :
    IsBoundedTerm hT.solvableOperator (S.hessian hA - F.hessian F.isConnection_zero.1) :=
  (S.exists_isOrderZero_hessian F.isConnection_zero hA.path
    (fun m => ⟨(hA.1.exists_orderSize_le m).choose, fun p =>
      (F.forms.orderSize_cylinder m hA.1 p).trans_le
        ((hA.1.exists_orderSize_le m).choose_spec p.2)⟩) hT).choose_spec.isBoundedTerm

/-- **The Hessians along a trajectory**, also for another perturbation, slide. -/
theorem SliceTerm.IsTrajectory.exists_isSlidingTerm_hessian (h : S.IsTrajectory A B a)
    (S' : SliceTerm F) (hE : finrank ℝ E = 3) (hc : ∀ q, F.IsConnection (withEnds A B a q)) {b c}
    (hT : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E)
      (-F.hessian F.isConnection_zero.1) b c) : ∃ K, IsSlidingTerm hT.solvableOperator
        (fun _ q => S'.hessian (hc q) - F.hessian F.isConnection_zero.1) K :=
  exists_isSlidingTerm_path (b := ⟨_, h.continuous_limitTerm S' hE hc⟩)
    (S'.exists_isOrderZero_hessian F.isConnection_zero h.isFlowLine.isConnectionPath
      (h.exists_orderSize_path_le hE) hT) (S'.isBoundedTerm_hessian_sub hT (hc ⊥))
    (S'.isBoundedTerm_hessian_sub hT (hc ⊤)) fun q u => by
      rw [QuaternionBundle.hessian_eq_operator]
      exact S'.limitTerm_coe (hc q) u

end Term

variable {N : SliceDatum I} {v : N.UnitForm}

/-- **The linearised equations along a trajectory**, moved to complex linear ones, slide. -/
theorem SliceDatum.UnitForm.IsSmooth.exists_isSlidingTerm (hv : v.IsSmooth)
    (hE : finrank ℝ E = 3) {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.term.IsTrajectory X Y a)
    (hc : ∀ q, N.bundle.IsConnection (withEnds X Y a q)) {b c}
    (hT : N.bundle.imaginaryPairs.readings.IsDirac (finBasis ℝ E)
      (-N.bundle.hessian N.bundle.isConnection_zero.1) b c) {θ : EReal → ℝ} (hθ : IsSwitch θ) :
    ∃ K : C(EReal × EReal, N.ZeroTerm), IsSlidingTerm hT.solvableOperator (fun p q =>
        complexHomotopy hv.isComplexField.sections.toLinearMap (N.term.hessian (hc q)) (θ p) -
          N.bundle.hessian N.bundle.isConnection_zero.1) K ∧
      ∀ p q, K (p, q) = (1 - θ p) • N.term.limitTerm (hc q) +
        θ p • v.complexPart (N.term.limitTerm (hc q)) := by
  have hJ := hv.isBoundedTerm hT
  have hb q := N.term.limitTerm_coe (hc q)
  exact (exists_isSlidingTerm_complexHomotopy (QuaternionBundle.hessian_eq_operator _)
    (h.continuous_limitTerm N.term hE hc) hb (N.term.exists_isOrderZero_hessian
      N.bundle.isConnection_zero h.isFlowLine.isConnectionPath (h.exists_orderSize_path_le hE) hT)
    (N.term.isBoundedTerm_hessian_sub hT (hc ⊥)) (N.term.isBoundedTerm_hessian_sub hT (hc ⊤))
    hJ.1 hJ.2 hθ).imp fun K hK => ⟨hK.1, fun p q => hK.2 p q (hv.complexPart_apply (hb q))⟩

end FurtherProofs.Orbifold
