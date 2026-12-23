/-
The deformation operator on the product of the line with a three-manifold, on paths of forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineModel
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count

/-!
# The deformation operator as a derivative in the time

At a constant path of connections, the deformation operator on the product of the line with a closed
three-manifold is the derivative in the time plus the operator on the slices.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.formOperator S hB`: the derivative of a term on the slices.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.formTurn_deformation_line`: the formula at a point.
* `FurtherProofs.PropertyP.Perturbation.IsProductTerm.formTurn_deriv`: the derivative of the
  perturbation.
* `FurtherProofs.PropertyP.IsProductPart.exists_isLinePath_deformation`: smooth forms as paths.
* `FurtherProofs.PropertyP.Perturbation.IsProductTerm.isSlicePath_linearization`: the linearised
  equation on the slices.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Formula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {ρ : ℝ → ℝ}
  {P : Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]} {w : M → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- **The deformation operator on the slices** at a constant path of connections. -/
theorem IsProductPart.formTurn_deformation_line (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA₀ : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hA₀B : ∀ t, sliceForm R j A₀ t = B)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (t : ℝ) (y : N) :
    formTurn (valueTurn (R y)) (∑ k, deformationSymbol k (frameDeriv e k w (j (t, y))) +
      deformationPotential he A₀ (j (t, y)) (w (j (t, y)))) =
      deriv (fun s => formTurn (R y) (w (j (s, y)))) t +
        (sliceAt hf (fun y => formTurn (R y) (w (j (t, y)))) y +
          sliceBracket B y (formTurn (R y) (w (j (t, y))))) := by
  have h1 := h.formTurn_deformation hf he (p := (t, y)) (mem_univ t) A₀ hw
  have h2 : ∀ k, (WithLp.toLp 2 fun i => frameDeriv e k (components w i) (j (t, y))) =
      frameDeriv e k w (j (t, y)) := fun k => by
    ext i : 1
    exact frameDeriv_clm_apply _ k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      (hw.mdifferentiableAt (by simp))
  have h3 : formTurn (R y) (WithLp.toLp 2 fun i => A₀ i (j (t, y))) = toForm (Fin.cons 0 B) y := by
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hA₀ t y
    · exact congrFun (congrFun (hA₀B t) i) y
  rw [toLp_deformation] at h1
  simp only [h2, h3] at h1
  refine h1.trans ?_
  rw [_root_.add_apply, sliceAt, add_assoc, add_assoc]
  rfl

omit [BoundarylessManifold J N] [CompactSpace N] [T2Space N] in
/-- **The derivative of the perturbation on the slices.** -/
theorem Perturbation.IsProductTerm.formTurn_deriv {hf : IsLocalFrameOn J E' ∞ f univ}
    {S : SliceTerm hf q} (hP : P.IsProductTerm S R j ρ) (hA₀ : IsConnection I q A₀)
    (hA₀B : ∀ t, sliceForm R j A₀ t = B) (hw : IsConnection I q (components w)) (t : ℝ) (y : N) :
    formTurn (valueTurn (R y)) (selfDualForm (P.deriv A₀ (components w)) (j (t, y))) =
      ρ t • S.formDeriv B (fun y => formTurn (R y) (w (j (t, y)))) y := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [formTurn_valueTurn_zero]
    exact (smul_zero (ρ t)).symm
  · rw [formTurn_valueTurn_succ]
    have h5 := hP.deriv_eq t i y hA₀ hw
    rw [hA₀B] at h5
    exact h5

end Formula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Fintype G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {ρ : ℝ → ℝ}
  {P : Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]} {w : M → FormSpace}
  {hf : IsLocalFrameOn J E' ∞ f univ}

/-- **Smooth forms as paths**, and their images under the deformation operator. -/
theorem IsProductPart.exists_isLinePath_deformation (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hB : IsConnection J q B)
    (hA₀0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hA₀B : ∀ t, sliceForm R j A₀ t = B)
    {L : TwistedJets (twistForm q) imaginaryForms he} (hL : IsSmoothJet L w)
    (hwc : HasCompactSupport w) :
    ∃ u u' v, IsLinePath (twistedValue (twistForm q) imaginaryForms hf)
      (connectionOperator ht' hf hB) u u' v ∧ IsSlicePath (fun y => formTurn (R y)) j w u ∧
      IsSlicePath (fun y => formTurn (valueTurn (R y))) j
        (fun x => ∑ k, deformationSymbol k (frameDeriv e k w x) +
          deformationPotential he A₀ x (w x)) fun t => u' t + v t := by
  obtain ⟨u, u', v, hu, hwu, huv⟩ := h.exists_isLinePath hf ht' hB (h.isTurnField_line he ht ht').1
    hL.contMDiff hL.isCarried hwc
  refine ⟨u, u', v, hu, hwu, fun t => ?_⟩
  filter_upwards [(huv t).1, (huv t).2, Lp.coeFn_add (u' t).1 (v t).1] with y h1 h2 h3
  rw [h.formTurn_deformation_line hf he hA₀0 hA₀B hL.contMDiff, ← h1, ← h2]
  exact h3

/-- **The derivative of a term** as an operator on the square integrable forms. -/
def SliceTerm.formOperator (S : SliceTerm hf q) (hB : IsConnection J q B) :
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f) :=
  S.operator hB

/-- **The linearised equation on the slices.** -/
theorem Perturbation.IsProductTerm.isSlicePath_linearization {S : SliceTerm hf q}
    (hP : P.IsProductTerm S R j ρ) (h : IsProductPart G f e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hB : IsConnection J q B) (hA₀ : IsConnection I q A₀) (hA₀B : ∀ t, sliceForm R j A₀ t = B)
    {L : TwistedJets (twistForm q) imaginaryForms he} (hL : IsSmoothJet L w)
    {z : M → FormSpace} {u v : ℝ → TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hu : IsSlicePath (fun y => formTurn (R y)) j w u)
    (hz : IsSlicePath (fun y => formTurn (valueTurn (R y))) j z v) :
    IsSlicePath (fun y => formTurn (valueTurn (R y))) j
      (fun x => z x + selfDualForm (P.deriv A₀ (components w)) x)
        fun t => v t + ρ t • S.formOperator hB (u t) := fun t => by
  filter_upwards [hz t, Lp.coeFn_add (v t).1 (ρ t • S.formOperator hB (u t)).1,
    Lp.coeFn_smul (ρ t) (S.formOperator hB (u t)).1, SliceTerm.coeFn_operator (S := S) ht' hB
      (h.mem_smoothTwisted_slice hf ht' (h.isTurnField_line he ht ht').1
        hL.contMDiff hL.isCarried t) (hu t)]
    with y h1 h2 h3 h4
  rw [map_add, hP.formTurn_deriv hA₀ hA₀B hL.isConnection, ← h1, ← h4]
  exact h2.trans (congrArg (_ + ·) h3)

end FurtherProofs.PropertyP
