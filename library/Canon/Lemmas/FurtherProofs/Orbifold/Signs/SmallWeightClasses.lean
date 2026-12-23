/-
Classes of operators over a four-orbifold for small weights.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoForms
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.EndSigns

/-!
# Classes of operators and small weights

## Main results

* `FurtherProofs.InstantonKnot.IsMoving.exists_orientsMoving_of_convex`: signs are continued to a
  convex set of parameters.
* `FurtherProofs.Orbifold.SliceDatum.AreContinuedSigns.mono`: smaller weights.
* `FurtherProofs.Orbifold.SliceDatum.AreContinuedSigns.isInvertible_line`: critical connections
  are regular for all these weights.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.limitClass_eq_operators`: the linearised equations
  for the first metric have the limits of the slices.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Function Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι κ : Type*} {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
  [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  {l : Filter ι} {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}

/-- Two classes with the same limits are equal if they have a common member. -/
private theorem endClass_eq [Fintype κ] {D D' T : E →L[ℝ] F} {K : ∀ k, E₀ k →L[ℝ] F₀ k}
    (h : T ∈ endClass l P D K) (h' : T ∈ endClass l P D' K) :
    endClass l P D K = endClass l P D' K := by
  refine Set.ext fun S => and_congr_left fun _ => eventually_congr ?_
  filter_upwards [h.1, h'.1] with a h1 h2
  have h3 : (S - D') ∘L core P a =
      (S - D) ∘L core P a + ((T - D') ∘L core P a - (T - D) ∘L core P a) := by
    simp only [ContinuousLinearMap.sub_comp]
    abel
  rw [h3]
  exact (Submodule.add_mem_iff_left _ (sub_mem h2 h1)).symm

variable [CompleteSpace E] [CompleteSpace F]

/-- **Signs are continued** to a convex set of parameters. -/
theorem IsMoving.exists_orientsMoving_of_convex {S : Set ℝ} (hS : Convex ℝ S) {D : S → E →L[ℝ] F}
    {𝒟 : S → Set (E →L[ℝ] F)} (h : IsMoving D 𝒟) {z₀ : S} {σ₀ : BorderFunction E F}
    (hσ₀ : Orients (𝒟 z₀) σ₀) : ∃ σ : ℝ → BorderFunction E F,
      OrientsMoving D 𝒟 (fun z => σ z) ∧ IsMultiple 1 (𝒟 z₀) σ₀ (σ z₀) := by
  have : SimplyConnectedSpace S :=
    haveI := hS.contractibleSpace ⟨z₀, z₀.2⟩
    inferInstance
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  obtain ⟨σ, hσ, h1⟩ := h.exists_orientsMoving hσ₀
  have h2 (z : S) : extend Subtype.val σ (fun _ => σ₀) z = σ z :=
    Subtype.val_injective.extend_apply σ _ z
  refine ⟨extend Subtype.val σ fun _ => σ₀, ?_, ?_⟩
  · simp only [h2]
    exact hσ
  · rw [h2 z₀]
    exact h1

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm)
open SliceDatum (LabelSigns endTerm)

set_option maxSynthPendingDepth 3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} {v : N.UnitForm} {σ : LabelSigns v} {ε₀ : ℝ}
  {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

/-- Smaller weights. -/
theorem AreContinuedSigns.mono (h : AreContinuedSigns σ ε₀ ς) {δ : ℝ} (hδ : 0 < δ) (h' : δ ≤ ε₀) :
    AreContinuedSigns σ δ ς where
  pos := hδ
  areEndSigns :=
    { isInvertible := fun hε => h.areEndSigns.isInvertible ⟨hε.1, hε.2.trans h'⟩
      isNormalLine := fun hε => h.areEndSigns.isNormalLine ⟨hε.1, hε.2.trans h'⟩
      orientsMoving := fun s t => by
        obtain ⟨D, hD⟩ := h.areEndSigns.orientsMoving s t
        exact ⟨_, hD.comap (f := fun ε : Ioc 0 δ => (⟨ε, ε.2.1, ε.2.2.trans h'⟩ : Ioc 0 ε₀))
          (by fun_prop)⟩ }
  orientsMoving X Y := by
    obtain ⟨D, hD⟩ := h.orientsMoving X Y
    exact ⟨_, hD.comap (f := fun ε : Icc 0 δ => (⟨ε, ε.2.1, ε.2.2.trans h'⟩ : Icc 0 ε₀))
      (by fun_prop)⟩
  isMultiple := h.isMultiple
  exists_orientsMoving hε X C hC := by
    obtain ⟨τ, ⟨D, hD⟩, h1⟩ := h.exists_orientsMoving ⟨hε.1, hε.2.trans h'⟩ X hC
    exact ⟨τ, ⟨_, hD.comap (f := fun ε : Icc 0 δ => (⟨ε, ε.2.1, ε.2.2.trans h'⟩ : Icc 0 ε₀))
      (by fun_prop)⟩, h1⟩

theorem endTerm_zero (B : {B // N.term.IsCritical B}) :
    endTerm v 0 (.inl B) = N.term.limitTerm B.2.1 :=
  (congrArg (N.term.limitTerm B.2.1 - ·) (zero_smul ℝ _)).trans (sub_zero _)

/-- Critical connections are regular for all these weights. -/
theorem AreContinuedSigns.isInvertible_line (h : AreContinuedSigns σ ε₀ ς)
    (hN : N.term.IsRegular) {z : ℝ} (hz : z ∈ Icc 0 ε₀) (B : {B // N.term.IsCritical B}) :
    (N.line (.const ℝ (endTerm v z (.inl B)))).IsInvertible := by
  rcases hz.1.eq_or_lt with rfl | h1
  · rw [endTerm_zero]
    exact isInvertible_limitLine hN B
  · exact h.areEndSigns.isInvertible ⟨h1, hz.2⟩ (.inl B)

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {W : F.Ends N ε} {l : Λ}

namespace QuaternionBundle.Ends

/-- The linearised equations for the first metric have the limits of the slices. -/
theorem limitClass_eq_operators (hP : P.IsCylindrical W) (hl : ∀ x, (P.metric l).toFun x = 1)
    (v : ∀ k, (N k).UnitForm) (B : ∀ k, {B // (N k).term.IsCritical B}) :
    W.limitClass P l B = W.operators fun k => (N k).term.limitTerm (B k).2.1 := by
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  have h1 := hP.operator_mem_labelClass (v := v) (l := l) (isField_of_mem_constant hA)
    (constant_subset_near hA)
  have h2 : hP.metricAt l = 1 := by
    have h3 : P.metric l = 1 := MetricFrame.Stretch.ext (funext hl)
    unfold Family.IsCylindrical.metricAt
    simp only [h3]
    rfl
  rw [h2, labelClass, metricOperator,
    MetricBundle.metricOperator_one _ InstantonKnot.metricSymbol_one] at h1
  exact InstantonKnot.endClass_eq (operator_mem_limitClass hP (isField_of_mem_constant hA)
    (constant_subset_near hA)) h1

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
