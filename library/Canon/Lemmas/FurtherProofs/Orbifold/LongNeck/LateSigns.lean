/-
Signs which belong to a two-form, if the ends of a four-orbifold begin at other times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CloseSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ShiftedCuts
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UnionOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns

/-!
# Two-forms and ends which begin at other times

The ends of a four-orbifold may begin at other times.  The operators with given limits at the ends
stay the same, and so do the signs which belong to a self-dual two-form.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsShift.isAtEnds`: two-forms which are given at
  the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsShift.labelClass_eq`: the operators with given
  limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsShift.isOrientedBy`: **orientations which belong
  to a two-form**.
-/

open scoped Manifold
open Filter Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
  (BorderFunction ImaginaryForm IsExhausting IsMoving IsOperatorClass IsSplitting Multiplies Orients
  continuous_metricSymbol metricSymbol_one sub_mem_of_mem_endClass)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open SliceDatum (Label)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W W' : F.Ends N ε}

namespace IsShift

variable (h : W.IsShift W')
include h

omit [T2Space M] in
/-- **Two-forms** which are given at the ends are so if the ends begin at other times. -/
theorem isAtEnds [Finite κ] {v : ∀ k, (N k).UnitForm} {w : F.TwoForm} (hw : W.IsAtEnds v w) :
    W'.IsAtEnds v w := by
  obtain ⟨R, hw⟩ := hw
  obtain ⟨R', h⟩ := h.exists_map_eq R
  refine ⟨R', fun k p hp => ?_⟩
  obtain ⟨t, ht, h⟩ := h k p.1 hp
  exact (congrArg w.toFun (h p.2)).trans (hw k (t, p.2) ht)

private theorem exists_isExhausting (k : κ) : ∃ f : Ioi (0 : ℝ) → Ioi (0 : ℝ),
    Tendsto f atTop atTop ∧ IsExhausting atTop (fun r => W.pieces k (f r)) ∧
      ∀ η > 0, ∀ᶠ r in atTop, (W.pieces k (f r)).IsClose (W'.pieces k r) η := by
  obtain ⟨f, hf, h1⟩ := h.exists_isClose k
  have h2 : IsExhausting atTop (W.pieces k) := W.isEndSystem.isExhausting_pieces k _ _ _
  exact ⟨f, hf, ⟨h2.exists_isBoundedBy.imp fun _ h => hf.eventually h,
    fun w => (h2.tendsto_glueF w).comp hf, fun φ => (h2.tendsto_comp φ).comp hf⟩, h1⟩

/-- Operators which split far out on an end. -/
private theorem isSplitting {k : κ}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {S : F.imaginaryForms.jets × (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
    (hL : IsSplitting atTop (W.pieces k) (fun _ => L) S) :
    IsSplitting atTop (W'.pieces k) (fun _ => L) S := by
  obtain ⟨f, hf, hP, h1⟩ := h.exists_isExhausting k
  exact IsSplitting.of_isClose (P' := fun r => W.pieces k (f r))
    (fun η hη => hf.eventually (hL η hη)) hP fun η hη => (h1 η hη).mono fun _ h => h.symm

/-- Signs which multiply at an end. -/
private theorem multiplies {k : κ} {χ : ℤ}
    {𝒟 𝒟₁ : Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    {σ σ₁ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    {𝒟₂ : Set ((N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    {σ₂ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂)
    (hχ : Multiplies atTop (W.pieces k) χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) :
    Multiplies atTop (W'.pieces k) χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  obtain ⟨f, hf, hP, h1⟩ := h.exists_isExhausting k
  refine Multiplies.of_isClose (P := fun r => W.pieces k (f r)) ?_ h𝒟 hσ hσ₁ hσ₂ hP h1
  exact fun _ _ _ _ S₁ S₂ hS₁ hS₂ i₁ i₂ => (hχ S₁ S₂ hS₁ hS₂ i₁ i₂).imp fun _ h =>
    ⟨h.1, hf.eventually h.2⟩

variable [Fintype κ]

/-- **The operators with given limits** if the ends begin at other times. -/
theorem labelClass_eq {v : ∀ k, (N k).UnitForm} {x : ∀ k, Label (v k)}
    (hx : IsMoving F.metricOperator (W.labelClass x)) : W'.labelClass x = W.labelClass x := by
  obtain ⟨t, ht⟩ := W.exists_add_mem_operators fun k => (x k).term
  have h0 : F.principalPart = F.metricOperator 1 :=
    (MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one).symm
  rw [← labelClass_one, h0] at ht
  refine funext fun G => ?_
  have h1 := hx.add_mem ht G
  have h2 : F.metricOperator 1 + t ∘L F.imaginaryForms.jetValue +
      (F.metricOperator G - F.metricOperator 1) ∈ W'.labelClass x G := by
    refine ⟨.of_forall fun a => ?_, fun k => h.isSplitting (h1.2 k)⟩
    rw [add_sub_right_comm, sub_add_sub_cancel, add_sub_cancel_left]
    exact W'.comp_core_mem t a
  have h3 (W : F.Ends N ε) (k : κ) : IsExhausting atTop (W.pieces k) :=
    W.isEndSystem.isExhausting_pieces k _ _ _
  refine Subset.antisymm (fun L hL => ?_) fun L hL => ?_
  · have h4 := add_mem_labelClass h1 (sub_mem_of_mem_endClass (h3 W') h2 hL)
    rwa [add_sub_cancel] at h4
  · have h4 := add_mem_labelClass h2 (sub_mem_of_mem_endClass (h3 W) h1 hL)
    rwa [add_sub_cancel] at h4

variable [DecidableEq κ] {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ} {w : F.TwoForm}

/-- **Signs which belong to a two-form** do so if the ends begin at other times. -/
theorem areFormSigns {σ : (∀ k, Label (D k).unitForm) → T.Metric →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : W.AreFormSigns D r w σ) : W'.AreFormSigns D r w σ := by
  have h0 := hσ.areLabelSigns
  have h1 (x : ∀ k, Label (D k).unitForm) : W'.labelClass x = W.labelClass x :=
    h.labelClass_eq (h0.orientsMoving x).toIsMoving
  refine ⟨fun x G => ?_, { h0 with
    orientsMoving := fun x => ?_
    multiplies := fun x k t G => ?_ }, fun C => ?_⟩
  · rw [h1]
    exact hσ.hasParity x G
  · rw [h1]
    exact h0.orientsMoving x
  · rw [h1, h1]
    exact h.multiplies ((h0.orientsMoving _).isOperatorClass G) ((h0.orientsMoving _).orients G)
      ((h0.orientsMoving _).orients G) (h0.orients k _ _) (h0.multiplies x k t G)
  · rw [h1]
    exact hσ.isMultiple_complexSigns C

/-- **Orientations which belong to a two-form** do so if the ends begin at other times. -/
theorem isOrientedBy {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
    {o : ∀ x, P.Signs (W.withLimits x)} (ho : W.IsOrientedBy D r w o) :
    W'.IsOrientedBy D r w (h.signs o) := by
  obtain ⟨σ, hσ, h1⟩ := ho
  exact ⟨σ, h.areFormSigns hσ, fun l G hG B A hA hB => h1 l G hG B hA ((h.near_eq B).subset hB)⟩

end IsShift

end FurtherProofs.Orbifold.QuaternionBundle.Ends
