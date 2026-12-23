/-
Signs of the framings of the operators on slow paths which orient critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SplitOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.EndSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.PairLineForms
import Canon.Lemmas.FurtherProofs.SingularSigns.SwitchedLines

/-!
# Signs of framings on slow paths

The operator on slow paths which orients a critical connection over a closed three-orbifold has
framings.  A framing has the same sign for small weights, and the relative sign of two framings is
the product of their signs.

## Main results

* `FurtherProofs.Orbifold.SlowOperators.exists_isFraming`: framings exist.
* `FurtherProofs.Orbifold.SlowOperators.eventually_realises_endOperator`: the operator which
  orients a critical connection over the cylinder.
* `FurtherProofs.Orbifold.SlowOperators.exists_hasSign`: **framings have signs.**
* `FurtherProofs.Orbifold.SlowOperators.relSign_eq`: relative signs are products of signs.
-/

open Filter MeasureTheory Set
open SingularInstanton (Border relSign)
open scoped BoundedContinuousFunction Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (BorderFunction ImaginaryForm Orients WeakSpaces carriedClass
  comp_comp_mem_carriedClass diagonal diagonal_apply fasterPart_le imaginary pairSymbol pairsIn
  valuesIn)
open SliceDatum (AreEndSigns endLines)

/-- Along an ultrafilter one of the two signs holds. -/
private theorem exists_isUnit_eventually {Z : Type*} {l : Ultrafilter Z} {p : Z → ℤ → Prop}
    (h : ∀ᶠ z in (l : Filter Z), ∃ s, IsUnit s ∧ p z s) :
    ∃ s, IsUnit s ∧ ∀ᶠ z in (l : Filter Z), p z s := by
  have h1 : ∀ᶠ z in (l : Filter Z), p z 1 ∨ p z (-1) := by
    filter_upwards [h] with z ⟨s, hs, h⟩
    rcases Int.isUnit_iff.1 hs with rfl | rfl
    exacts [.inl h, .inr h]
  exact (Ultrafilter.eventually_or.1 h1).elim (fun h => ⟨1, isUnit_one, h⟩)
    fun h => ⟨-1, isUnit_one.neg, h⟩

/-- The limits of terms which are switched early. -/
private theorem tendsto_switched {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (x y : Z) :
    Tendsto (fun t => (1 - Real.smoothTransition (-t)) • x + Real.smoothTransition (-t) • y) atBot
      (𝓝 y) ∧ Tendsto (fun t => (1 - Real.smoothTransition (-t)) • x +
        Real.smoothTransition (-t) • y) atTop (𝓝 x) :=
  ⟨tendsto_const_nhds.congr' ((eventually_le_atBot (-1)).mono fun t ht => by
      simp [Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith)]),
    tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => by
      simp [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)])⟩

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm}

/-- The operators over the cylinder with given limits, for pairs. -/
theorem SliceDatum.pairLine_mem_carriedClass {c : ℝ →ᵇ N.ZeroTerm} {β₀ β₁ : N.ZeroTerm}
    (h₀ : Tendsto c atBot (𝓝 β₀)) (h₁ : Tendsto c atTop (𝓝 β₁)) :
    N.pairLine c ∈ carriedClass N.bundle.toPairJets (toPairs N.frame) (N.lines (-1) β₁ β₀) := by
  rw [pairLine_eq]
  refine comp_comp_mem_carriedClass ⟨c, ?_, ?_, rfl⟩ <;> simp only [neg_one_mul]
  · exact h₁.comp tendsto_neg_atBot_atTop
  · exact h₀.comp tendsto_neg_atTop_atBot

section Signs

variable {ε₀ δ : ℝ} {A : {B // N.term.IsCritical B}}
  {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

/-- The signs of operators over the cylinder, for pairs. -/
theorem SliceDatum.AreEndSigns.orients_carried (hς : AreEndSigns v (Ioc 0 ε₀) ς) (hδ : δ ∈ Ioc 0 ε₀)
    (x y : N.EndLabel) : Orients (carriedClass N.bundle.toPairJets (toPairs N.frame)
      (endLines v δ x y)) ((ς δ x y).carried N.bundle.toPairJets (toPairs N.frame)) := by
  obtain ⟨_, h⟩ := hς.orientsMoving x y
  exact (h.orients ⟨δ, hδ⟩).carried (h.isOperatorClass ⟨δ, hδ⟩)

/-- The operator which orients a critical connection has the limits of two labels. -/
theorem pairLine_switch_mem (δ : ℝ) :
    N.pairLine (v.switch (N.term.limitTerm A.2.1) - .const ℝ (δ • .id ℝ _)) ∈
      carriedClass N.bundle.toPairJets (toPairs N.frame) (endLines v δ (.inl A) (.inr A)) :=
  have h := tendsto_switched (N.term.limitTerm A.2.1) (v.complexPart (N.term.limitTerm A.2.1))
  SliceDatum.pairLine_mem_carriedClass (h.1.sub_const _) (h.2.sub_const _)

end Signs

namespace SlowOperators

variable {hv : v.IsSmooth} {X : Type*} [AddCommGroup X] [Module ℝ X] {𝒮 : SlowOperators hv X}
  {A : {B // N.term.IsCritical B}} {b b' : Border X X} {s s' : ℤ}

/-- The operators of a family have framings. -/
theorem IsFamily.exists_isFraming
    {k k' : EReal → EReal → Module.End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    {K : C(EReal × EReal, N.ZeroTerm)} {D : EReal → EReal → X → X} (h : 𝒮.IsFamily k k' K D)
    (p q : EReal) : ∃ b : Border X X, b.IsFraming (D p q) 𝒮.space 𝒮.space 𝒮.forms := by
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ :=
    (h.eventually_realises.and h.eventually_isFraming).and self_mem_nhdsWithin |>.exists
  obtain ⟨h3, h4⟩ := h1 hδ p q
  obtain ⟨b, hb⟩ := h4.exists_isFraming h3 (Q₀ := 𝒮.forms)
    (fun q hq => ((𝒮.isLinearMap hq).mk' _ ∘ₗ Submodule.subtype _).isLinear)
    fun u hu => 𝒮.eq_zero (fasterPart_le hu)
  exact ⟨b, h2 p q hb⟩

/-- **Framings exist.** -/
theorem exists_isFraming :
    ∃ b : Border X X, b.IsFraming (𝒮.endOperator A.1) 𝒮.space 𝒮.space 𝒮.forms := by
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm A.2.isTrajectory
  exact 𝒮.endOperator_eq A.1 ▸ (isFamily_pathOperator 𝒮 hK).exists_isFraming 0 ⊥

section Weight

variable {K : C(EReal × EReal, N.ZeroTerm)} (hK : hv.IsTrajectoryTerm A.2.isTrajectory K) {δ : ℝ}
  {U : Submodule ℝ X} {W : WeakSpaces U N.bundle.imaginaryPairs.cylinder.jets
    (Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 N.frame.cylinder.volume)}

omit 𝒮 in
private theorem slidingOperator_eq_of {p q : EReal} {c : ℝ →ᵇ N.ZeroTerm} (h : diagonal K p q = c)
    (δ : ℝ) : slidingOperator pairSymbol K δ p q = N.pairLine (c - .const ℝ (δ • .id ℝ _)) := by
  subst h
  exact slidingOperator_eq K δ p q

include hK

omit 𝒮 in
/-- The operator over the cylinder which orients a critical connection. -/
theorem slidingOperator_zero_bot (δ : ℝ) : slidingOperator pairSymbol K δ 0 ⊥ =
    N.pairLine (v.switch (N.term.limitTerm A.2.1) - .const ℝ (δ • .id ℝ _)) :=
  slidingOperator_eq_of (BoundedContinuousFunction.ext fun t => by
    rw [diagonal_apply, EReal.add_bot, add_zero]
    exact hK.apply_eq t ⊥) δ

omit 𝒮 in
private theorem realises_pairLine {D : X → X}
    (h : (slidingOperator pairSymbol K δ 0 ⊥).IsFredholm ∧
      W.Realises D (slidingOperator pairSymbol K δ 0 ⊥)) :
    W.Realises D (N.pairLine (v.switch (N.term.limitTerm A.2.1) - .const ℝ (δ • .id ℝ _))) ∧
      (N.pairLine (v.switch (N.term.limitTerm A.2.1) - .const ℝ (δ • .id ℝ _))).IsFredholm := by
  rw [slidingOperator_zero_bot hK] at h
  exact h.symm

variable {ε₀ : ℝ} {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction
  N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

omit 𝒮 in
private theorem isUnit_and_hasSign (hς : AreEndSigns v (Ioc 0 ε₀) ς) (hδ : δ ∈ Ioc 0 ε₀)
    (hs : W.HasSign (slidingOperator pairSymbol K δ 0 ⊥)
      ((ς δ (.inl A) (.inr A)).carried N.bundle.toPairJets (toPairs N.frame)) b s) :
    IsUnit s ∧ W.HasSign
      (N.pairLine (v.switch (N.term.limitTerm A.2.1) - .const ℝ (δ • .id ℝ _)))
      ((ς δ (.inl A) (.inr A)).carried N.bundle.toPairJets (toPairs N.frame)) b s := by
  rw [slidingOperator_zero_bot hK] at hs
  exact ⟨isUnit_of_hasSign (hς.orients_carried hδ (.inl A) (.inr A)) (pairLine_switch_mem δ) hs, hs⟩

end Weight

variable (𝒮 A) in
/-- **The operator which orients a critical connection** is realised for small weights. -/
theorem eventually_realises_endOperator : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ,
    (𝒮.fasterSpaces hδ).Realises (𝒮.endOperator A.1)
      (N.pairLine (v.switch (N.term.limitTerm A.2.1) - .const ℝ (δ • .id ℝ _))) := by
  refine (hv.exists_isTrajectoryTerm A.2.isTrajectory).elim fun K hK =>
    (isFamily_pathOperator 𝒮 hK).eventually_realises.mono fun δ h hδ => ?_
  have h1 := h hδ 0 ⊥
  have h2 := realises_pairLine hK h1
  exact (𝒮.endOperator_eq A.1).symm ▸ h2.1

variable {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hς : AreEndSigns v (Ioc 0 ε₀) ς)

include hl hε₀ hς

/-- **Framings have signs.** -/
theorem exists_hasSign (hb : b.IsFraming (𝒮.endOperator A.1) 𝒮.space 𝒮.space 𝒮.forms) :
    ∃ s, IsUnit s ∧ 𝒮.HasSign l (v.switch (N.term.limitTerm A.2.1))
      (fun ε => ς ε (.inl A) (.inr A)) b s := by
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm A.2.isTrajectory
  refine exists_isUnit_eventually ?_
  filter_upwards [hl ((isFamily_pathOperator 𝒮 hK).eventually_exists_hasSign (p := 0) (q := ⊥)
    (𝒮.endOperator_eq A.1 ▸ hb)), hl (Ioc_mem_nhdsGT hε₀)] with δ h hδ
  obtain ⟨s, hs⟩ := h hδ.1 _
  exact ⟨s, (isUnit_and_hasSign hK hς hδ hs).1, hδ.1, (isUnit_and_hasSign hK hς hδ hs).2⟩

/-- **The relative sign of framings** is the product of their signs. -/
theorem relSign_eq (hb : b.IsFraming (𝒮.endOperator A.1) 𝒮.space 𝒮.space 𝒮.forms)
    (hb' : b'.IsFraming (𝒮.endOperator A.1) 𝒮.space 𝒮.space 𝒮.forms)
    (hs : 𝒮.HasSign l (v.switch (N.term.limitTerm A.2.1)) (fun ε => ς ε (.inl A) (.inr A)) b s)
    (hs' : 𝒮.HasSign l (v.switch (N.term.limitTerm A.2.1)) (fun ε => ς ε (.inl A) (.inr A))
      b' s') : relSign (𝒮.endOperator A.1) 𝒮.space 𝒮.space 𝒮.forms b b' = s * s' := by
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm A.2.isTrajectory
  obtain ⟨δ, ⟨⟨_, hs⟩, ⟨_, hs'⟩⟩, h1, hδ⟩ := ((hs.and hs').and
    (((isFamily_pathOperator 𝒮 hK).eventually_realises.and
      (Ioc_mem_nhdsGT hε₀)).filter_mono hl)).exists
  rw [endOperator_eq] at hb hb' ⊢
  exact relSign_eq_mul_of_hasSign fasterPart_le (realises_pairLine hK (h1 hδ.1 0 ⊥))
    (hς.orients_carried hδ (.inl A) (.inr A)) (pairLine_switch_mem δ)
    (fun q hq => ((𝒮.isLinearMap hq).mk' _ ∘ₗ Submodule.subtype _).isLinear) hb hb' hs hs'

end SlowOperators

end FurtherProofs.Orbifold
