/-
Signs of the operators over the cylinder which orient critical connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedLabels
import Mathlib.Algebra.Group.Action.Sum

/-!
# Signs with a small weight

A critical connection is oriented by an operator over the cylinder which is its extended Hessian at
late times and the complex linear part of the extended Hessian at early times.  With a small weight
these operators have regular ends.  Signs of operators over the cylinder in normal form are
continued to these operators.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.EndLabel`: the ends of these operators.
* `FurtherProofs.Orbifold.SliceDatum.AreEndSigns`: signs for small weights.
* `FurtherProofs.Orbifold.SliceDatum.AreContinuedSigns`: they continue the signs without a weight.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.LabelSigns.IsNormal.exists_areContinuedSigns`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (BorderFunction ImaginaryForm IsGlueing IsMultiple IsNormalLine OrientsMoving
  Pieces complexSigns)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} (v : N.UnitForm)

variable (N) in
/-- **The ends** of the operators which orient critical connections: a critical connection with its
extended Hessian, or with the complex linear part of this operator. -/
abbrev EndLabel : Type _ := {B // N.term.IsCritical B} ⊕ {B // N.term.IsCritical B}

/-- The term of an end with the weight `exp (ε t)`. -/
def endTerm (ε : ℝ) : N.EndLabel → N.ZeroTerm :=
  Sum.elim (fun B => N.term.limitTerm B.2.1 - ε • .id ℝ _)
    fun B => v.complexPart (N.term.limitTerm B.2.1) - ε • .id ℝ _

/-- The operators over the cylinder with the late end `s`, the early end `t` and the weight
`exp (ε t)`. -/
def endLines (ε : ℝ) (s t : N.EndLabel) : Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
  N.lines (-1) (endTerm v ε s) (endTerm v ε t)

/-- The signs `ς` of the operators with the weights `exp (ε t)`, for `ε` in `𝒲`, are in normal form
and do not jump. -/
structure AreEndSigns (𝒲 : Set ℝ) (ς : ℝ → N.EndLabel → N.EndLabel →
    BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) : Prop where
  isInvertible {ε : ℝ} : ε ∈ 𝒲 → ∀ s, (N.line (.const ℝ (endTerm v ε s))).IsInvertible
  isNormalLine {ε : ℝ} : ε ∈ 𝒲 → IsNormalLine atTop
    (fun a : Ioi (0 : ℝ) => N.cuts (-1) (by norm_num) a) (endLines v ε) N.conjugateJets
    N.conjugateLp (range .inr) (fun _ _ => complexSigns v.jetStructure v.lpStructure) (ς ε)
  orientsMoving (s t : N.EndLabel) : ∃ D, OrientsMoving D (fun ε : 𝒲 => endLines v ε s t)
    fun ε => ς ε s t

/-- The signs `ς` with the weights `exp (ε t)`, for `ε ≤ ε₀`, continue the signs `σ`. -/
structure AreContinuedSigns {v : N.UnitForm} (σ : LabelSigns v) (ε₀ : ℝ)
    (ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) : Prop where
  pos : 0 < ε₀
  areEndSigns : AreEndSigns v (Ioc 0 ε₀) ς
  orientsMoving (X Y : {B // N.term.IsCritical B}) : ∃ D, OrientsMoving D
    (fun ε : Icc 0 ε₀ => endLines v ε (.inl X) (.inl Y)) fun ε => ς ε (.inl X) (.inl Y)
  isMultiple (X Y : {B // N.term.IsCritical B}) :
    IsMultiple 1 (endLines v 0 (.inl X) (.inl Y)) (σ (.inl X) (.inl Y)) (ς 0 (.inl X) (.inl Y))
  /-- The signs for a complex linear early end are continued while this end does not move. -/
  exists_orientsMoving {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) (X : {B // N.term.IsCritical B})
    {C : ComplexTerm v} (hC : C.1 = endTerm v ε (.inr X)) :
    ∃ τ : ℝ → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume),
      (∃ D, OrientsMoving D (fun δ : Icc 0 ε₀ => N.lines (-1) (endTerm v δ (.inl X)) C.1)
        fun δ => τ δ) ∧
      IsMultiple 1 (N.lines (-1) (endTerm v 0 (.inl X)) C.1) (σ (.inl X) (.inr C)) (τ 0) ∧
      IsMultiple 1 (endLines v ε (.inl X) (.inr X)) (τ ε) (ς ε (.inl X) (.inr X))

section Same

variable {ι 𝓛 A L Γ : Type*} {l : Filter ι} [l.NeBot] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CompleteSpace A] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [Group Γ]
  [MulAction Γ 𝓛] {Y : ι → ι → Pieces A L (A × A) (L × L)} {𝒟 : 𝓛 → 𝓛 → Set (A →L[ℝ] L)}
  {a : Γ →* A ≃L[ℝ] A} {b : Γ →* L ≃L[ℝ] L} {C : Set 𝓛} {τ : BorderFunction A L}
  {σ : 𝓛 → 𝓛 → BorderFunction A L}

/-- Two given limits with the same operators have the same signs. -/
private theorem isMultiple_of_eq (h : IsNormalLine l Y 𝒟 a b C (fun _ _ => τ) σ) {s t t' : 𝓛}
    (ht : t ∈ C) (ht' : t' ∈ C) (hst : 𝒟 s t' = 𝒟 s t) (htt : 𝒟 t t' = 𝒟 t t)
    (hG : ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 s t) (𝒟 s t) (𝒟 t t)) :
    IsMultiple 1 (𝒟 s t) (σ s t) (σ s t') := by
  obtain ⟨i, h1, h2, h3⟩ := ((h.multiplies s t t).and ((h.multiplies s t t').and hG)).exists
  obtain ⟨c, hc, h4⟩ := (h.orients s t).exists_isMultiple (hst ▸ h.orients s t') h3.whole
  have h5 : IsMultiple 1 (𝒟 t t) (σ t t) (σ t t') := fun p q S hS i => by
    have h6 := h.eq_given ht ht S hS i
    have h7 := h.eq_given ht ht' S (htt ▸ hS) i
    linarith
  rw [hst, htt] at h2
  have h6 := h3.multiplies_unique (h.orients s t) (htt ▸ h.orients t t')
    (h3.multiplies_of_isMultiple h1 h4 (.refl _ _) h5 (one_mul 1) (one_mul 1)) h2
  have h7 : c = 1 := by linear_combination h6
  rwa [h7] at h4

end Same

private theorem mul_sub_smul_one_sub {R : Type*} [Ring R] [Algebra ℝ R] {p b q : R}
    (h : p * b - b * p = q) (δ : ℝ) : p * (b - δ • 1) - (b - δ • 1) * p = q := by
  simp [mul_sub, sub_mul, h]

private theorem add_neg_smul_one {R : Type*} [Ring R] [Algebra ℝ R] (b : R) (δ : ℝ) :
    b + -δ • 1 = b - δ • 1 := by
  rw [neg_smul, ← sub_eq_add_neg]

/-- Signs for positive parameters and given signs for the parameter zero do not jump if they agree
with signs which do not jump. -/
private theorem orientsMoving_of_isMultiple {A L : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) {𝒟 : ℝ → Set (A →L[ℝ] L)} {D : Icc 0 ε₀ → A →L[ℝ] L} {D' : Ioc 0 ε₀ → A →L[ℝ] L}
    {σ : Icc 0 ε₀ → BorderFunction A L} {τ : ℝ → BorderFunction A L}
    (hσ : OrientsMoving D (fun ε => 𝒟 ε) σ)
    (hτ : OrientsMoving D' (fun ε : Ioc 0 ε₀ => 𝒟 ε) fun ε => τ ε)
    (h₀ : IsMultiple 1 (𝒟 0) (σ ⟨0, left_mem_Icc.2 hε₀.le⟩) (τ 0))
    (h₁ : IsMultiple 1 (𝒟 ε₀) (σ ⟨ε₀, right_mem_Icc.2 hε₀.le⟩) (τ ε₀)) :
    OrientsMoving D (fun ε : Icc 0 ε₀ => 𝒟 ε) fun ε => τ ε := by
  refine hσ.congr fun ⟨ε, hε⟩ => ?_
  rcases hε.1.eq_or_lt with rfl | h
  · exact h₀
  · have : PreconnectedSpace (Ioc 0 ε₀) := Subtype.preconnectedSpace isPreconnected_Ioc
    have h1 := hσ.comap (f := fun ε : Ioc 0 ε₀ => (⟨ε, ε.2.1.le, ε.2.2⟩ : Icc 0 ε₀))
      (by fun_prop)
    exact h1.isMultiple (hτ.of_isMoving h1.toIsMoving) (z₀ := ⟨ε₀, right_mem_Ioc.2 hε₀⟩) h₁
      ⟨ε, h, hε.2⟩

variable {v}

/-- Gauge transformations carry the terms along. -/
private theorem conjugateTerm_endTerm (ε : ℝ) (g : N.bundle.gaugeGroup) (s : N.EndLabel) :
    conjugateTerm g (endTerm v ε s) = endTerm v ε (g • s) := by
  rcases s with B | B
  · exact (conjugateTerm_sub_smul g _ ε).trans
      (congrArg (· - ε • .id ℝ _) (conjugateTerm_limitTerm g B))
  · exact (conjugateTerm_sub_smul g _ ε).trans (congrArg (· - ε • .id ℝ _)
      ((v.conjugateTerm_complexPart g _).trans
        (congrArg v.complexPart (conjugateTerm_limitTerm g B))))

private theorem continuous_endTerm (s : N.EndLabel) : Continuous fun ε => endTerm v ε s := by
  rcases s with B | B <;> exact continuous_const.sub (continuous_id.smul continuous_const)

/-- The complex linear ends. -/
theorem line_endTerm_comp_jetStructure (ε : ℝ) (B : {B // N.term.IsCritical B}) :
    N.line (.const ℝ (endTerm v ε (.inr B))) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (endTerm v ε (.inr B))) :=
  v.line_comp_jetStructure_iff.2 (mul_sub_smul_one_sub (v.product_comp_complexPart _) ε)

/-- Complex linear parts are isomorphisms with a small weight. -/
private theorem exists_isInvertible_inr [Finite N.CriticalClass] (v : N.UnitForm) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ B : {B // N.term.IsCritical B},
      (N.line (.const ℝ (endTerm v ε (.inr B)))).IsInvertible := by
  have h1 (B : {B // N.term.IsCritical B}) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (N.line (.const ℝ (endTerm v ε (.inr B)))).IsInvertible := by
    have h2 := eventually_isInvertible_line (v.inner_complexPart (N.term.inner_limitTerm B.2.1))
    have h3 : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_neg.tendsto' 0 0 neg_zero).mono_left
        nhdsWithin_le_nhds), eventually_nhdsWithin_of_forall fun ε hε => neg_ne_zero.2 hε.ne'⟩
    filter_upwards [h3.eventually h2] with ε hε
    exact (congrArg (fun β : N.ZeroTerm => (N.line (.const ℝ β)).IsInvertible)
      (add_neg_smul_one _ ε)).mp hε
  exact mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_forall_isCritical h1 fun ε g B h =>
    conjugateTerm_endTerm ε g (.inr B) ▸ isInvertible_line_conjugateTerm g h)

variable (v) in
/-- The limits of `Label`, whose complex linear terms do not move, and the complex linear ends. -/
private abbrev MovingLabel : Type _ := Label v ⊕ {B // N.term.IsCritical B}

/-- The terms of these limits for the weight `exp (ε t)`. -/
private def movingTerm (ε : ℝ) : MovingLabel v → N.ZeroTerm :=
  Sum.elim (Label.weightedTerm ε) fun B => endTerm v ε (.inr B)

private theorem continuous_movingTerm (s : MovingLabel v) : Continuous fun ε => movingTerm ε s := by
  rcases s with s | B
  · exact s.continuous_weightedTerm
  · exact continuous_endTerm (.inr B)

private theorem conjugateTerm_movingTerm (ε : ℝ) (g : N.bundle.gaugeGroup) (s : MovingLabel v) :
    conjugateTerm g (movingTerm ε s) = movingTerm ε (g • s) := by
  rcases s with s | B
  · exact Label.conjugateTerm_weightedTerm ε g s
  · exact conjugateTerm_endTerm ε g (.inr B)

variable (v) in
/-- The limits which are complex linear. -/
private def complexLabel : ComplexTerm v ⊕ {B // N.term.IsCritical B} → MovingLabel v :=
  Sum.map .inr id

/-- Signs in normal form are continued to small weights, together with the complex linear ends. -/
private theorem LabelSigns.IsNormal.exists_signs [Finite N.CriticalClass] (hN : N.term.IsRegular)
    {v : N.UnitForm} {σ : LabelSigns v} (hσ : σ.IsNormal) :
    ∃ ε₀ > 0, ∃ ς : ℝ → MovingLabel v → MovingLabel v →
        BorderFunction N.bundle.cylinder.imaginaryForms.jets
          (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume),
      (∀ ε ∈ Ioc 0 ε₀, (∀ s : MovingLabel v, (N.line (.const ℝ (movingTerm ε s))).IsInvertible) ∧
        IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) (by norm_num) a)
          (fun s t => N.lines (-1) (movingTerm ε s) (movingTerm ε t)) N.conjugateJets N.conjugateLp
          (range (complexLabel v)) (fun _ _ => complexSigns v.jetStructure v.lpStructure) (ς ε)) ∧
      (∀ s t : MovingLabel v, ∃ D, OrientsMoving D (fun ε : Ioc 0 ε₀ =>
        N.lines (-1) (movingTerm ε s) (movingTerm ε t)) fun ε => ς ε s t) ∧
      ∀ s t : Label v, (∃ D, OrientsMoving D (fun ε : Icc 0 ε₀ =>
          N.lines (-1) (s.weightedTerm ε) (t.weightedTerm ε)) fun ε => ς ε (.inl s) (.inl t)) ∧
        IsMultiple 1 (N.lines (-1) (s.weightedTerm 0) (t.weightedTerm 0)) (σ s t)
          (ς 0 (.inl s) (.inl t)) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_isInvertible_line hN v
  obtain ⟨ε₂, hε₂, h2⟩ := exists_isInvertible_inr v
  obtain ⟨ε₀, hε₀, h3, h4⟩ : ∃ ε₀ > 0, ε₀ ≤ ε₁ ∧ ε₀ ≤ ε₂ :=
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min_le_left _ _, min_le_right _ _⟩
  have hi (ε : ℝ) (hε : ε ∈ Ioc 0 ε₀) (s : MovingLabel v) :
      (N.line (.const ℝ (movingTerm ε s))).IsInvertible := by
    rcases s with s | B
    · exact h1 ε ⟨hε.1.le, hε.2.trans h3⟩ s
    · exact h2 ε ⟨hε.1, hε.2.trans h4⟩ B
  obtain ⟨ς₁, k1, k2, k3⟩ := exists_weightedSigns (by norm_num) hε₀.le
    (fun δ hδ => h1 δ ⟨hδ.1, hδ.2.trans h3⟩) hσ
  let m : MovingLabel v → Label v := Sum.elim id fun B =>
    .inr ⟨endTerm v ε₀ (.inr B), hi ε₀ (right_mem_Ioc.2 hε₀) (.inr B),
      line_endTerm_comp_jetStructure ε₀ B⟩
  have hm (g : N.bundle.gaugeGroup) (s) : m (g • s) = g • m s := by
    rcases s with s | B
    · rfl
    · exact congrArg Sum.inr (Subtype.ext (conjugateTerm_endTerm ε₀ g (.inr B)).symm)
  have hm' (s) : (m s).weightedTerm ε₀ = movingTerm ε₀ s := by
    rcases s with s | B <;> rfl
  have k4 := (k1 ⟨ε₀, right_mem_Icc.2 hε₀.le⟩).comap hm (C' := range (complexLabel v))
    (mapsTo_range_iff.2 (Sum.rec (fun C => ⟨C, rfl⟩) fun B => ⟨_, rfl⟩))
  simp only [hm'] at k4
  have : SimplyConnectedSpace (Ioc 0 ε₀) :=
    haveI := (convex_Ioc 0 ε₀).contractibleSpace ⟨ε₀, right_mem_Ioc.2 hε₀⟩
    inferInstance
  have : LocallyPathConnectedSpace (Ioc 0 ε₀) := (convex_Ioc 0 ε₀).locallyPathConnectedSpace
  obtain ⟨ς₂, l1, l2, l3⟩ := exists_movingSigns (by norm_num)
    (β := fun (ε : Ioc 0 ε₀) s => movingTerm ε s)
    (fun s => (continuous_movingTerm s).comp continuous_subtype_val) (fun ε => hi ε ε.2)
    (fun ε => conjugateTerm_movingTerm ε.1) (C := range (complexLabel v))
    (fun ε => forall_mem_range.2 (Sum.rec (fun C => C.2.2)
      fun B => line_endTerm_comp_jetStructure ε.1 B))
    (z₀ := ⟨ε₀, right_mem_Ioc.2 hε₀⟩) k4
  let ς (ε : ℝ) : MovingLabel v → MovingLabel v →
      BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
    if h : ε ∈ Ioc 0 ε₀ then ς₂ ⟨ε, h⟩
    else fun s t => ς₁ ⟨0, left_mem_Icc.2 hε₀.le⟩ (m s) (m t)
  have hς (ε : Ioc 0 ε₀) : ς ε = ς₂ ε := dif_pos ε.2
  have hς₀ : ς 0 = fun s t => ς₁ ⟨0, left_mem_Icc.2 hε₀.le⟩ (m s) (m t) :=
    dif_neg left_notMem_Ioc
  have hς₂ (s t : MovingLabel v) : ∃ D, OrientsMoving D (fun ε : Ioc 0 ε₀ =>
      N.lines (-1) (movingTerm ε s) (movingTerm ε t)) fun ε => ς ε s t := by
    simp only [hς]
    exact l3 s t
  refine ⟨ε₀, hε₀, ς, fun ε hε => ⟨hi ε hε, ?_⟩, hς₂, fun s t => ⟨?_, ?_⟩⟩
  · rw [hς ⟨ε, hε⟩]
    exact l1 ⟨ε, hε⟩
  · obtain ⟨D, hD⟩ := k3 s t
    obtain ⟨D', hD'⟩ := hς₂ (.inl s) (.inl t)
    refine ⟨D, orientsMoving_of_isMultiple hε₀
      (𝒟 := fun ε => N.lines (-1) (s.weightedTerm ε) (t.weightedTerm ε))
      (τ := fun ε => ς ε (.inl s) (.inl t)) hD hD' ?_ ?_⟩
    · rw [hς₀]
      exact .refl _ _
    · rw [hς ⟨ε₀, right_mem_Ioc.2 hε₀⟩]
      exact l2 (.inl s) (.inl t)
  · rw [hς₀, Label.weightedTerm_zero, Label.weightedTerm_zero]
    exact k2 s t

/-- A complex linear end has the signs of its term. -/
private theorem isMultiple_inr {ε : ℝ}
    (hi : ∀ s : MovingLabel v, (N.line (.const ℝ (movingTerm ε s))).IsInvertible)
    {ς : MovingLabel v → MovingLabel v → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (h : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) (by norm_num) a)
      (fun s t => N.lines (-1) (movingTerm ε s) (movingTerm ε t)) N.conjugateJets N.conjugateLp
      (range (complexLabel v)) (fun _ _ => complexSigns v.jetStructure v.lpStructure) ς)
    (X : {B // N.term.IsCritical B}) {C : ComplexTerm v} (hC : C.1 = endTerm v ε (.inr X)) :
    IsMultiple 1 (endLines v ε (.inl X) (.inr X)) (ς (.inl (.inl X)) (.inl (.inr C)))
      (ς (.inl (.inl X)) (.inr X)) := by
  have e : movingTerm (v := v) ε (.inr X) = movingTerm ε (.inl (.inr C)) := hC.symm
  have h1 (a : Ioi (0 : ℝ)) := isGlueing_lines (ε := -1) (by norm_num) hi (a : ℝ) (.inl (.inl X))
    (.inl (.inr C)) (.inl (.inr C))
  have h2 := isMultiple_of_eq h (s := .inl (.inl X)) (t := .inl (.inr C)) (t' := .inr X)
    ⟨.inl C, rfl⟩ ⟨.inr X, rfl⟩ (congrArg (N.lines (-1) _) e) (congrArg (N.lines (-1) _) e)
      (.of_forall h1)
  have e' : endLines v ε (.inl X) (.inr X) = N.lines (-1) (movingTerm (v := v) ε (.inl (.inl X)))
      (movingTerm (v := v) ε (.inl (.inr C))) := congrArg (N.lines (-1) _) e
  rw [e']
  exact h2

/-- **Signs with a small weight.**  They are continued from the signs without a weight. -/
theorem LabelSigns.IsNormal.exists_areContinuedSigns [Finite N.CriticalClass]
    (hN : N.term.IsRegular) {v : N.UnitForm} {σ : LabelSigns v} (hσ : σ.IsNormal) :
    ∃ ε₀ ς, AreContinuedSigns σ ε₀ ς := by
  obtain ⟨ε₀, hε₀, ς, h1, h2, h3⟩ := hσ.exists_signs hN
  let j : N.EndLabel → MovingLabel v := Sum.map .inl id
  have hj (g : N.bundle.gaugeGroup) (s) : j (g • s) = g • j s := by
    rcases s with B | B <;> rfl
  have hj' (ε : ℝ) (s) : movingTerm ε (j s) = endTerm v ε s := by
    rcases s with B | B <;> rfl
  refine ⟨ε₀, fun ε s t => ς ε (j s) (j t), hε₀, ⟨fun {ε} hε s => hj' ε s ▸ (h1 ε hε).1 (j s),
    fun {ε} hε => ?_, fun s t => ?_⟩, fun X Y => (h3 (.inl X) (.inl Y)).1,
    fun X Y => (h3 (.inl X) (.inl Y)).2, fun {ε} hε X C hC => ?_⟩
  · have h4 := (h1 ε hε).2.comap hj (C' := range .inr) (mapsTo_range_iff.2 fun B => ⟨.inr B, rfl⟩)
    simp only [hj'] at h4
    exact h4
  · have h4 := h2 (j s) (j t)
    simp only [hj'] at h4
    exact h4
  · obtain ⟨h4, h5⟩ := h3 (.inl X) (.inr C)
    exact ⟨fun δ => ς δ (.inl (.inl X)) (.inl (.inr C)), h4, h5,
      isMultiple_inr (h1 ε hε).1 (h1 ε hε).2 X hC⟩

/-- There are signs for all small weights. -/
theorem LabelSigns.IsNormal.exists_areEndSigns [Finite N.CriticalClass] (hN : N.term.IsRegular)
    {v : N.UnitForm} {σ : LabelSigns v} (hσ : σ.IsNormal) : ∃ ε₀ > 0, ∃ ς,
      AreEndSigns v (Ioc 0 ε₀) ς ∧ ∀ X Y : {B // N.term.IsCritical B}, (∃ D, OrientsMoving D
        (fun ε : Icc 0 ε₀ => endLines v ε (.inl X) (.inl Y)) fun ε => ς ε (.inl X) (.inl Y)) ∧
          IsMultiple 1 (endLines v 0 (.inl X) (.inl Y)) (σ (.inl X) (.inl Y))
            (ς 0 (.inl X) (.inl Y)) := by
  obtain ⟨ε₀, ς, h⟩ := hσ.exists_areContinuedSigns hN
  exact ⟨ε₀, h.pos, ς, h.areEndSigns, fun X Y => ⟨h.orientsMoving X Y, h.isMultiple X Y⟩⟩

end FurtherProofs.Orbifold.SliceDatum
