/-
Weights for the signs over the cylinder over a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Solvable
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineLimits

/-!
# Limits with a small weight over orbifolds

With the weight `exp (δ t)` over the cylinder over a slice the limit of the linearised equation at a
critical connection moves by `δ`.  For small `δ` the operators with these limits stay invertible, so
the signs in normal form are continued to them.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.LabelSigns`: signs for all pairs of limits.
* `FurtherProofs.Orbifold.SliceDatum.LabelSigns.IsNormal`: signs in normal form.
* `FurtherProofs.Orbifold.SliceDatum.Label.weightedTerm δ`: the terms of the limits.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_forall_isInvertible_line`: small weights.
* `FurtherProofs.Orbifold.SliceDatum.exists_weightedSigns`: **the signs are continued** to small
  weights.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace Quaternion
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsMultiple IsNormalLine OrientsMoving complexSigns
  inner_hessianMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

private theorem inner_sub_smul_id {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    {β : C →L[ℝ] C} (hβ : ∀ x y, ⟪β x, y⟫ = ⟪x, β y⟫) (δ : ℝ) (x y : C) :
    ⟪(β - δ • .id ℝ C) x, y⟫ = ⟪x, (β - δ • .id ℝ C) y⟫ := by
  simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hβ]

section Slice

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T} (S : SliceTerm F)
  {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)

/-- The part of order zero of a perturbed Hessian is symmetric. -/
theorem SliceTerm.inner_limitTerm (x y : Completion (SmoothSection F.imaginaryPairs)) :
    ⟪S.limitTerm hA x, y⟫ = ⟪x, S.limitTerm hA y⟫ := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u w =>
    rw [S.limitTerm_coe, S.limitTerm_coe, Completion.inner_coe, Completion.inner_coe]
    exact ((S.isSymmetric_hessian hA).sub (F.isParallelSymbol_imaginaryPairs.isSymmetric_operator
      fun i p q => inner_hessianMap i p.1 q.1)) u w

/-- A bound below for the Hessian is one with a small weight. -/
private theorem SliceTerm.mul_norm_le {c δ : ℝ} (hδ : δ ∈ Icc 0 (c / 2))
    {u : SmoothSection F.imaginaryPairs} (hu : c * ‖u‖ ≤ ‖S.hessian hA u‖) :
    c / 2 * ‖u‖ ≤ ‖(F.isParallelSymbol_imaginaryPairs.operator u :
      Completion (SmoothSection F.imaginaryPairs)) + (S.limitTerm hA - δ • .id ℝ _) u‖ := by
  have h1 : (F.isParallelSymbol_imaginaryPairs.operator u :
      Completion (SmoothSection F.imaginaryPairs)) + (S.limitTerm hA - δ • .id ℝ _) u =
        (S.hessian hA u - δ • u : SmoothSection F.imaginaryPairs) := by
    change _ + (S.limitTerm hA u - δ • (u : Completion _)) = _
    rw [S.limitTerm_coe, ← Completion.coe_smul, ← Completion.coe_sub, ← Completion.coe_add]
    exact congrArg _ (by abel)
  have h2 := norm_sub_norm_le (S.hessian hA u) (δ • u)
  have h3 : ‖δ • u‖ ≤ c / 2 * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.1]
    exact mul_le_mul_of_nonneg_right hδ.2 (norm_nonneg u)
  rw [h1, Completion.norm_coe]
  linarith

end Slice

namespace SliceDatum

variable {N : SliceDatum I} {v : N.UnitForm}

/-- Signs of the operators over the cylinder, for all pairs of limits. -/
abbrev LabelSigns (v : N.UnitForm) : Type _ := Label v → Label v →
  BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)

/-- The signs `σ` are in normal form for the complex structure of `v`. -/
def LabelSigns.IsNormal (σ : LabelSigns v) : Prop :=
  IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) (by norm_num) a)
    (fun s t : Label v => N.lines (-1) s.term t.term) N.conjugateJets N.conjugateLp (range .inr)
    (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ

/-- The terms of the limits for the weight `exp (δ t)`.  Complex linear limits do not move. -/
def Label.weightedTerm (δ : ℝ) : Label v → N.ZeroTerm :=
  Sum.elim (fun B => N.term.limitTerm B.2.1 - δ • .id ℝ _) Subtype.val

theorem Label.weightedTerm_zero (s : Label v) : s.weightedTerm 0 = s.term := by
  rcases s with B | β
  · change N.term.limitTerm B.2.1 - (0 : ℝ) • ContinuousLinearMap.id ℝ _ = N.term.limitTerm B.2.1
    rw [zero_smul, sub_zero]
  · rfl

/-- Gauge transformations carry the terms along. -/
theorem Label.conjugateTerm_weightedTerm (δ : ℝ) (g : N.bundle.gaugeGroup) (s : Label v) :
    conjugateTerm g (s.weightedTerm δ) = Label.weightedTerm δ (g • s) := by
  rcases s with B | β
  · exact (conjugateTerm_sub_smul g _ δ).trans
      (congrArg (· - δ • .id ℝ _) (conjugateTerm_limitTerm g B))
  · rfl

/-- The terms depend continuously on the weight. -/
theorem Label.continuous_weightedTerm (s : Label v) :
    Continuous fun δ => s.weightedTerm δ := by
  rcases s with B | β
  · exact continuous_const.sub (continuous_id.smul continuous_const)
  · exact continuous_const

/-- Gauge transformations keep regular terms. -/
theorem isInvertible_line_conjugateTerm (g : N.bundle.gaugeGroup) {β : N.ZeroTerm}
    (h : (N.line (.const ℝ β)).IsInvertible) :
    (N.line (.const ℝ (conjugateTerm g β))).IsInvertible := by
  rw [line_eq_conjugate g (c := .const ℝ β) (c' := .const ℝ (conjugateTerm g β))
    fun _ => carriesTerm_conjugateTerm g β]
  exact .comp ⟨_, rfl⟩ (h.comp ⟨_, rfl⟩)

/-- What holds eventually at each critical connection, and is kept by gauge transformations, holds
eventually at all critical connections. -/
theorem eventually_forall_isCritical [Finite N.CriticalClass] {α : Type*} {l : Filter α}
    {p : α → {B // N.term.IsCritical B} → Prop} (h : ∀ B, ∀ᶠ a in l, p a B)
    (hp : ∀ a (g : N.bundle.gaugeGroup) B, p a B → p a (g • B)) : ∀ᶠ a in l, ∀ B, p a B := by
  filter_upwards [eventually_all.2 fun s : N.CriticalClass => h s.out] with a ha B
  obtain ⟨u, hu, h1⟩ : N.bundle.IsGaugeEquivalent (⟦B⟧ : N.CriticalClass).out.1 B.1 :=
    Quotient.exact (Quotient.out_eq (⟦B⟧ : N.CriticalClass))
  have h2 : (⟨u, hu⟩ : N.bundle.gaugeGroup)⁻¹ • (⟦B⟧ : N.CriticalClass).out = B :=
    Subtype.ext <| by
      show N.bundle.gaugeTransform ((⟨u, hu⟩ : N.bundle.gaugeGroup)⁻¹⁻¹).1 _ = _
      rw [inv_inv]
      exact h1
  exact h2 ▸ hp a _ _ (ha ⟦B⟧)

/-- **Small weights** keep all critical connections regular. -/
theorem exists_forall_isInvertible_line [Finite N.CriticalClass] (hN : N.term.IsRegular)
    (v : N.UnitForm) : ∃ δ₀ > 0, ∀ δ ∈ Icc 0 δ₀, ∀ s : Label v,
      (N.line (.const ℝ (s.weightedTerm δ))).IsInvertible := by
  have h1 (B : {B // N.term.IsCritical B}) : ∀ᶠ δ in 𝓝[≥] (0 : ℝ),
      (N.line (.const ℝ (Label.weightedTerm δ (.inl B : Label v)))).IsInvertible := by
    obtain ⟨-, c, hc, h⟩ :=
      (SliceTerm.solvableOperator_hessian (S := N.term) B.2.1).exists_gap (hN B.1 B.2)
    filter_upwards [Icc_mem_nhdsGE (half_pos hc)] with δ hδ
    exact isInvertible_line_of_mul_norm_le (inner_sub_smul_id (N.term.inner_limitTerm B.2.1) δ)
      (half_pos hc) fun u => N.term.mul_norm_le B.2.1 hδ (h u)
  obtain ⟨δ₀, hδ₀, h2⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (eventually_forall_isCritical h1
    fun δ g B h => Label.conjugateTerm_weightedTerm (v := v) δ g (.inl B) ▸
      isInvertible_line_conjugateTerm g h)
  refine ⟨δ₀, hδ₀, fun δ hδ s => ?_⟩
  rcases s with B | β
  · exact h2 hδ B
  · exact β.2.1

/-- **The signs in normal form are continued to small weights.** -/
theorem exists_weightedSigns {ε : ℝ} (hε : ε * ε = 1) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (h : ∀ δ ∈ Icc 0 δ₀, ∀ s : Label v, (N.line (.const ℝ (s.weightedTerm δ))).IsInvertible)
    {σ : LabelSigns v}
    (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
      (fun s t : Label v => N.lines ε s.term t.term) N.conjugateJets N.conjugateLp (range .inr)
      (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ) :
    ∃ ς : Icc 0 δ₀ → LabelSigns v,
      (∀ δ : Icc 0 δ₀, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts ε hε a)
        (fun s t : Label v => N.lines ε (s.weightedTerm δ) (t.weightedTerm δ)) N.conjugateJets
        N.conjugateLp (range .inr) (fun _ _ => complexSigns v.jetStructure v.lpStructure) (ς δ)) ∧
      (∀ s t, IsMultiple 1 (N.lines ε s.term t.term) (σ s t) (ς ⟨0, left_mem_Icc.2 hδ₀⟩ s t)) ∧
      ∀ s t, ∃ D, OrientsMoving D (fun δ : Icc 0 δ₀ => N.lines ε (s.weightedTerm δ)
        (t.weightedTerm δ)) fun δ => ς δ s t := by
  have : SimplyConnectedSpace (Icc 0 δ₀) :=
    haveI := (convex_Icc 0 δ₀).contractibleSpace ⟨0, left_mem_Icc.2 hδ₀⟩
    inferInstance
  have : LocallyPathConnectedSpace (Icc 0 δ₀) := (convex_Icc 0 δ₀).locallyPathConnectedSpace
  have e : (Label.term : Label v → N.ZeroTerm) = Label.weightedTerm 0 :=
    funext fun s => s.weightedTerm_zero.symm
  rw [e] at hσ ⊢
  exact exists_movingSigns hε (β := fun (δ : Icc 0 δ₀) (s : Label v) => s.weightedTerm δ)
    (fun s => s.continuous_weightedTerm.comp continuous_subtype_val) (fun δ => h δ δ.2)
    (fun δ => Label.conjugateTerm_weightedTerm δ) (z₀ := ⟨0, left_mem_Icc.2 hδ₀⟩)
    (fun _ => forall_mem_range.2 fun β => β.2.2) hσ

end SliceDatum

end FurtherProofs.Orbifold
