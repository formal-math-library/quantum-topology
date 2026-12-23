/-
Coherent signs of operators over a line which are given by bounded operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Glueing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BoundedBelow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KeptLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SignedLines
import Mathlib.Analysis.Convex.Contractible

/-!
# Coherent signs of operators with a Green operator

The operators `1 + b R` over a line have coherent signs.  These signs are continued while the limits
of the terms and the Green operator `R` move.  It is enough that the operators are bounded below
along the path.

## Main definitions

* `FurtherProofs.InstantonKnot.greenHull σ R β₀ β₁`: operators with two limits, up to limits of
  operators of finite rank.
* `FurtherProofs.InstantonKnot.IsGreenLine hσ R β τ`: coherent signs.

## Main results

* `FurtherProofs.InstantonKnot.lineMap_mem_greenHull`: operators on a line through two operators.
* `FurtherProofs.InstantonKnot.IsGreen.id_add_comp_mem_greenHull`: operators whose limits are
  reached after `R`.
* `FurtherProofs.InstantonKnot.IsGreen.exists_isGreenLine`: coherent signs of operators `1 + b R`.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_orientsMoving`: **coherent signs are continued**
  over a simply connected space.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_moving`: they are continued along a path.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_moved_kept`: the signs of operators which move,
  and isomorphisms which keep them.
-/

open scoped ContDiff Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open AffineMap (lineMap lineMap_apply_module')
open FloerAnalysis (fibreMul)
open FurtherProofs.PropertyP (comp_mem_approximable mem_approximable_comp)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Hull

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- All comparable operators move along. -/
theorem IsMoving.hull {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
    {𝒟 : Z → Set (E →L[ℝ] F)} (h : IsMoving D 𝒟) : IsMoving D fun z => hull (𝒟 z) where
  continuous := h.continuous
  isOperatorClass z := (h.isOperatorClass z).hull
  add_mem := by
    rintro z T ⟨T₀, hT₀, hT⟩ z'
    exact ⟨_, h.add_mem hT₀ z', by rwa [add_sub_add_right_eq_sub]⟩

/-- Coherent signs of all comparable operators. -/
theorem IsSignedLine.exists_hull [CompleteSpace E] [CompleteSpace F] {ι 𝓛 : Type*} {l : Filter ι}
    [l.NeBot] {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    {σ : 𝓛 → 𝓛 → BorderFunction E F} (h : IsSignedLine l Y 𝒟 σ) :
    ∃ τ, IsSignedLine l Y (fun s t => InstantonKnot.hull (𝒟 s t)) τ ∧
      ∀ s t, IsMultiple 1 (𝒟 s t) (σ s t) (τ s t) := by
  choose τ hτ h1 using fun s t => (h.orients s t).exists_hull (h.isOperatorClass s t)
  refine ⟨τ, ⟨fun r s t => (h.isGlueing r s t).mono fun i hi => hi.hull, hτ, fun r s t => ?_⟩, h1⟩
  filter_upwards [h.isGlueing r s t, h.multiplies r s t] with i h2 h3
  exact h2.multiplies_hull h3 (hτ r t) (hτ r s) (hτ s t) (h1 r t) (h1 r s) (h1 s t)

end Hull

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {σ : ℝ} {𝓛 : Type*}

/-- The operators `1 + b R` with the limits `β₀` and `β₁`, up to limits of operators of finite
rank. -/
def greenHull (σ : ℝ) (R : SquarePaths H →L[ℝ] SquarePaths H) (β₀ β₁ : H →L[ℝ] H) :
    Set (SquarePaths H →L[ℝ] SquarePaths H) :=
  hull (greenOperators σ R β₀ β₁)

/-- Operators with terms on the line through two terms. -/
theorem greenOperator_lineMap (R : SquarePaths H →L[ℝ] SquarePaths H) (b b' : ℝ →ᵇ H →L[ℝ] H)
    (z : ℝ) : greenOperator R (lineMap b b' z) =
      lineMap (greenOperator R b) (greenOperator R b') z := by
  have h1 := greenOperator_sub R b (lineMap b b' z)
  rw [lineMap_apply_module', add_sub_cancel_right, map_smul, ContinuousLinearMap.smul_comp,
    ← greenOperator_sub, sub_eq_iff_eq_add] at h1
  rwa [lineMap_apply_module', lineMap_apply_module']

/-- Operators on the line through two operators have limits on the lines through the limits. -/
theorem lineMap_mem_greenHull {R T T' : SquarePaths H →L[ℝ] SquarePaths H}
    {β₀ β₁ β₀' β₁' : H →L[ℝ] H} (hT : T ∈ greenHull σ R β₀ β₁) (hT' : T' ∈ greenHull σ R β₀' β₁')
    (z : ℝ) : lineMap T T' z ∈ greenHull σ R (lineMap β₀ β₀' z) (lineMap β₁ β₁' z) := by
  obtain ⟨_, ⟨b, h₀, h₁, rfl⟩, hK⟩ := hT
  obtain ⟨_, ⟨b', h₀', h₁', rfl⟩, hK'⟩ := hT'
  refine ⟨_, ⟨lineMap b b' z, ?_, ?_, rfl⟩, ?_⟩
  · exact h₀.lineMap h₀' tendsto_const_nhds
  · exact h₁.lineMap h₁' tendsto_const_nhds
  · rw [greenOperator_lineMap, lineMap_apply_module', lineMap_apply_module', add_sub_add_comm,
      ← smul_sub, sub_sub_sub_comm]
    exact add_mem (Submodule.smul_mem _ z (sub_mem hK' hK)) hK

/-- Operators on a line through two operators are carried to such operators. -/
theorem comp_lineMap_mem_greenHull {R A B K L T : SquarePaths H →L[ℝ] SquarePaths H}
    {β₀ β₁ γ₀ γ₁ β₀' β₁' γ₀' γ₁' : H →L[ℝ] H} {z : ℝ} (hK : K ∈ greenHull σ R β₀ β₁)
    (hL : L ∈ greenHull σ R γ₀ γ₁) (hK' : B ∘L K ∘L A ∈ greenHull σ R β₀' β₁')
    (hL' : B ∘L L ∘L A ∈ greenHull σ R γ₀' γ₁')
    (hc : IsOperatorClass (greenHull σ R (lineMap β₀ γ₀ z) (lineMap β₁ γ₁ z)))
    (hT : T ∈ greenHull σ R (lineMap β₀ γ₀ z) (lineMap β₁ γ₁ z)) :
    B ∘L T ∘L A ∈ greenHull σ R (lineMap β₀' γ₀' z) (lineMap β₁' γ₁' z) := by
  obtain ⟨K₀, hK₀, h1⟩ := lineMap_mem_greenHull hK' hL' z
  have h2 : lineMap (B ∘L K ∘L A) (B ∘L L ∘L A) z = B ∘L lineMap K L z ∘L A := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp [lineMap_apply_module']
  have h3 := comp_mem_approximable B
    (mem_approximable_comp (hc.sub_mem (lineMap_mem_greenHull hK hL z) hT) A)
  refine ⟨K₀, hK₀, ?_⟩
  rw [h2] at h1
  convert add_mem h3 h1 using 1
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, sub_add_sub_cancel]

/-- **Operators whose limits are reached after `R`.**  The operator `B` need not act on each value,
but after `R` it differs little from the terms `b` off bounded intervals. -/
theorem IsGreen.id_add_comp_mem_greenHull {R B : SquarePaths H →L[ℝ] SquarePaths H} (hR : IsGreen R)
    {β₀ β₁ : H →L[ℝ] H} {b : ℝ →ᵇ H →L[ℝ] H} (h₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀))
    (h₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁))
    (hB : ∀ ε > 0, ∃ θ : ℝ →ᵇ ℝ, HasCompactSupport θ ∧
      ∀ f, ‖(B - fibreMul volume 2 b) (R f - cutPath θ 0 (R f))‖ ≤ ε * ‖f‖) :
    .id ℝ (SquarePaths H) + B ∘L R ∈ greenHull σ R β₀ β₁ := by
  refine ⟨_, ⟨b, h₀, h₁, rfl⟩, ?_⟩
  rw [greenOperator, add_sub_add_left_eq_sub, ← ContinuousLinearMap.sub_comp]
  refine (Submodule.isClosed_topologicalClosure _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨θ, hθ, h2⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨(B - fibreMul volume 2 b) ∘L cutPath θ 0 ∘L R,
    comp_mem_approximable _ (hR.mem_approximable hθ), ?_⟩
  rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le h2).trans_lt (half_lt_self hε)

/-- Coherent signs of the operators `1 + b R` with the limits `β s`. -/
structure IsGreenLine (hσ : σ * σ = 1) (R : SquarePaths H →L[ℝ] SquarePaths H)
    (β : 𝓛 → H →L[ℝ] H) (τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)) : Prop where
  isGreen : IsGreen R
  isInvertible (s : 𝓛) : (greenOperator R (.const ℝ (β s))).IsInvertible
  isSignedLine : IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
    (fun s t => greenHull σ R (β s) (β t)) τ

variable [CompleteSpace H] {hσ : σ * σ = 1} {R : SquarePaths H →L[ℝ] SquarePaths H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Coherent signs of the operators** `1 + b R` are continued to all comparable operators. -/
theorem IsGreen.exists_isGreenLine (hR : IsGreen R) {β : 𝓛 → H →L[ℝ] H}
    (hi : ∀ s, (greenOperator R (.const ℝ (β s))).IsInvertible)
    (h : IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
      (fun s t => greenOperators σ R (β s) (β t)) τ) :
    ∃ τ', IsGreenLine hσ R β τ' ∧
      ∀ s t, IsMultiple 1 (greenOperators σ R (β s) (β t)) (τ s t) (τ' s t) := by
  obtain ⟨τ', h1, h2⟩ := h.exists_hull
  exact ⟨τ', ⟨hR, hi, h1⟩, h2⟩

omit [CompleteSpace H] in
/-- Operators with constant terms depend continuously on them. -/
theorem continuous_greenOperator_const {Z : Type*} [TopologicalSpace Z]
    {R : Z → SquarePaths H →L[ℝ] SquarePaths H} (hR : Continuous R) {β : Z → H →L[ℝ] H}
    (hβ : Continuous β) : Continuous fun z => greenOperator (R z) (.const ℝ (β z)) := by
  have h1 : Continuous (BoundedContinuousFunction.const ℝ : (H →L[ℝ] H) → ℝ →ᵇ H →L[ℝ] H) :=
    (LipschitzWith.mk_one fun _ _ => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ =>
      le_rfl).continuous
  exact continuous_const.add
    (((fibreMul volume 2).continuous.comp (h1.comp hβ)).clm_comp hR)

/-- All comparable operators move with their limits and with the Green operator. -/
theorem exists_isMoving_greenHull (hσ : σ * σ = 1) {Z : Type*} [TopologicalSpace Z]
    {R : Z → SquarePaths H →L[ℝ] SquarePaths H} (hR : Continuous R) (hG : ∀ z, IsGreen (R z))
    {β₀ β₁ : Z → H →L[ℝ] H} (h₀ : Continuous β₀) (h₁ : Continuous β₁)
    (hi₀ : ∀ z, (greenOperator (R z) (.const ℝ (β₀ z))).IsInvertible)
    (hi₁ : ∀ z, (greenOperator (R z) (.const ℝ (β₁ z))).IsInvertible) :
    ∃ D, IsMoving D fun z => greenHull σ (R z) (β₀ z) (β₁ z) := by
  obtain ⟨b, hb, h2⟩ := exists_terms hσ h₀ h₁
  have h3 (z) : greenOperator (R z) (b z) ∈ greenOperators σ (R z) (β₀ z) (β₁ z) :=
    ⟨_, (h2 z).1, (h2 z).2, rfl⟩
  refine ⟨fun z => greenOperator (R z) (b z), continuous_const.add
    (((fibreMul volume 2).continuous.comp hb).clm_comp hR),
      fun z => ((hG z).isOperatorClass hσ (hi₀ z) (hi₁ z)).hull, ?_⟩
  rintro z T ⟨T₀, hT₀, hT⟩ z'
  refine ⟨_, h3 z', ?_⟩
  rw [← add_sub_assoc, add_sub_right_comm, add_sub_cancel_right, ← sub_add_sub_cancel T T₀]
  exact add_mem hT ((hG z).sub_mem_approximable hσ (h3 z) hT₀)

/-- **Coherent signs are continued** while the limits and the Green operator move over a simply
connected space. -/
theorem IsGreenLine.exists_orientsMoving {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] {R : Z → SquarePaths H →L[ℝ] SquarePaths H}
    {β : Z → 𝓛 → H →L[ℝ] H} {z₀ : Z} (hR : Continuous R) (hG : ∀ z, IsGreen (R z))
    (h : IsGreenLine hσ (R z₀) (β z₀) τ) (hβ : ∀ s, Continuous fun z => β z s)
    (hi : ∀ s z, (greenOperator (R z) (.const ℝ (β z s))).IsInvertible) :
    ∃ ς : Z → 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H),
      (∀ z, IsGreenLine hσ (R z) (β z) (ς z)) ∧
      (∀ s t, IsMultiple 1 (greenHull σ (R z₀) (β z₀ s) (β z₀ t)) (τ s t) (ς z₀ s t)) ∧
      ∀ s t, ∃ D, OrientsMoving D (fun z => greenHull σ (R z) (β z s) (β z t))
        fun z => ς z s t := by
  choose D hD using fun s t => exists_isMoving_greenHull hσ hR hG (hβ s) (hβ t) (hi s) (hi t)
  obtain ⟨ς, hς, h3⟩ := h.isSignedLine.exists_orientsMoving
    (𝒟 := fun z s t => greenHull σ (R z) (β z s) (β z t))
    (fun z r s t => .of_forall fun a => ((hG z).isGlueing hσ a (hi r z) (hi s z) (hi t z)).hull)
    ⟨2, .of_forall fun a => .of_forall (isBoundedBy_timePieces hσ a)⟩ hD
  exact ⟨fun z s t => ς s t z, fun z => ⟨hG z, fun s => hi s z, h3 z⟩, fun s t => (hς s t).2,
    fun s t => ⟨D s t, (hς s t).1⟩⟩

/-- **Coherent signs are continued** while the limits and the Green operator move, if the operators
of the limits stay bounded below. -/
theorem IsGreenLine.exists_moving {R : unitInterval → SquarePaths H →L[ℝ] SquarePaths H}
    (hR : Continuous R) (hG : ∀ z, IsGreen (R z)) {β : unitInterval → 𝓛 → H →L[ℝ] H}
    (h : IsGreenLine hσ (R 0) (β 0) τ) (hβ : ∀ s, Continuous fun z => β z s)
    (hb : ∀ s z, IsBelow (greenOperator (R z) (.const ℝ (β z s)))) :
    ∃ ς : unitInterval → 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H),
      (∀ z, IsGreenLine hσ (R z) (β z) (ς z)) ∧
      (∀ s t, IsMultiple 1 (greenHull σ (R 0) (β 0 s) (β 0 t)) (τ s t) (ς 0 s t)) ∧
      ∀ s t, ∃ D, OrientsMoving D (fun z => greenHull σ (R z) (β z s) (β z t))
        fun z => ς z s t := by
  have : SimplyConnectedSpace unitInterval :=
    haveI := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    inferInstance
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc 0 1).locallyPathConnectedSpace
  exact IsGreenLine.exists_orientsMoving hR hG h hβ fun s z =>
    isInvertible_of_isBelow (continuous_greenOperator_const hR (hβ s)) (hb s) (h.isInvertible s) z

/-- **The signs of operators which move** stay the same.  Isomorphisms which keep the signs at the
beginning also keep them at the end. -/
theorem IsGreenLine.exists_moved_kept {R : unitInterval → SquarePaths H →L[ℝ] SquarePaths H}
    (hR : Continuous R) (hG : ∀ z, IsGreen (R z)) {β : unitInterval → 𝓛 → H →L[ℝ] H}
    (h : IsGreenLine hσ (R 0) (β 0) τ) (hβ : ∀ s, Continuous fun z => β z s)
    (hb : ∀ s z, IsBelow (greenOperator (R z) (.const ℝ (β z s)))) :
    ∃ τ', IsGreenLine hσ (R 1) (β 1) τ' ∧ (∀ {s t p q}
      {T : unitInterval → SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
        Continuous T → (∀ z, corner (T z) ∈ greenHull σ (R z) (β z s) (β z t)) →
          (T 0).IsInvertible → (∀ z, IsBelow (T z)) → τ' s t (T 1) = τ s t (T 0)) ∧
      ∀ {φ a b}, KeepsLine φ a b (fun s t => greenHull σ (R 0) (β 0 s) (β 0 t)) τ →
        (∀ {z s t T}, T ∈ greenHull σ (R z) (β z s) (β z t) →
          b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈
            greenHull σ (R z) (β z (φ s)) (β z (φ t))) →
          KeepsLine φ a b (fun s t => greenHull σ (R 1) (β 1 s) (β 1 t)) τ' := by
  obtain ⟨ς, hς, h1, h2⟩ := h.exists_moving hR hG hβ hb
  refine ⟨ς 1, hς 1, fun {s t p q T} hT hT' hT₀ hb => ?_, fun {φ a b} hτ hm => ?_⟩
  · obtain ⟨D, hD⟩ := h2 s t
    rw [hD.eq_of_continuous hT hT' (isInvertible_of_isBelow hT hb hT₀) 1 0, h1 s t _ (hT' 0) hT₀,
      one_mul]
  · exact (hτ.of_isMultiple h1).moving (𝒟 := fun z s t => greenHull σ (R z) (β z s) (β z t)) h2 hm 1

/-- **The signs of operators which move** stay the same. -/
theorem IsGreenLine.exists_moved {R : unitInterval → SquarePaths H →L[ℝ] SquarePaths H}
    (hR : Continuous R) (hG : ∀ z, IsGreen (R z)) {β : unitInterval → 𝓛 → H →L[ℝ] H}
    (h : IsGreenLine hσ (R 0) (β 0) τ) (hβ : ∀ s, Continuous fun z => β z s)
    (hb : ∀ s z, IsBelow (greenOperator (R z) (.const ℝ (β z s)))) :
    ∃ τ', IsGreenLine hσ (R 1) (β 1) τ' ∧ ∀ {s t p q}
      {T : unitInterval → SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
        Continuous T → (∀ z, corner (T z) ∈ greenHull σ (R z) (β z s) (β z t)) →
          (T 0).IsInvertible → (∀ z, IsBelow (T z)) → τ' s t (T 1) = τ s t (T 0) := by
  obtain ⟨τ', h1, h2, -⟩ := h.exists_moved_kept hR hG hβ hb
  exact ⟨τ', h1, h2⟩

end FurtherProofs.InstantonKnot
