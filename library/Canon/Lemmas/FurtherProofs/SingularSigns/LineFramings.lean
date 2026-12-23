/-
Signs of the framings of operators with a small weight over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineLimits
import Canon.Lemmas.FurtherProofs.SingularSigns.Framings
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedLines

/-!
# Signs of framings

The framings of an operator over `ℝ × S³` are borders of smooth sections with compact support, which
frame the operator for all small weights.  Over an orbifold such a border extends the operator to an
isomorphism.  So signs of operators over the cylinder, which do not jump as the weight changes, are
signs of framings.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.AreSmallSigns`: signs for all small weights.
* `FurtherProofs.Orbifold.WeightedSpaces.HasSign`: the sign of a framing.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.exists_isFraming`: framings exist.
* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.hasSign_of_hasSign`: signs for several weights.
* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.exists_hasSign`,
  `FurtherProofs.Orbifold.WeightedSpaces.IsLine.hasRelSign`: **framings have signs**.
-/

open scoped Manifold Quaternion RealInnerProductSpace BoundedContinuousFunction Topology
open Set SingularInstanton MeasureTheory UniformSpace Filter
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction IsMoving IsOperatorClass Orients OrientsMoving carriedClass)

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram}

/-- The operators over the cylinder with the early limit `c₀`, the late limit `c₁` and a small
weight have regular ends, and the signs `σ` orient them and do not jump. -/
structure SliceDatum.AreSmallSigns (c₀ c₁ : N.ZeroTerm) (σ : N.WeightSigns) : Prop where
  eventually_isInvertible : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (N.line (.const ℝ (c₀ - ε • .id ℝ _))).IsInvertible ∧
      (N.line (.const ℝ (c₁ - ε • .id ℝ _))).IsInvertible
  exists_orientsMoving : ∃ ε₀ > 0, ∃ D, OrientsMoving D
    (fun ε : Ioc (0 : ℝ) ε₀ => N.lines (-1) (c₁ - (ε : ℝ) • .id ℝ _) (c₀ - (ε : ℝ) • .id ℝ _))
      fun ε => σ ε

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable [CompleteSpace E] [CompleteSpace F]

/-- Signs for all parameters in an interval. -/
private theorem exists_orientsMoving_of_isMoving {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {𝒟 : ℝ → Set (E →L[ℝ] F)} (h : ∃ D, IsMoving D fun ε : Ioc 0 ε₀ => 𝒟 ε) :
    ∃ (σ : ℝ → BorderFunction E F) (D : _), OrientsMoving D (fun ε : Ioc 0 ε₀ => 𝒟 ε)
      fun ε => σ ε := by
  obtain ⟨D, hD⟩ := h
  let e : Ioc 0 ε₀ := ⟨ε₀, right_mem_Ioc.2 hε₀⟩
  have : SimplyConnectedSpace (Ioc 0 ε₀) :=
    haveI := (convex_Ioc 0 ε₀).contractibleSpace ⟨_, e.2⟩
    inferInstance
  have : LocallyPathConnectedSpace (Ioc 0 ε₀) := (convex_Ioc 0 ε₀).locallyPathConnectedSpace
  obtain ⟨_, _, S, hS, hi⟩ := (hD.isOperatorClass e).exists_isInvertible
  obtain ⟨σ₀, hσ₀, -⟩ := (hD.isOperatorClass e).exists_orients hS hi (mul_one 1)
  obtain ⟨σ, hσ, -⟩ := hD.exists_orientsMoving hσ₀
  refine ⟨Function.extend Subtype.val σ fun _ => σ₀, D, ?_⟩
  simp only [Subtype.val_injective.extend_apply]
  exact hσ

/-- Framings of an operator in an oriented class have a sign. -/
theorem exists_hasSign_of_isFraming {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)} {R : Realisation U₀ T₀ Q₀ E F} {D : X → X}
    {L : E →L[ℝ] F} {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} {b : Border X X}
    (hD : R.Realises D L) (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟)
    (hb : b.IsFraming D U₀ T₀ Q₀) : ∃ s, IsUnit s ∧ R.HasSign L σ b s := by
  obtain ⟨S, hS⟩ := R.exists_isExtension hb.1 hb.2.1 L
  have hi := hS.isInvertible hD (h𝒟.isFredholm hL) hb
  exact ⟨_, .of_mul_eq_one _ (hσ.mul_self (hS.corner_eq ▸ hL) hi), S, hS, hi, rfl⟩

end Abstract

namespace SliceDatum

variable {c₀ c₁ : N.ZeroTerm} {σ : N.WeightSigns}

private theorem continuous_weightedTerm (c : N.ZeroTerm) : Continuous (N.weightedTerm c) :=
  continuous_const.sub (continuous_id.smul continuous_const)

/-- The weights below which the limits are regular and the signs do not jump. -/
private theorem AreSmallSigns.exists_weights (hσ : N.AreSmallSigns c₀ c₁ σ) :
    ∃ ε₀ > 0, (∀ ε ∈ Ioc 0 ε₀, (N.line (.const ℝ (N.weightedTerm c₀ ε))).IsInvertible ∧
        (N.line (.const ℝ (N.weightedTerm c₁ ε))).IsInvertible) ∧
      ∃ D, OrientsMoving D (fun ε : Ioc 0 ε₀ => N.weightedLines c₀ c₁ ε) fun ε => σ ε := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_mem_Ioc hσ.eventually_isInvertible
  obtain ⟨ε₂, hε₂, h2⟩ := hσ.exists_orientsMoving
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => h1 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩,
    exists_orientsMoving_mono (𝒟 := N.weightedLines c₀ c₁)
      (Ioc_subset_Ioc_right (min_le_right ε₁ ε₂)) h2⟩

/-- Signs for small weights exist. -/
theorem exists_areSmallSigns (h₀ : ∀ x y, ⟪c₀ x, y⟫ = ⟪x, c₀ y⟫)
    (h₁ : ∀ x y, ⟪c₁ x, y⟫ = ⟪x, c₁ y⟫) : ∃ σ, N.AreSmallSigns c₀ c₁ σ := by
  have h {c : N.ZeroTerm} (hc : ∀ x y, ⟪c x, y⟫ = ⟪x, c y⟫) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (N.line (.const ℝ (N.weightedTerm c ε))).IsInvertible := by
    have h1 : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => neg_ne_zero.2 hε.ne'⟩
    filter_upwards [h1.eventually (N.eventually_isInvertible_line hc)] with ε hε
    rwa [neg_smul, ← sub_eq_add_neg] at hε
  have h2 := (h h₀).and (h h₁)
  obtain ⟨ε₀, hε₀, h3⟩ := exists_forall_mem_Ioc h2
  have h4 : (-1 : ℝ) * -1 = 1 := by norm_num
  obtain ⟨σ, hσ⟩ := exists_orientsMoving_of_isMoving (𝒟 := N.weightedLines c₀ c₁) hε₀
    (exists_isMoving_lines h4 ((continuous_weightedTerm c₁).comp continuous_subtype_val)
      ((continuous_weightedTerm c₀).comp continuous_subtype_val) fun ε =>
        (isGlueing_lines h4 (β := fun b => cond b (N.weightedTerm c₀ ε) (N.weightedTerm c₁ ε))
          (Bool.forall_bool.2 (h3 ε ε.2).symm) 0 false true true).whole)
  exact ⟨σ, h2, ε₀, hε₀, hσ⟩

/-- **The signs of the operators on pairs** do not jump. -/
private theorem orientsMoving_pairLine {c : ℝ →ᵇ N.ZeroTerm} (h₀ : Tendsto c atBot (𝓝 c₀))
    (h₁ : Tendsto c atTop (𝓝 c₁)) {s : Set ℝ} {D}
    (hσ : OrientsMoving D (fun ε : s => N.weightedLines c₀ c₁ ε) fun ε => σ ε) :
    OrientsMoving (fun ε : s => N.pairLine (N.weightedPath c ε))
      (fun ε => carriedClass N.bundle.toPairJets (toPairs N.frame) (N.weightedLines c₀ c₁ ε))
      fun ε => (σ ε).carried N.bundle.toPairJets (toPairs N.frame) := by
  have h2 := (orientsMoving_line h₀ h₁ hσ).carried
    (a := N.bundle.toPairJets) (b := toPairs N.frame)
  simp only [← pairLine_eq] at h2
  exact h2

private theorem pairLine_mem {c : ℝ →ᵇ N.ZeroTerm} (h₀ : Tendsto c atBot (𝓝 c₀))
    (h₁ : Tendsto c atTop (𝓝 c₁)) (ε : ℝ) : N.pairLine (N.weightedPath c ε) ∈
      carriedClass N.bundle.toPairJets (toPairs N.frame) (N.weightedLines c₀ c₁ ε) := by
  have h2 := InstantonKnot.comp_comp_mem_carriedClass (a := N.bundle.toPairJets)
    (b := toPairs N.frame) (𝒟 := N.weightedLines c₀ c₁ ε)
    ⟨_, (tendsto_weightedPath h₀ h₁ ε).1, (tendsto_weightedPath h₀ h₁ ε).2, rfl⟩
  simp only [← pairLine_eq] at h2
  exact h2

end SliceDatum

/-- Borders of classes of smooth sections with compact support. -/
theorem exists_isTestBorder {S : SobolevData} {b : Border SectionClass SectionClass}
    (hψ : ∀ j, b.ψ j ∈ toClass '' S.testSections) (hQ : ∀ i, (fun u => b.Q u i) ∈ S.forms) :
    ∃ b', S.IsTestBorder b' ∧ classBorder b' = b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  choose φ hφ hφ' using hψ
  choose q hq hq' using hQ
  refine ⟨⟨m, n, φ, fun u i => q i u, M⟩, ⟨hφ, hq⟩, ?_⟩
  have h1 : (fun j => toClass (φ j)) = ψ := funext hφ'
  have h2 : (fun u i => q i (ofClass u)) = Q := funext fun u => funext fun i =>
    (congrFun (hq' i) u).symm
  rw [← h1, ← h2]
  rfl

namespace WeightedSpaces

variable (𝒮 : WeightedSpaces N V G)

/-- The framing `b` of the operator `d/dt + D₀ + c t` has the sign `s` for all small positive
weights. -/
def HasSign (c : ℝ →ᵇ N.ZeroTerm) (σ : N.WeightSigns) (b : Border PairPath PairPath) (s : ℤ) :
    Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), (𝒮.realisation ε).HasSign (N.pairLine (c - .const ℝ (ε • .id ℝ _)))
    ((σ ε).carried N.bundle.toPairJets (toPairs N.frame)) (classBorder b) s

namespace IsLine

variable {𝒮} {D : PairPath → PairPath} {c : ℝ →ᵇ N.ZeroTerm} {c₀ c₁ : N.ZeroTerm}
  {σ : N.WeightSigns} {b b' : Border PairPath PairPath} {s s' : ℤ}

/-- **Framings exist.** -/
theorem exists_isFraming (hD : 𝒮.IsLine D c) (hσ : N.AreSmallSigns c₀ c₁ σ)
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁)) :
    ∃ b, (cylinderData V G).IsFraming D b := by
  obtain ⟨ε₀, hε₀, hi, _, hσ⟩ := hσ.exists_weights
  have h2 := ((SliceDatum.orientsMoving_pairLine h₀ h₁ hσ).isOperatorClass
    ⟨ε₀, right_mem_Ioc.2 hε₀⟩).isFredholm (SliceDatum.pairLine_mem h₀ h₁ ε₀)
  obtain ⟨b, hb, hψ, hQ⟩ := Realisation.exists_isFraming_of_dense
    (Ψ := toClass '' (cylinderData V G).testSections) (hD.realises ε₀) h2 (𝒮.dense ε₀) subset_rfl
    fun u hu => Subtype.ext (𝒮.eq_zero ((𝒮.areWeightedPaths ε₀).le u.2) hu)
  obtain ⟨b, hb', rfl⟩ := exists_isTestBorder hψ hQ
  refine ⟨b, hb', ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε'
  rw [hD.domain_eq, ← 𝒮.coe_values]
  exact hD.isFraming_of_isFraming h₀ h₁ ordConnected_Ioc hi hb' (right_mem_Ioc.2 hε₀) hε' hb

/-- **The signs of framings** do not depend on the weight. -/
theorem hasSign_of_hasSign (hD : 𝒮.IsLine D c) (h₀ : Tendsto c atBot (𝓝 c₀))
    (h₁ : Tendsto c atTop (𝓝 c₁)) {𝒲 : Set ℝ} (h𝒲 : 𝒲.OrdConnected)
    (hσ : ∃ D, OrientsMoving D (fun ε : 𝒲 => N.lines (-1) (c₁ - (ε : ℝ) • .id ℝ _)
      (c₀ - (ε : ℝ) • .id ℝ _)) fun ε => σ ε) (hb : (cylinderData V G).IsTestBorder b)
    (hf : ∀ ε ∈ 𝒲, (classBorder b).IsFraming ((cylinderData V G).extend D ε) (𝒮.unknowns ε)
      (𝒮.values ε) (cylinderData V G).forms) {ε ε' : ℝ} (hε : ε ∈ 𝒲) (hε' : ε' ∈ 𝒲)
    (h : (𝒮.realisation ε).HasSign (N.pairLine (c - .const ℝ (ε • .id ℝ _)))
      ((σ ε).carried N.bundle.toPairJets (toPairs N.frame)) (classBorder b) s) :
    (𝒮.realisation ε').HasSign (N.pairLine (c - .const ℝ (ε' • .id ℝ _)))
      ((σ ε').carried N.bundle.toPairJets (toPairs N.frame)) (classBorder b) s := by
  obtain ⟨_, hσ⟩ := hσ
  exact (SliceDatum.orientsMoving_pairLine h₀ h₁ hσ).hasSign_of_hasSign h𝒲
    (fun ε => SliceDatum.pairLine_mem h₀ h₁ ε) (fun ε _ => 𝒮.areWeightedPaths ε)
    (fun ε => hD.realises ε) (𝒮.isCompactBorder_biUnion hb _) hf (ε := ⟨ε, hε⟩) (ε' := ⟨ε', hε'⟩) h

/-- **Framings have a sign.** -/
theorem exists_hasSign (hD : 𝒮.IsLine D c) (hσ : N.AreSmallSigns c₀ c₁ σ)
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁))
    (hb : (cylinderData V G).IsFraming D b) : ∃ s, IsUnit s ∧ 𝒮.HasSign c σ b s := by
  obtain ⟨ε₀, hε₀, hi, _, hσ⟩ := hσ.exists_weights
  obtain ⟨ε₁, h1, hε₁⟩ := (hb.2.and (Ioc_mem_nhdsGT hε₀)).exists
  rw [hD.domain_eq, ← 𝒮.coe_values] at h1
  have h2 := SliceDatum.orientsMoving_pairLine h₀ h₁ hσ
  obtain ⟨s, hs, h2⟩ := exists_hasSign_of_isFraming (hD.realises ε₁)
    (h2.isOperatorClass ⟨ε₁, hε₁⟩) (h2.orients ⟨ε₁, hε₁⟩) (SliceDatum.pairLine_mem h₀ h₁ ε₁) h1
  refine ⟨s, hs, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  exact hD.hasSign_of_hasSign h₀ h₁ ordConnected_Ioc ⟨_, hσ⟩ hb.1
    (fun ε hε => hD.isFraming_of_isFraming h₀ h₁ ordConnected_Ioc hi hb.1 hε₁ hε h1) hε₁ hε h2

/-- **The relative sign of framings** is the product of their signs. -/
theorem hasRelSign (hD : 𝒮.IsLine D c) (hσ : N.AreSmallSigns c₀ c₁ σ)
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁))
    (hb : (cylinderData V G).IsTestBorder b) (hb' : (cylinderData V G).IsTestBorder b')
    (hs : 𝒮.HasSign c σ b s) (hs' : 𝒮.HasSign c σ b' s') :
    (cylinderData V G).HasRelSign D b b' (s * s') := by
  obtain ⟨ε₀, hε₀, -, _, hσ⟩ := hσ.exists_weights
  filter_upwards [Ioc_mem_nhdsGT hε₀, hs, hs'] with ε hε h h'
  rw [hD.domain_eq, ← 𝒮.coe_values]
  exact h.relSign_eq h' (hD.realises ε)
    ((SliceDatum.orientsMoving_pairLine h₀ h₁ hσ).orients ⟨ε, hε⟩) (SliceDatum.pairLine_mem h₀ h₁ ε)
    (𝒮.isCompactBorder hb).form_mem (𝒮.isCompactBorder hb').form_mem

end IsLine

end WeightedSpaces

end FurtherProofs.Orbifold
