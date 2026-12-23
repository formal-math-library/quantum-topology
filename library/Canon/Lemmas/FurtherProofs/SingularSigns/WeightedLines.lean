/-
Operators on the weighted spaces of the singular instanton complex are Fredholm operators.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.PairLineForms
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Weights
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSpaces

/-!
# Operators with a weight over an orbifold

An operator `d/dt + D₀ + c t` over the cylinder over an orbifold is a Fredholm operator if its
limits are regular.  As long as they stay so for the weights `exp (ε t)`, the framings of the
operator by smooth sections with compact support do not depend on the weight.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.isFredholm_pairLine`: Fredholm operators.
* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.isFraming_of_isFraming`: **framings do not depend
  on the weight**.
-/

open scoped Manifold Quaternion BoundedContinuousFunction Topology
open Set Filter SingularInstanton UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram}

namespace SliceDatum

theorem isInvertible_pairLine {b : ℝ →ᵇ N.ZeroTerm} (h : (N.line b).IsInvertible) :
    (N.pairLine b).IsInvertible := by
  rw [pairLine_eq]
  exact .comp ⟨_, rfl⟩ (.comp h ⟨_, rfl⟩)

/-- **Operators with regular limits** are Fredholm operators. -/
theorem isFredholm_pairLine {b : ℝ →ᵇ N.ZeroTerm} {β₀ β₁ : N.ZeroTerm}
    (h₀ : Tendsto b atBot (𝓝 β₀)) (h₁ : Tendsto b atTop (𝓝 β₁))
    (i₀ : (N.line (.const ℝ β₀)).IsInvertible) (i₁ : (N.line (.const ℝ β₁)).IsInvertible) :
    (N.pairLine b).IsFredholm :=
  isFredholm_lineOperator (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) h₀ h₁ (isInvertible_pairLine i₀)
    (isInvertible_pairLine i₁)

end SliceDatum

namespace WeightedSpaces

variable {𝒮 : WeightedSpaces N V G} {b : Border PairPath PairPath}

variable (𝒮) in
/-- Borders of smooth sections with compact support, for some weights. -/
theorem isCompactBorder_biUnion (hb : (cylinderData V G).IsTestBorder b) (𝒲 : Set ℝ) :
    IsCompactBorder (⋃ ε ∈ 𝒲, (𝒮.unknowns ε : Set SectionClass))
      (⋂ ε ∈ 𝒲, (𝒮.values ε : Set SectionClass)) (cylinderData V G).forms 𝒮.path
      (classBorder b) :=
  have h := 𝒮.isCompactBorder hb
  ⟨fun j => mem_iInter₂.2 fun ε _ => mem_iInter.1 (h.vector_mem j) ε, h.form_mem, h.vector,
    fun k => (h.form k).imp fun _ h => ⟨h.1, h.2.1, fun u hu =>
      h.2.2 u (iUnion₂_subset_iUnion _ _ hu)⟩⟩

/-- **Framings do not depend on the weight** as long as the limits of the operator are regular. -/
theorem IsLine.isFraming_of_isFraming {D : PairPath → PairPath} {c : ℝ →ᵇ N.ZeroTerm}
    (hD : 𝒮.IsLine D c) {c₀ c₁ : N.ZeroTerm} (h₀ : Tendsto c atBot (𝓝 c₀))
    (h₁ : Tendsto c atTop (𝓝 c₁)) {𝒲 : Set ℝ} (h𝒲 : 𝒲.OrdConnected)
    (hi : ∀ ε ∈ 𝒲, (N.line (.const ℝ (c₀ - ε • .id ℝ _))).IsInvertible ∧
      (N.line (.const ℝ (c₁ - ε • .id ℝ _))).IsInvertible)
    (hb : (cylinderData V G).IsTestBorder b) {ε ε' : ℝ} (hε : ε ∈ 𝒲) (hε' : ε' ∈ 𝒲)
    (h : (classBorder b).IsFraming ((cylinderData V G).extend D ε) (𝒮.unknowns ε) (𝒮.values ε)
      (cylinderData V G).forms) :
    (classBorder b).IsFraming ((cylinderData V G).extend D ε') (𝒮.unknowns ε') (𝒮.values ε')
      (cylinderData V G).forms :=
  isFraming_of_isFraming_weight (F := N.bundle.imaginaryPairs)
    (γ := InstantonKnot.cylinderSymbol InstantonKnot.pairSymbol)
    (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) h𝒲 rfl h₀ h₁
    (fun ε hε => SliceDatum.isInvertible_pairLine (hi ε hε).1)
    (fun ε hε => SliceDatum.isInvertible_pairLine (hi ε hε).2)
    (fun ε _ => 𝒮.areWeightedPaths ε) (fun ε _ => hD.realises ε)
    (𝒮.isCompactBorder_biUnion hb 𝒲) hε hε' h

end WeightedSpaces

end FurtherProofs.Orbifold
