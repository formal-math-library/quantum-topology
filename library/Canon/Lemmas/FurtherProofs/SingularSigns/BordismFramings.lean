/-
Framings of operators over a cobordism and their signs.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Orientations
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Bordisms
import Canon.Lemmas.FurtherProofs.SingularCobordism.SymbolMatrix
import Canon.Lemmas.FurtherProofs.SingularCobordism.TestBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismStructures
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexTestBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.LineFramings

/-!
# Framings over a cobordism

The framings of an operator over a cobordism are borders of smooth sections with compact support,
which frame the operator for all small weights.  Over the orbifold such a border extends the
operator to an isomorphism.  So signs of operators over the orbifold, which do not jump as the
weight changes, are signs of framings.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.AreWeightSigns`: signs for all small weights.
* `FurtherProofs.Orbifold.BordismSpaces.HasSign`: the sign of a framing.

## Main results

* `FurtherProofs.Orbifold.BordismSpaces.IsOperator.exists_isFraming`: **framings exist**.
* `FurtherProofs.Orbifold.BordismSpaces.IsOperator.exists_hasSign`,
  `FurtherProofs.Orbifold.BordismSpaces.IsOperator.hasRelSign`: **framings have signs**.
* `FurtherProofs.Orbifold.BordismSpaces.IsOperator.exists_isComplexFraming`,
  `FurtherProofs.Orbifold.BordismSpaces.IsOperator.hasSign_of_isComplexFraming`: complex framings.
-/

open scoped Manifold Quaternion Matrix Topology
open Set SingularInstanton MeasureTheory Filter
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm OrientsMoving complexSigns imaginarySymbol
  imaginarySymbol_imaginaryProduct)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

/-- The operators over a bordism with the limits `β₁`, `β₀` and a small weight have regular ends,
and the signs `δ` orient them and do not jump. -/
structure QuaternionBundle.Cobordism.AreWeightSigns {N₁ N₀ : SliceDatum (𝓡 3)} [T2Space X]
    (W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀) (β₁ : N₁.ZeroTerm)
    (β₀ : N₀.ZeroTerm) (δ : F.WeightSigns) : Prop where
  eventually_isInvertible : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (N₁.line (.const ℝ (β₁ - ε • .id ℝ _))).IsInvertible ∧
      (N₀.line (.const ℝ (β₀ - ε • .id ℝ _))).IsInvertible
  exists_orientsMoving : ∃ ε₀ > 0, ∃ K, OrientsMoving K (fun ε : Ioc (0 : ℝ) ε₀ =>
    W.operators (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε

/-- The weights below which the limits are regular and the signs do not jump. -/
private theorem QuaternionBundle.Cobordism.AreWeightSigns.exists_weights {N₁ N₀ : SliceDatum (𝓡 3)}
    [T2Space X] {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {β₁ : N₁.ZeroTerm}
    {β₀ : N₀.ZeroTerm} {δ : F.WeightSigns} (hδ : W.AreWeightSigns β₁ β₀ δ) :
    ∃ ε₀ > 0, (∀ ε ∈ Ioc 0 ε₀, (N₁.line (.const ℝ (N₁.weightedTerm β₁ ε))).IsInvertible ∧
        (N₀.line (.const ℝ (N₀.weightedTerm β₀ ε))).IsInvertible) ∧
      ∀ ε₁ ≤ ε₀, ∃ K, OrientsMoving K (fun ε : Ioc 0 ε₁ =>
        W.operators (N₁.weightedTerm β₁ ε) (N₀.weightedTerm β₀ ε)) fun ε => δ ε := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_mem_Ioc hδ.eventually_isInvertible
  obtain ⟨ε₂, hε₂, h2⟩ := hδ.exists_orientsMoving
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => h1 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩,
    fun ε hε => exists_orientsMoving_mono
      (𝒟 := fun ε => W.operators (N₁.weightedTerm β₁ ε) (N₀.weightedTerm β₀ ε))
      (Ioc_subset_Ioc_right (hε.trans (min_le_right ε₁ ε₂))) h2⟩

omit [I.Boundaryless] in
/-- Operators with a weight are complex linear if the operators without a weight are. -/
private theorem withWeight_comp {φ : X → ℝ} (hφ : T.IsExponent φ) {w : F.TwoForm}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : L ∘L w.jetStructure = w.lpStructure ∘L L) :
    F.withWeight hφ L ∘L w.jetStructure = w.lpStructure ∘L F.withWeight hφ L := by
  have h1 (f : Lp (ImaginaryForm 4) 2 T.volume) : T.weightTerm imaginarySymbol hφ
      (w.lpStructure f) = w.lpStructure (T.weightTerm imaginarySymbol hφ f) := by
    refine Lp.ext ?_
    filter_upwards [MetricFrame.coeFn_weightTerm imaginarySymbol hφ (w.lpStructure f),
      MetricFrame.coeFn_weightTerm imaginarySymbol hφ f, w.coeFn_lpStructure f,
      w.coeFn_lpStructure (T.weightTerm imaginarySymbol hφ f)] with x e1 e2 e3 e4
    rw [e1, e4, e2, e3]
    simp [imaginarySymbol_imaginaryProduct]
  refine ContinuousLinearMap.ext fun K => ?_
  have h2 : L (w.jetStructure K) = w.lpStructure (L K) := DFunLike.congr_fun hL K
  simp [QuaternionBundle.withWeight, h2, w.jetValue_jetStructure, h1]

namespace BordismSpaces

variable (𝒮 : BordismSpaces F V G R r)

/-- The framing `b` of the operator `L` has the sign `s` for all small positive weights. -/
def HasSign (hr : T.IsExponent fun x => (r x).1)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) (δ : F.WeightSigns)
    (b : Border PairPath PairPath) (s : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), (𝒮.realisation ε).HasSign (F.withWeight (hr.const_mul ε) L) (δ ε)
    (classBorder b) s

variable {𝒮}

namespace IsOperator

variable [T2Space X] {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {c : Fin 1 ⊕ Fin 1 → ℝ}
  (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) {D : PairPath → PairPath}
  {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  (hD : 𝒮.IsOperator hr.isExponent D L) (h : IsCobordism V G A₀ R F r)
  (hL : F.IsDiracOver (fun x => (r x).1) L) {β₁ : N₁.ZeroTerm} {β₀ : N₀.ZeroTerm}
  (hLW : L ∈ W.operators β₁ β₀) {δ : F.WeightSigns} (hδ : W.AreWeightSigns β₁ β₀ δ)
include hD h hLW hδ

/-- **Framings have a sign.** -/
theorem exists_hasSign {b : Border PairPath PairPath} (hb : (cobordismSpaces V G).IsFraming D b) :
    ∃ s, IsUnit s ∧ 𝒮.HasSign hr.isExponent L δ b s := by
  obtain ⟨ε₀, hε₀, -, h1⟩ := hδ.exists_weights
  obtain ⟨ε₁, hε₁, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hb.2
  have h3 := lt_min hε₀ hε₁
  obtain ⟨K, hK⟩ := h1 (min ε₀ ε₁) (min_le_left _ _)
  have hm := right_mem_Ioc.2 h3
  have hf (ε : ℝ) (hε : ε ∈ Ioc 0 (min ε₀ ε₁)) :
      (classBorder b).IsFraming ((cobordismSpaces V G).extend D ε) (𝒮.unknowns ε) (𝒮.values ε)
        (cobordismSpaces V G).forms := by
    rw [← hD.domain_eq, 𝒮.coe_values]
    exact h2 ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  obtain ⟨s, hs, h4⟩ := exists_hasSign_of_isFraming (hD.realises _) (hK.isOperatorClass ⟨_, hm⟩)
    (hK.orients ⟨_, hm⟩) (QuaternionBundle.Cobordism.withWeight_mem hr hLW _) (hf _ hm)
  refine ⟨s, hs, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT h3] with ε hε
  exact QuaternionBundle.Cobordism.hasSign_of_hasSign hr hLW ordConnected_Ioc ⟨K, hK⟩
    (fun ε _ => hD.realises ε) (fun ε _ => 𝒮.surjective_emb ε) (isBoundedBorder h hb.1) hf hm hε h4

/-- **The relative sign of framings** is the product of their signs. -/
theorem hasRelSign {b b' : Border PairPath PairPath} (hb : (cobordismSpaces V G).IsTestBorder b)
    (hb' : (cobordismSpaces V G).IsTestBorder b') {s s' : ℤ}
    (hs : 𝒮.HasSign hr.isExponent L δ b s) (hs' : 𝒮.HasSign hr.isExponent L δ b' s') :
    (cobordismSpaces V G).HasRelSign D b b' (s * s') := by
  obtain ⟨ε₀, hε₀, -, h1⟩ := hδ.exists_weights
  obtain ⟨K, hK⟩ := h1 ε₀ le_rfl
  filter_upwards [Ioc_mem_nhdsGT hε₀, hs, hs'] with ε hε h2 h3
  rw [hD.domain_eq, ← 𝒮.coe_values]
  exact h2.relSign_eq h3 (hD.realises ε) (hK.orients ⟨ε, hε⟩)
    (QuaternionBundle.Cobordism.withWeight_mem hr hLW ε) (isBoundedBorder (𝒮 := 𝒮) h hb).form_mem
      (isBoundedBorder (𝒮 := 𝒮) h hb').form_mem

include hL

omit hδ in
/-- Test borders which are framings for one small weight are framings for all of them. -/
private theorem isFraming {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hi : ∀ ε ∈ Ioc 0 ε₀, (N₁.line (.const ℝ (N₁.weightedTerm β₁ ε))).IsInvertible ∧
      (N₀.line (.const ℝ (N₀.weightedTerm β₀ ε))).IsInvertible) {b : Border PairPath PairPath}
    (hb : (cobordismSpaces V G).IsTestBorder b) (hf : (classBorder b).IsFraming
      ((cobordismSpaces V G).extend D ε₀) (𝒮.unknowns ε₀) (𝒮.values ε₀) (cobordismSpaces V G).forms)
    {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) : (classBorder b).IsFraming
      ((cobordismSpaces V G).extend D ε) (𝒮.unknowns ε) (𝒮.values ε) (cobordismSpaces V G).forms :=
  QuaternionBundle.Cobordism.isFraming_of_isFraming hr hLW ordConnected_Ioc hL hi
    (fun ε _ => hD.realises ε) (isBoundedBorder h hb) (right_mem_Ioc.2 hε₀) hε hf

/-- **Framings exist**, with both signs. -/
theorem exists_isFraming {s : ℤ} (hs : IsUnit s) :
    ∃ b, (cobordismSpaces V G).IsFraming D b ∧ 𝒮.HasSign hr.isExponent L δ b s := by
  obtain ⟨ε₀, hε₀, hi, h1⟩ := hδ.exists_weights
  obtain ⟨K, hK⟩ := h1 ε₀ le_rfl
  have h2 := (hK.isOperatorClass ⟨ε₀, right_mem_Ioc.2 hε₀⟩).isFredholm
    (QuaternionBundle.Cobordism.withWeight_mem hr hLW ε₀)
  obtain ⟨b, hb, hψ, hQ⟩ := Realisation.exists_isFraming_of_dense
    (Ψ := toClass '' (cobordismSpaces V G).testSections) (hD.realises ε₀) h2 (𝒮.dense ε₀) subset_rfl
    (𝒮.realisation ε₀).forms_separate
  obtain ⟨b, hb', rfl⟩ := exists_isTestBorder hψ hQ
  have hf : (cobordismSpaces V G).IsFraming D b := by
    refine ⟨hb', ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    rw [hD.domain_eq, ← 𝒮.coe_values]
    exact isFraming hr hD h hL hLW hε₀ hi hb' hb hε
  have hl : (cobordismSpaces V G).IsLinear D := .of_forall fun ε =>
    ⟨⟨𝒮.unknowns ε, (hD.domain_eq ε).symm, (hD.realises ε).isLinearMap⟩, 𝒮.values ε,
      𝒮.coe_values ε⟩
  obtain ⟨s₀, hs₀, h3⟩ := exists_hasSign hr hD h hLW hδ hf
  by_cases h4 : s = s₀
  · exact ⟨b, hf, h4 ▸ h3⟩
  · obtain ⟨b', hf', h5⟩ := SobolevData.exists_opposite hl hf
    obtain ⟨s₁, hs₁, h6⟩ := exists_hasSign hr hD h hLW hδ hf'
    have h7 := h5.unique (hasRelSign hr hD h hLW hδ hf'.1 hf.1 h6 h3)
    obtain rfl : s = s₁ := by
      rcases Int.isUnit_iff.1 hs with rfl | rfl <;> rcases Int.isUnit_iff.1 hs₀ with rfl | rfl <;>
        rcases Int.isUnit_iff.1 hs₁ with rfl | rfl <;> omega
    exact ⟨b', hf', h6⟩

variable {w : F.TwoForm} {J : Gram4} (hw : w.IsOf V G R r J)
  (hLw : L ∘L w.jetStructure = w.lpStructure ∘L L)
include hw hLw

/-- **Complex framings exist.** -/
theorem exists_isComplexFraming : ∃ f, (cobordismSpaces V G).IsComplexFraming D (oneFormStructure J)
    (valueStructure G J) f := by
  obtain ⟨ε₀, hε₀, hi, h1⟩ := hδ.exists_weights
  obtain ⟨K, hK⟩ := h1 ε₀ le_rfl
  have h2 := (hK.isOperatorClass ⟨ε₀, right_mem_Ioc.2 hε₀⟩).isFredholm
    (QuaternionBundle.Cobordism.withWeight_mem hr hLW ε₀)
  let I := (cobordismSpaces V G).matrixClass fun t x => -(J t x)ᵀ
  have hI {ε : ℝ} (u : 𝒮.unknowns ε) : I u = mapClass (oneFormStructure J) u :=
    SobolevData.matrixClass_eq (SobolevData.isSupported_of_mem (𝒮.subset_squareIntegrable ε u.2))
  have hQ : ∀ q ∈ (cobordismSpaces V G).forms, (fun u => -q (I u)) ∈ (cobordismSpaces V G).forms :=
    fun q hq => SobolevData.neg_mem_forms
      (h.isSmoothPart.comp_matrixClass_mem (M := fun t x => -(J t x)ᵀ)
        (fun i j => (hw.isSmoothOver j i).neg) hq)
  have hv : ∀ φ ∈ (cobordismSpaces V G).testSections,
      valueStructure G J φ ∈ (cobordismSpaces V G).testSections ∧
        toClass (valueStructure G J φ) = mapClass (valueStructure G J) (toClass φ) := fun φ hφ =>
    ⟨SobolevData.applyMatrix_mem_testSections h.isSmoothPart.isOpen
      (h.isSmoothOver_valueStructure hw.isSmoothOver) hφ, SobolevData.toClass_applyMatrix hφ⟩
  obtain ⟨b₁, hb₁, hψ, -⟩ := Realisation.exists_isComplexFraming_of_dense w.jetStructure_comp_self
    w.lpStructure_comp_self (withWeight_comp _ hLw)
    (fun u => hI u ▸ exists_unknown h hw u) (exists_value h hw) (hD.realises ε₀) h2
    (Ψ := (cobordismSpaces V G).testClasses) (𝒮.dense ε₀)
    (by rintro _ ⟨φ, hφ, rfl⟩; exact ⟨_, (hv φ hφ).1, (hv φ hφ).2⟩) subset_rfl
    (𝒮.realisation ε₀).forms_separate hQ
  obtain ⟨f, hf, hf₀, h3⟩ := SobolevData.exists_isComplexFraming_of_classes hv hQ hb₁ hψ
  refine ⟨f, hf, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  rw [hD.domain_eq, ← 𝒮.coe_values]
  refine h3 _ _ _ _ (fun u hu => ⟨hI ⟨u, hu⟩, ?_⟩) (isFraming hr hD h hL hLW hε₀ hi hf hf₀ hε)
  obtain ⟨z, hz, hz'⟩ := exists_unknown h hw ⟨u, hu⟩
  obtain ⟨y, hy, hy'⟩ := exists_unknown h hw z
  have h4 : (𝒮.realisation ε).emb y = (𝒮.realisation ε).emb (-⟨u, hu⟩) := by
    rw [hy', hz', map_neg]
    exact DFunLike.congr_fun w.jetStructure_comp_self _
  rw [← hz, hI, ← hy]
  exact congrArg Subtype.val ((𝒮.realisation ε).emb_injective h4)

omit hL in
/-- **Complex framings have the sign one** for the complex orientation. -/
theorem hasSign_of_isComplexFraming {f : Border PairPath PairPath}
    (hf : (cobordismSpaces V G).IsComplexFraming D (oneFormStructure J) (valueStructure G J) f) :
    𝒮.HasSign hr.isExponent L (fun _ => complexSigns w.jetStructure w.lpStructure) f 1 := by
  obtain ⟨ε₀, hε₀, -, h1⟩ := hδ.exists_weights
  obtain ⟨K, hK⟩ := h1 ε₀ le_rfl
  filter_upwards [Ioc_mem_nhdsGT hε₀, hf.2] with ε hε h2
  rw [hD.domain_eq, ← 𝒮.coe_values] at h2
  exact Realisation.hasSign_complexSigns w.jetStructure_comp_self w.lpStructure_comp_self
    (withWeight_comp _ hLw) (exists_unknown h hw) (exists_value h hw) (hD.realises ε)
    ((hK.isOperatorClass ⟨ε, hε⟩).isFredholm (QuaternionBundle.Cobordism.withWeight_mem hr hLW ε))
    (𝒮.surjective_emb ε) h2

end IsOperator

end BordismSpaces

end FurtherProofs.Orbifold
