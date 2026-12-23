/-
The orientations of an operator, as the classes of its framings of one sign.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Framings
import Canon.Lemmas.InstantonFloer.SobolevSections.Orientations
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismFramings

/-!
# Orientations and signs of framings

Signs of the framings of an operator separate its two orientations: an orientation consists of all
framings of one sign.

## Main definitions

* `SingularInstanton.SobolevData.AreSigns`: signs of the framings of an operator.
* `SingularInstanton.SobolevData.signClass`: the framings of one sign.

## Main result

* `SingularInstanton.SobolevData.AreSigns.mem_orientations_iff`: **the orientations.**
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter

noncomputable section

namespace SingularInstanton.SobolevData

/-- A framing `b` of the operator `D` has the sign `s` if `R b s`.  Both signs occur. -/
structure AreSigns (S : SobolevData) (D : PairPath → PairPath)
    (R : Border PairPath PairPath → ℤ → Prop) : Prop where
  isLinear : S.IsLinear D
  exists_sign {b} : S.IsFraming D b → ∃ s, IsUnit s ∧ R b s
  hasRelSign {b b' s s'} : S.IsFraming D b → S.IsFraming D b' → R b s → R b' s' →
    S.HasRelSign D b b' (s * s')
  exists_isFraming {s} : IsUnit s → ∃ b, S.IsFraming D b ∧ R b s

/-- The framings of the operator `D` of the sign `s`. -/
def signClass (S : SobolevData) (D : PairPath → PairPath) (R : Border PairPath PairPath → ℤ → Prop)
    (s : ℤ) : Set (Border PairPath PairPath) := {b | S.IsFraming D b ∧ R b s}

variable {S : SobolevData} {D : PairPath → PairPath} {R : Border PairPath PairPath → ℤ → Prop}
  {b : Border PairPath PairPath} {s s' : ℤ} {o : Set (Border PairPath PairPath)}

namespace AreSigns

variable (h : S.AreSigns D R)
include h

/-- Two framings have one relative sign. -/
theorem hasSigns : S.HasSigns D := by
  refine ⟨h.isLinear, fun hb hb' => ?_⟩
  obtain ⟨s, -, h1⟩ := h.exists_sign hb
  obtain ⟨s', -, h2⟩ := h.exists_sign hb'
  exact ⟨_, h.hasRelSign hb hb' h1 h2⟩

/-- A framing has one sign. -/
theorem unique (hb : S.IsFraming D b) (hs : R b s) (hs' : R b s') : s = s' := by
  obtain ⟨u, hu, h1⟩ := h.exists_sign hb
  exact (hu.mul_left_inj.1 ((h.hasRelSign hb hb hs h1).unique (h.hasRelSign hb hb hs' h1)) :)

/-- The framings of a given sign are an orientation. -/
theorem signClass_mem (hs : IsUnit s) : S.signClass D R s ∈ S.orientations D := by
  obtain ⟨b, hb, h1⟩ := h.exists_isFraming hs
  refine ⟨b, hb, Set.ext fun b' => and_congr_right fun hb' => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · exact Int.isUnit_mul_self hs ▸ h.hasRelSign hb hb' h1 h2
  · obtain ⟨u, hu, h3⟩ := h.exists_sign hb'
    have h4 := (h.hasRelSign hb hb' h1 h3).unique h2
    obtain rfl : s = u := by linear_combination u * h4 - s * Int.isUnit_mul_self hu
    exact h3

/-- Different signs give different orientations. -/
theorem signClass_eq_iff (hs : IsUnit s) : S.signClass D R s = S.signClass D R s' ↔ s = s' := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  obtain ⟨b, hb⟩ := h.exists_isFraming hs
  exact h.unique hb.1 hb.2 (e.subset hb).2

/-- **An orientation** consists of the framings of one sign. -/
theorem mem_orientations_iff : o ∈ S.orientations D ↔ ∃ s, IsUnit s ∧ o = S.signClass D R s := by
  refine ⟨fun ho => ?_, fun ⟨s, hs, e⟩ => e ▸ h.signClass_mem hs⟩
  obtain ⟨b, hb, rfl⟩ := ho
  obtain ⟨s, hs, h1⟩ := h.exists_sign hb
  refine ⟨s, hs, Set.ext fun b' => and_congr_right fun hb' => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · obtain ⟨u, hu, h3⟩ := h.exists_sign hb'
    have h4 := (h.hasRelSign hb hb' h1 h3).unique h2
    obtain rfl : s = u := by linear_combination u * h4 - s * Int.isUnit_mul_self hu
    exact h3
  · exact Int.isUnit_mul_self hs ▸ h.hasRelSign hb hb' h1 h2

end AreSigns

end SingularInstanton.SobolevData

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

/-- **Signs of the framings** of an operator over a cylinder. -/
theorem WeightedSpaces.IsLine.areSigns {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram}
    {𝒮 : WeightedSpaces N V G} {D : PairPath → PairPath} {c : ℝ →ᵇ N.ZeroTerm} {c₀ c₁ : N.ZeroTerm}
    {σ : N.WeightSigns} (hD : 𝒮.IsLine D c) (hσ : N.AreSmallSigns c₀ c₁ σ)
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁)) :
    (cylinderData V G).AreSigns D (𝒮.HasSign c σ) where
  isLinear := .of_forall fun ε => ⟨⟨𝒮.unknowns ε, (hD.domain_eq ε).symm,
    (hD.realises ε).isLinearMap⟩, 𝒮.values ε, 𝒮.coe_values ε⟩
  exists_sign := hD.exists_hasSign hσ h₀ h₁
  hasRelSign hb hb' := hD.hasRelSign hσ h₀ h₁ hb.1 hb'.1
  exists_isFraming {s} hs := by
    obtain ⟨b, hb⟩ := hD.exists_isFraming hσ h₀ h₁
    obtain ⟨u, hu, h2⟩ := hD.exists_hasSign hσ h₀ h₁ hb
    by_cases h3 : s = u
    · exact ⟨b, hb, h3 ▸ h2⟩
    have hl : (cylinderData V G).IsLinear D := .of_forall fun ε =>
      ⟨⟨𝒮.unknowns ε, (hD.domain_eq ε).symm, (hD.realises ε).isLinearMap⟩, 𝒮.values ε,
        𝒮.coe_values ε⟩
    obtain ⟨b', hb', h4⟩ := SobolevData.exists_opposite hl hb
    obtain ⟨u', hu', h5⟩ := hD.exists_hasSign hσ h₀ h₁ hb'
    have h6 := h4.unique (hD.hasRelSign hσ h₀ h₁ hb'.1 hb.1 h5 h2)
    obtain rfl : s = u' := by
      rcases Int.isUnit_iff.1 hs with rfl | rfl <;> rcases Int.isUnit_iff.1 hu with rfl | rfl <;>
        rcases Int.isUnit_iff.1 hu' with rfl | rfl <;> omega
    exact ⟨b', hb', h5⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]}
  {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r}
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {c : Fin 1 ⊕ Fin 1 → ℝ}

/-- **Signs of the framings** of an operator over a cobordism. -/
theorem BordismSpaces.IsOperator.areSigns
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) {D : PairPath → PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (InstantonKnot.ImaginaryForm 4) 2 T.volume}
    (hD : 𝒮.IsOperator hr.isExponent D L) (h : IsCobordism V G A₀ R F r)
    (hL : F.IsDiracOver (fun x => (r x).1) L) {β₁ : N₁.ZeroTerm} {β₀ : N₀.ZeroTerm}
    (hLW : L ∈ W.operators β₁ β₀) {δ : F.WeightSigns} (hδ : W.AreWeightSigns β₁ β₀ δ) :
    (cobordismSpaces V G).AreSigns D (𝒮.HasSign hr.isExponent L δ) where
  isLinear := .of_forall fun ε => ⟨⟨𝒮.unknowns ε, (hD.domain_eq ε).symm,
    (hD.realises ε).isLinearMap⟩, 𝒮.values ε, 𝒮.coe_values ε⟩
  exists_sign := hD.exists_hasSign hr h hLW hδ
  hasRelSign hb hb' := hD.hasRelSign hr h hLW hδ hb.1 hb'.1
  exists_isFraming := hD.exists_isFraming hr h hL hLW hδ

end FurtherProofs.Orbifold
