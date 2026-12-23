/-
The transported sign between operators over a cobordism to which cylinders are joined at either end.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismTransport

/-!
# Transport between joined operators

A path of operators over a cobordism begins at one which is glued from an operator over the
cobordism and one over the cylinder over the incoming end, and it ends at one which is glued from
such operators at the outgoing end.  So transport along the path compares the framings of four
operators.

## Main result

* `FurtherProofs.Orbifold.isTransportSign_joined_iff`: **the transported sign.**
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace SingularInstanton.SobolevData

variable {S : SobolevData}

/-- **Transported signs** are given by small weights and late times. -/
theorem isTransportSign_iff_of_eventually_eventually {D : ℝ → ℝ → PairPath → PairPath}
    {U₀ : ℝ → Set SectionClass} {b b' : ℝ → Border PairPath PairPath} {s σ : ℤ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      (∀ r ∈ Icc (0 : ℝ) 1, S.domain (D T r) ε = U₀ ε) ∧ ∀ s, TransportSign
        (fun r => S.extend (D T r) ε) (U₀ ε) (S.values ε) S.forms (classBorder (b T))
          (classBorder (b' T)) s ↔ s = σ) : S.IsTransportSign D b b' s ↔ s = σ :=
  (isTransportSign_iff_eventually h).trans eventually_const

end SingularInstanton.SobolevData

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsSplitting Multiplies Orients)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r} [T2Space X]
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {c : Fin 1 ⊕ Fin 1 → ℝ} {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form}
  {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {𝒮₁ : WeightedSpaces N₁ V₁ G₁}
  {𝒮₀ : WeightedSpaces N₀ V₀ G₀} {x₁ y₁ : N₁.ZeroTerm} {x₀ y₀ : N₀.ZeroTerm}

/-- Signs over a cobordism and over the cylinders over its ends **fit together** if a cylinder from
`x₁` to `y₁` is joined to the incoming end of an operator with the limits `y₁` and `y₀`, and a
cylinder from `x₀` to `y₀` to the outgoing end of one with the limits `x₁` and `x₀`. -/
def QuaternionBundle.Cobordism.AreJoinedSigns
    (W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀) (x₁ y₁ : N₁.ZeroTerm)
    (x₀ y₀ : N₀.ZeroTerm) (σ₁ : N₁.WeightSigns) (σ₀ : N₀.WeightSigns) (δ δ' : F.WeightSigns) :
    Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ η, Orients (W.operators (x₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) η ∧
    Multiplies atTop (W.pieces (.inl 0)) 1 (W.operators (x₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) η
      (W.operators (y₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) (δ ε)
      (N₁.lines (-1) (y₁ - ε • .id ℝ _) (x₁ - ε • .id ℝ _)) (σ₁ ε) ∧
    Multiplies atTop (fun a => (W.pieces (.inr 0) a).swap) 1
      (W.operators (x₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) η
      (N₀.lines 1 (x₀ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) (σ₀ ε)
      (W.operators (x₁ - ε • .id ℝ _) (x₀ - ε • .id ℝ _)) (δ' ε)

private theorem line_mem {N : SliceDatum (𝓡 3)} {x y : N.ZeroTerm} {K : ℝ →ᵇ N.ZeroTerm}
    (h₀ : Tendsto K atBot (𝓝 x)) (h₁ : Tendsto K atTop (𝓝 y)) (ε : ℝ) :
    N.line (K - .const ℝ (ε • .id ℝ _)) ∈ N.lines 1 (x - ε • .id ℝ _) (y - ε • .id ℝ _) := by
  refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [one_mul]
  exacts [h₀.sub tendsto_const_nhds, h₁.sub tendsto_const_nhds]

section Glued

variable (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) {ε : ℝ}
  {η δ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  {σ₁ : BorderFunction N₁.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₁.frame.cylinder.volume)}
  {σ₀ : BorderFunction N₀.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₀.frame.cylinder.volume)}
  {D : ℝ → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {K₁ : ℝ →ᵇ N₁.ZeroTerm}
  {K₀ : ℝ →ᵇ N₀.ZeroTerm} {b k : Border PairPath PairPath} {s s' : ℤ}

private theorem eventually_withWeight_mem (hD : ∀ᶠ t in atTop, D t ∈ W.operators x₁ y₀) (y ε : ℝ) :
    ∀ᶠ a : Ioi (0 : ℝ) in atTop, F.withWeight (hr.isExponent.const_mul ε) (D (2 * a + 3 + y)) ∈
      W.operators (x₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hD
  filter_upwards [eventually_ge_atTop (⟨max 1 (t₀ - 3 - y), by simp⟩ : Ioi (0 : ℝ))] with a ha
  have h1 : t₀ - 3 - y ≤ a := (le_max_right _ _).trans ha
  have h2 : (0 : ℝ) < a := a.2
  exact QuaternionBundle.Cobordism.withWeight_mem hr (ht₀ _ (by linarith)) ε

/-- **The beginning of the path.** -/
private theorem eventually_hasSign_left (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (hD : ∀ᶠ t in atTop, D t ∈ W.operators x₁ y₀)
    (hs : IsSplitting atTop (W.pieces (.inl 0)) (fun a => D (2 * a + 3 - c (.inl 0)))
      (L.prodMap (N₁.line K₁)))
    (hL : L ∈ W.operators y₁ y₀) (hx : Tendsto K₁ atBot (𝓝 x₁)) (hy : Tendsto K₁ atTop (𝓝 y₁))
    (hη : Orients (W.operators (x₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) η)
    (hm : Multiplies atTop (W.pieces (.inl 0)) 1
      (W.operators (x₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) η
      (W.operators (y₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) δ
      (N₁.lines (-1) (y₁ - ε • .id ℝ _) (x₁ - ε • .id ℝ _)) σ₁)
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hk : (cylinderData V₁ G₁).IsTestBorder k)
    (e : (𝒮.realisation ε).HasSign (F.withWeight (hr.isExponent.const_mul ε) L) δ (classBorder b) s)
    (e' : (𝒮₁.realisation ε).HasSign (N₁.pairLine (K₁ - .const ℝ (ε • .id ℝ _)))
      (σ₁.carried N₁.bundle.toPairJets (toPairs N₁.frame)) (classBorder k) s') :
    ∀ᶠ t in atTop, (𝒮.realisation ε).HasSign
      (F.withWeight (hr.isExponent.const_mul ε) (D t)) η
      (classBorder (b.append (k.transport (shift (-t)) (shift t)))) (b.productSign k * (s * s')) ∧
      (cobordismSpaces V G).IsTestBorder (k.transport (shift (-t)) (shift t)) := by
  have h2 := QuaternionBundle.Ends.isSplitting_withWeight (W := W) (k := .inl 0)
    (hr.isExponent.const_mul ε) (a := ε) (c := ε * c (.inl 0)) (R := 0)
    (fun p hp => by rw [hr.apply_map _ p hp, mul_add]) hs
  have h3 := line_mem hx hy ε
  rw [← SliceDatum.lines_neg] at h3
  have h4 := eventually_hasSign_append (𝒮 := 𝒮) h hk₁ h₁ h𝒮₁ hb hk hη hm h2
    (eventually_withWeight_mem hr hD (-c (.inl 0)) ε)
    (QuaternionBundle.Cobordism.withWeight_mem hr hL ε) h3 e e'
  refine eventually_of_places (x := c (.inl 0)) ?_
  filter_upwards [h4, eventually_isTestBorder hk₁ hk] with a h5 h6
  have h7 : (Sum.elim (fun _ => -1) (fun _ => 1) (.inl 0 : Fin 1 ⊕ Fin 1) : ℝ) * (2 * a + 3) +
      c (.inl 0) = -(2 * a + 3 - c (.inl 0)) := by
    rw [Sum.elim_inl]
    ring
  rw [h7, neg_neg] at h5 h6
  exact ⟨h5, h6⟩

/-- **The end of the path.** -/
private theorem eventually_hasSign_right (h : IsCobordism V G A₀ R F r)
    (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀) (hD : ∀ᶠ t in atTop, D t ∈ W.operators x₁ y₀)
    (hs : IsSplitting atTop (W.pieces (.inr 0)) (fun a => D (2 * a + 3 + c (.inr 0)))
      (L.prodMap (N₀.line K₀)))
    (hL : L ∈ W.operators x₁ x₀) (hx : Tendsto K₀ atBot (𝓝 x₀)) (hy : Tendsto K₀ atTop (𝓝 y₀))
    (hη : Orients (W.operators (x₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) η)
    (hm : Multiplies atTop (fun a => (W.pieces (.inr 0) a).swap) 1
      (W.operators (x₁ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) η
      (N₀.lines 1 (x₀ - ε • .id ℝ _) (y₀ - ε • .id ℝ _)) σ₀
      (W.operators (x₁ - ε • .id ℝ _) (x₀ - ε • .id ℝ _)) δ)
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hk : (cylinderData V₀ G₀).IsTestBorder k)
    (e : (𝒮.realisation ε).HasSign (F.withWeight (hr.isExponent.const_mul ε) L) δ (classBorder b) s)
    (e' : (𝒮₀.realisation ε).HasSign (N₀.pairLine (K₀ - .const ℝ (ε • .id ℝ _)))
      (σ₀.carried N₀.bundle.toPairJets (toPairs N₀.frame)) (classBorder k) s') :
    ∀ᶠ t in atTop, (𝒮.realisation ε).HasSign
      (F.withWeight (hr.isExponent.const_mul ε) (D t)) η
      (classBorder ((k.transport (shift t) (shift (-t))).append b)) (k.productSign b * (s' * s)) ∧
      (cobordismSpaces V G).IsTestBorder (k.transport (shift t) (shift (-t))) := by
  have h2 := QuaternionBundle.Ends.isSplitting_withWeight (W := W) (k := .inr 0)
    (hr.isExponent.const_mul ε) (a := ε) (c := ε * c (.inr 0)) (R := 0)
    (fun p hp => by rw [hr.apply_map _ p hp, mul_add]) hs
  have h4 := eventually_hasSign_append_swap (𝒮 := 𝒮) h hk₀ h₀ h𝒮₀ hb hk hη hm h2
    (eventually_withWeight_mem hr hD (c (.inr 0)) ε)
    (QuaternionBundle.Cobordism.withWeight_mem hr hL ε) (line_mem hx hy ε) e e'
  refine eventually_of_places (x := -c (.inr 0)) ?_
  filter_upwards [h4, eventually_isTestBorder hk₀ hk] with a h5 h6
  have h7 : (Sum.elim (fun _ => -1) (fun _ => 1) (.inr 0 : Fin 1 ⊕ Fin 1) : ℝ) * (2 * a + 3) +
      c (.inr 0) = 2 * a + 3 - -c (.inr 0) := by
    rw [Sum.elim_inr]
    ring
  rw [h7] at h5 h6
  simp only [sub_neg_eq_add] at h5 h6 ⊢
  exact ⟨h5, h6⟩

end Glued

/-- **The transported sign** between operators to which cylinders are joined is the product of the
signs of four framings. -/
theorem isTransportSign_joined_iff (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
    (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀) {C : ℝ → ℝ → PairPath → PairPath}
    {D : ℝ → ℝ → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hD : ∀ᶠ t in atTop, ContinuousOn (D t) (Icc 0 1) ∧ ∀ ρ ∈ Icc (0 : ℝ) 1,
      𝒮.IsOperator hr.isExponent (C t ρ) (D t ρ) ∧ D t ρ ∈ W.operators x₁ y₀)
    {L L' : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {K₁ : ℝ →ᵇ N₁.ZeroTerm} {K₀ : ℝ →ᵇ N₀.ZeroTerm}
    (hD₁ : IsSplitting atTop (W.pieces (.inl 0)) (fun a => D (2 * a + 3 - c (.inl 0)) 0)
      (L.prodMap (N₁.line K₁)))
    (hD₀ : IsSplitting atTop (W.pieces (.inr 0)) (fun a => D (2 * a + 3 + c (.inr 0)) 1)
      (L'.prodMap (N₀.line K₀)))
    (hL : L ∈ W.operators y₁ y₀) (hL' : L' ∈ W.operators x₁ x₀) (hx₁ : Tendsto K₁ atBot (𝓝 x₁))
    (hy₁ : Tendsto K₁ atTop (𝓝 y₁)) (hx₀ : Tendsto K₀ atBot (𝓝 x₀)) (hy₀ : Tendsto K₀ atTop (𝓝 y₀))
    {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns} {δ δ' : F.WeightSigns}
    (hδ : W.AreJoinedSigns x₁ y₁ x₀ y₀ σ₁ σ₀ δ δ') {b k₁ k₀ m : Border PairPath PairPath}
    {s s₁ s₀ s' τ : ℤ} (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hm : ∀ i, (fun u => m.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hk₁' : (cylinderData V₁ G₁).IsTestBorder k₁) (hk₀' : (cylinderData V₀ G₀).IsTestBorder k₀)
    (hs : 𝒮.HasSign hr.isExponent L δ b s) (hs' : 𝒮.HasSign hr.isExponent L' δ' m s')
    (hs₁ : 𝒮₁.HasSign K₁ σ₁ k₁ s₁) (hs₀ : 𝒮₀.HasSign K₀ σ₀ k₀ s₀) :
    (cobordismSpaces V G).IsTransportSign C
      (fun T => b.append (k₁.transport (shift (-T)) (shift T)))
      (fun T => (k₀.transport (shift T) (shift (-T))).append m) τ ↔
        τ = b.productSign k₁ * k₀.productSign m * (s * s₁ * (s₀ * s')) := by
  refine SobolevData.isTransportSign_iff_of_eventually_eventually (U₀ := fun ε => 𝒮.unknowns ε) ?_
  have d₁ : ∀ᶠ t in atTop, D t 0 ∈ W.operators x₁ y₀ :=
    hD.mono fun t ht => (ht.2 0 ⟨le_rfl, zero_le_one⟩).2
  have d₀ : ∀ᶠ t in atTop, D t 1 ∈ W.operators x₁ y₀ :=
    hD.mono fun t ht => (ht.2 1 ⟨zero_le_one, le_rfl⟩).2
  filter_upwards [hδ, hs, hs', hs₁, hs₀] with ε hη e e' e₁ e₀
  obtain ⟨η, hη, m₁, m₀⟩ := hη
  filter_upwards [hD, eventually_hasSign_left hr h h₁ hk₁ h𝒮₁ d₁ hD₁ hL hx₁ hy₁ hη m₁ hb hk₁' e e₁,
    eventually_hasSign_right hr h h₀ hk₀ h𝒮₀ d₀ hD₀ hL' hx₀ hy₀ hη m₀ hm hk₀' e' e₀]
    with t ⟨hc, ht⟩ u₁ u₀
  refine ⟨fun ρ hρ => (ht ρ hρ).1.domain_eq ε, fun s' => ?_⟩
  have hmem (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :=
    QuaternionBundle.Cobordism.withWeight_mem hr (ht ρ hρ).2 ε
  have h𝒟 := isOperatorClass_of_hasSign W (hmem 0 ⟨le_rfl, zero_le_one⟩) u₁.1
  rw [← 𝒮.coe_values]
  refine (Realisation.transportSign_iff_of_hasSign (R := 𝒮.realisation ε)
    (L := fun ρ => F.withWeight (hr.isExponent.const_mul ε) (D t ρ))
    (fun ρ hρ => (ht ρ hρ).1.realises ε) ?_ h𝒟 hη hmem u₁.1 u₀.1
    (fun i => ⟨_, SobolevData.append_mem_testForms hb u₁.2.2 i, rfl⟩)
    fun i => ⟨_, SobolevData.append_mem_testForms u₀.2.2 hm i, rfl⟩).trans (Eq.congr_right ?_)
  · exact hc.sub continuousOn_const
  · ring

end FurtherProofs.Orbifold
