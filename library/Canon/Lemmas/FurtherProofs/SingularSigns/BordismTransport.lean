/-
The transported sign of framings over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RelativeSigns
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.DiracOver
import Canon.Lemmas.FurtherProofs.SingularCobordism.PlacedBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.TransportedSigns

/-!
# Transported signs over a cobordism

The linearised operator of a connection over a cobordism changes to a complex linear operator, such
as its complex linear part, from the incoming to the outgoing end.  At both ends of this path the
operator is glued from an operator over the cobordism and one over the cylinder over an end.  So
transport along the path compares the framings of the connection with those of its limits.

## Main definition

* `SingularInstanton.HasHomotopySign`: the sign of framings for a path to a complex linear operator.

## Main results

* `FurtherProofs.Orbifold.hasHomotopySign_iff`: this sign is the product of those of the framings.
* `FurtherProofs.Orbifold.hasTransportSign_iff`: **the official sign of a connection over a
  cobordism** is the product of the signs of the framings.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace SingularInstanton

/-- Transport along the operators `D s`, for functions `s` of the time, from `D 0` to the complex
linear operator `D 1` carries the borders `b₁ T` of `D 0` glued to the operator of its incoming
limit at the time `-T` to `σ` times the framing `b₀` of the outgoing limit, where `σ` is `1` or
`-1`.  For the operators between the linearised operator and its complex linear part this is
`SingularInstanton.HasTransportSign`. -/
def HasHomotopySign (W : ℝ → Set ℍ[ℝ]) (G J : Gram4) (D : (ℝ → ℝ) → PairPath → PairPath)
    (b₁ : ℝ → Border PairPath PairPath) (b₀ : Border PairPath PairPath) (σ : ℤ) : Prop :=
  let S := cobordismSpaces W G
  let complexFramings := {f | S.IsComplexFraming (D fun _ => 1) (oneFormStructure J)
    (valueStructure G J) f}
  (σ = 1 ∨ σ = -1) ∧ complexFramings.Nonempty ∧ ∀ f ∈ complexFramings,
    S.IsTransportSign (fun T r => D (gluingCutoff T r)) b₁
      (fun T => f.append (b₀.transport (shift T) (shift (-T)))) σ

end SingularInstanton

namespace FloerAnalysis.Orientation.Realisation

open FurtherProofs.InstantonKnot (BorderFunction)

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E W' E' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 Q0' : Set (U → ℝ)}
  {R : Realisation U0 T0 Q0 W E} {R' : Realisation U0 T0 Q0' W' E'} {a : W ≃L[ℝ] W'}
  {c : E ≃L[ℝ] E'} {L : W →L[ℝ] E} {σ : BorderFunction W E} {b : Border U T} {s : ℤ}

/-- Signs which are carried over by isomorphisms. -/
theorem HasSign.of_carried (ha : ∀ u, R'.emb u = a (R.emb u)) (hc : ∀ f, R'.tgt f = c (R.tgt f))
    (h : R'.HasSign (c.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap) (σ.carried a c)
      b s) : R.HasSign L σ b s := by
  obtain ⟨S, hS, i, rfl⟩ := h
  refine ⟨FurtherProofs.InstantonKnot.carried a.symm c.symm S, ⟨hS.mem, fun x p => ?_,
    fun u p => ?_⟩, FurtherProofs.InstantonKnot.isInvertible_carried i, rfl⟩
  · have h1 := hS.fst_eq (a x) p
    change c.symm (S (a x, p)).1 = _
    rw [h1]
    simp [hc]
  · have h1 := hS.snd_eq u p
    rw [ha] at h1
    exact h1

end FloerAnalysis.Orientation.Realisation

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsSplitting Multiplies Orients)

set_option maxSynthPendingDepth 3

section Slice

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram} {𝒮 : WeightedSpaces N V G} {ε : ℝ}

theorem WeightedSpaces.surjective_emb_forms : Function.Surjective (𝒮.forms ε).emb :=
  N.bundle.toPairJets.symm.surjective.comp (𝒮.areWeightedPaths ε).surjective_emb

/-- Signs of operators on pairs are signs of operators on one-forms. -/
theorem WeightedSpaces.hasSign_forms {c : ℝ →ᵇ N.ZeroTerm}
    {σ : BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} {b : Border SectionClass SectionClass}
    {s : ℤ} (h : (𝒮.realisation ε).HasSign (N.pairLine c)
      (σ.carried N.bundle.toPairJets (toPairs N.frame)) b s) :
    (𝒮.forms ε).HasSign (N.line c) σ b s := by
  rw [SliceDatum.pairLine_eq] at h
  exact h.of_carried (fun u => (N.bundle.toPairJets.apply_symm_apply _).symm)
    fun f => ((toPairs N.frame).apply_symm_apply _).symm

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r} [T2Space X]

section Placed

variable {κ : Type*} {N : κ → SliceDatum (𝓡 3)} {ς : κ → ℝ} {W : F.Ends N ς} {k : κ}
  {V' : Set ℍ[ℝ]} {G' R' : Gram} {A' : Form} {r' : (N k).Slice → ℍ[ℝ]} {c : ℝ}

/-- **Borders over the cobordism and over the cylinder over an end** which are moved apart. -/
theorem eventually_hasSign_append (h : IsCobordism V G A₀ R F r)
    (hk : W.IsReadAt k V R r V' R' r' c)
    (h' : IsSphere V' G' A' R' (N k).bundle r') {𝒮' : WeightedSpaces (N k) V' G'}
    (h𝒮' : 𝒮'.IsReadBy R' r') {b b' : Border PairPath PairPath}
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hb' : (cylinderData V' G').IsTestBorder b')
    {ε : ℝ} {𝒟 𝒟₁ : Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    {𝒟₂ : Set ((N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    {γ δ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    {σ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    {D : Ioi (0 : ℝ) → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {K : ℝ →ᵇ (N k).ZeroTerm}
    (hγ : Orients 𝒟 γ) (hm : Multiplies atTop (W.pieces k) 1 𝒟 γ 𝒟₁ δ 𝒟₂ σ)
    (hD : IsSplitting atTop (W.pieces k) D (L.prodMap ((N k).line K)))
    (hD' : ∀ᶠ a in atTop, D a ∈ 𝒟)
    (hL : L ∈ 𝒟₁) (hK : (N k).line K ∈ 𝒟₂) {s s' : ℤ}
    (hs : (𝒮.realisation ε).HasSign L δ (classBorder b) s)
    (hs' : (𝒮'.realisation ε).HasSign ((N k).pairLine K)
      (σ.carried (N k).bundle.toPairJets (toPairs (N k).frame)) (classBorder b') s') :
    ∀ᶠ a : Ioi (0 : ℝ) in atTop, (𝒮.realisation ε).HasSign (D a) γ
      (classBorder (b.append (b'.transport (shift (ς k * (2 * a + 3) + c))
        (shift (-(ς k * (2 * a + 3) + c)))))) (b.productSign b' * (s * s')) := by
  have h0 : InstantonKnot.IsExhausting atTop (W.pieces k) :=
    W.isEndSystem.isExhausting_pieces k (ImaginaryForm 4) _ _
  have h1 := Realisation.HasSign.eventually_append h0
    (isPlaced_core (𝒮 := 𝒮) h (hs.elim fun _ hS => hS.1.mem) hb)
    (isPlaced_end (𝒮 := 𝒮) h hk h' h𝒮' hb' ε) (𝒮.surjective_emb ε) 𝒮'.surjective_emb_forms hD hγ hm
    hD' hL hK hs (WeightedSpaces.hasSign_forms hs')
  refine h1.mono fun a h2 => ?_
  rw [one_mul] at h2
  rw [classBorder_append, classBorder_transport hb']
  exact h2

/-- **Borders over the cylinder over an end and over the cobordism** which are moved apart. -/
theorem eventually_hasSign_append_swap (h : IsCobordism V G A₀ R F r)
    (hk : W.IsReadAt k V R r V' R' r' c)
    (h' : IsSphere V' G' A' R' (N k).bundle r') {𝒮' : WeightedSpaces (N k) V' G'}
    (h𝒮' : 𝒮'.IsReadBy R' r') {b b' : Border PairPath PairPath}
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hb' : (cylinderData V' G').IsTestBorder b')
    {ε : ℝ} {𝒟 𝒟₁ : Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    {𝒟₂ : Set ((N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    {γ δ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    {σ : BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    {D : Ioi (0 : ℝ) → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {K : ℝ →ᵇ (N k).ZeroTerm}
    (hγ : Orients 𝒟 γ) (hm : Multiplies atTop (fun a => (W.pieces k a).swap) 1 𝒟 γ 𝒟₂ σ 𝒟₁ δ)
    (hD : IsSplitting atTop (W.pieces k) D (L.prodMap ((N k).line K)))
    (hD' : ∀ᶠ a in atTop, D a ∈ 𝒟)
    (hL : L ∈ 𝒟₁) (hK : (N k).line K ∈ 𝒟₂) {s s' : ℤ}
    (hs : (𝒮.realisation ε).HasSign L δ (classBorder b) s)
    (hs' : (𝒮'.realisation ε).HasSign ((N k).pairLine K)
      (σ.carried (N k).bundle.toPairJets (toPairs (N k).frame)) (classBorder b') s') :
    ∀ᶠ a : Ioi (0 : ℝ) in atTop, (𝒮.realisation ε).HasSign (D a) γ
      (classBorder ((b'.transport (shift (ς k * (2 * a + 3) + c))
        (shift (-(ς k * (2 * a + 3) + c)))).append b)) (b'.productSign b * (s' * s)) := by
  have h0 : InstantonKnot.IsExhausting atTop (W.pieces k) :=
    W.isEndSystem.isExhausting_pieces k (ImaginaryForm 4) _ _
  have h1 := Realisation.HasSign.eventually_append h0.swap
    (isPlaced_end (𝒮 := 𝒮) h hk h' h𝒮' hb' ε)
    (isPlaced_core (𝒮 := 𝒮) h (hs.elim fun _ hS => hS.1.mem) hb)
    𝒮'.surjective_emb_forms (𝒮.surjective_emb ε)
    (fun ε hε => (hD ε hε).mono fun _ h => h.swap) hγ hm hD' hK hL
    (WeightedSpaces.hasSign_forms hs') hs
  refine h1.mono fun a h2 => ?_
  rw [one_mul] at h2
  rw [classBorder_append, classBorder_transport hb']
  exact h2

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] in
/-- Borders over the cylinder over an end which are moved far out. -/
theorem eventually_isTestBorder (hk : W.IsReadAt k V R r V' R' r' c)
    {b' : Border PairPath PairPath} (hb' : (cylinderData V' G').IsTestBorder b') :
    ∀ᶠ a : Ioi (0 : ℝ) in atTop, (cobordismSpaces V G).IsTestBorder
      (b'.transport (shift (ς k * (2 * a + 3) + c)) (shift (-(ς k * (2 * a + 3) + c)))) := by
  refine hb'.eventually_transport (fun _ => rfl) fun C => ?_
  filter_upwards [eventually_ge_atTop (⟨max 1 C, by simp⟩ : Ioi (0 : ℝ))] with a ha t ht
  have h1 : C ≤ a.1 := (le_max_right _ _).trans ha
  have h2 : 0 < ς k * (t + ς k * (2 * a + 3)) := by
    have h3 : |ς k| = 1 := ((W.endAt k).toEnd (W.sign_mul_self k)).toEnd.abs_sign
    have h4 := neg_abs_le (ς k * t)
    rw [abs_mul, h3, one_mul] at h4
    have h5 : ς k * (t + ς k * (2 * a + 3)) = ς k * t + (2 * a + 3) := by
      linear_combination (2 * a.1 + 3) * W.sign_mul_self k
    have h6 := a.2
    rw [h5]
    simp only [mem_Ioi] at h6
    linarith
  have h3 := hk.slice_eq _ h2
  rwa [add_assoc] at h3

end Placed

open InstantonKnot (complexSigns IsOperatorClass)

/-- Operators with given limits are a class if one of them is framed. -/
theorem isOperatorClass_of_hasSign {κ : Type*} [Fintype κ] {N : κ → SliceDatum (𝓡 3)}
    {ς : κ → ℝ} (W : F.Ends N ς) {β : ∀ k, (N k).ZeroTerm} {ε : ℝ}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hL : L ∈ W.operators β)
    {γ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    {b : Border SectionClass SectionClass} {s : ℤ} (h : (𝒮.realisation ε).HasSign L γ b s) :
    IsOperatorClass (W.operators β) where
  sub_mem := InstantonKnot.sub_mem_of_mem_endClass fun k =>
    W.isEndSystem.isExhausting_pieces k (ImaginaryForm 4) _ _
  exists_isInvertible := by
    obtain ⟨S, hS, i, -⟩ := h
    refine ⟨_, _, S, ?_, i⟩
    rw [hS.corner_eq]
    exact hL

/-- Late places on an end are late times. -/
theorem eventually_of_places {p : ℝ → Prop} {x : ℝ}
    (h : ∀ᶠ a : Ioi (0 : ℝ) in atTop, p (2 * a + 3 - x)) : ∀ᶠ t in atTop, p t := by
  obtain ⟨a₀, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2 * a₀ + 3 - x)] with t ht
  have h1 : a₀ ≤ (t - 3 + x) / 2 := by linarith
  have h2 := h ⟨(t - 3 + x) / 2, a₀.2.trans_le h1⟩ h1
  rwa [show 2 * ((t - 3 + x) / 2) + 3 - x = t by ring] at h2

variable {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {c : Fin 1 ⊕ Fin 1 → ℝ}
  (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
  {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {𝒮₁ : WeightedSpaces N₁ V₁ G₁} {𝒮₀ : WeightedSpaces N₀ V₀ G₀}
  {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm} {w : F.TwoForm} {J : Gram4} {β₁ : N₁.ZeroTerm}
  {β₀ : N₀.ZeroTerm} {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns} {δ : F.WeightSigns}

section Glued

variable {ε : ℝ} {γ δ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  {ρ₁ : BorderFunction N₁.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₁.frame.cylinder.volume)}
  {ρ₀ : BorderFunction N₀.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N₀.frame.cylinder.volume)}
  {L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {γ₁ : N₁.ZeroTerm}
  {γ₀ : N₀.ZeroTerm} {b b' : Border PairPath PairPath} {s s' : ℤ} (h : IsCobordism V G A₀ R F r)
  (hL : L ∈ W.operators β₁ β₀) (hC : C ∈ W.operators γ₁ γ₀)
include h hL hC

/-- **The beginning of the change.** -/
private theorem eventually_hasSign_left (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁)
    (hγ : Orients (W.operators (γ₁ - ε • .id ℝ _) (β₀ - ε • .id ℝ _)) γ)
    (hm : Multiplies atTop (W.pieces (.inl 0)) 1
      (W.operators (γ₁ - ε • .id ℝ _) (β₀ - ε • .id ℝ _)) γ
      (W.operators (β₁ - ε • .id ℝ _) (β₀ - ε • .id ℝ _)) δ
      (N₁.lines (-1) (β₁ - ε • .id ℝ _) (γ₁ - ε • .id ℝ _)) ρ₁)
    {a : ℝ →ᵇ N₁.ZeroTerm} (ha : ∀ t, a t = (1 - endTransition t) • β₁ + endTransition t • γ₁)
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hb' : (cylinderData V₁ G₁).IsTestBorder b')
    (hs : (𝒮.realisation ε).HasSign (F.withWeight (hr.isExponent.const_mul ε) L) δ
      (classBorder b) s)
    (hs' : (𝒮₁.realisation ε).HasSign (N₁.pairLine (a - .const ℝ (ε • .id ℝ _)))
      (ρ₁.carried N₁.bundle.toPairJets (toPairs N₁.frame)) (classBorder b') s') :
    ∀ᶠ t in atTop, (𝒮.realisation ε).HasSign
      (F.withWeight (hr.isExponent.const_mul ε) (F.switch (hr.isBoundedCutoff t) L C)) γ
      (classBorder (b.append (b'.transport (shift (-t)) (shift t))))
        (b.productSign b' * (s * s')) ∧
      (cobordismSpaces V G).IsTestBorder (b'.transport (shift (-t)) (shift t)) := by
  have h2 := QuaternionBundle.Ends.isSplitting_withWeight (W := W) (k := .inl 0)
    (hr.isExponent.const_mul ε) (a := ε) (c := ε * c (.inl 0)) (R := 0)
    (fun p hp => by rw [hr.apply_map _ p hp, mul_add])
    (QuaternionBundle.Cobordism.isSplitting_switch_left hr hL hC ha)
  have h4 := eventually_hasSign_append (𝒮 := 𝒮) h hk₁ h₁ h𝒮₁ hb hb' hγ hm h2
    (.of_forall fun a => QuaternionBundle.Cobordism.withWeight_mem hr
      (QuaternionBundle.Cobordism.switch_mem hr hL hC _) ε)
    (QuaternionBundle.Cobordism.withWeight_mem hr hL ε)
    (SliceDatum.line_transition_mem ha ε).1 hs hs'
  refine eventually_of_places (x := c (.inl 0)) ?_
  filter_upwards [h4, eventually_isTestBorder hk₁ hb'] with a h5 h6
  have h7 : (Sum.elim (fun _ => -1) (fun _ => 1) (.inl 0 : Fin 1 ⊕ Fin 1) : ℝ) * (2 * a + 3) +
      c (.inl 0) = -(2 * a + 3 - c (.inl 0)) := by
    rw [Sum.elim_inl]
    ring
  rw [h7, neg_neg] at h5 h6
  exact ⟨h5, h6⟩

/-- **The end of the change.** -/
private theorem eventually_hasSign_right (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀)
    (hγ : Orients (W.operators (γ₁ - ε • .id ℝ _) (β₀ - ε • .id ℝ _)) γ)
    (hm : Multiplies atTop (W.pieces (.inr 0)) 1
      (W.operators (γ₁ - ε • .id ℝ _) (β₀ - ε • .id ℝ _)) γ
      (W.operators (γ₁ - ε • .id ℝ _) (γ₀ - ε • .id ℝ _)) δ
      (N₀.lines 1 (γ₀ - ε • .id ℝ _) (β₀ - ε • .id ℝ _)) ρ₀)
    {a : ℝ →ᵇ N₀.ZeroTerm} (ha : ∀ t, a t = (1 - endTransition t) • β₀ + endTransition t • γ₀)
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hb' : (cylinderData V₀ G₀).IsTestBorder b')
    (hs : (𝒮.realisation ε).HasSign (F.withWeight (hr.isExponent.const_mul ε) C) δ
      (classBorder b) s)
    (hs' : (𝒮₀.realisation ε).HasSign (N₀.pairLine (a - .const ℝ (ε • .id ℝ _)))
      (ρ₀.carried N₀.bundle.toPairJets (toPairs N₀.frame)) (classBorder b') s') :
    ∀ᶠ t in atTop, (𝒮.realisation ε).HasSign
      (F.withWeight (hr.isExponent.const_mul ε) (F.switch (hr.isBoundedCutoff (-t)) L C)) γ
      (classBorder (b.append (b'.transport (shift t) (shift (-t)))))
        (b.productSign b' * (s * s')) ∧
      (cobordismSpaces V G).IsTestBorder (b'.transport (shift t) (shift (-t))) := by
  have h2 := QuaternionBundle.Ends.isSplitting_withWeight (W := W) (k := .inr 0)
    (hr.isExponent.const_mul ε) (a := ε) (c := ε * c (.inr 0)) (R := 0)
    (fun p hp => by rw [hr.apply_map _ p hp, mul_add])
    (QuaternionBundle.Cobordism.isSplitting_switch_right hr hL hC ha)
  have h4 := eventually_hasSign_append (𝒮 := 𝒮) h hk₀ h₀ h𝒮₀ hb hb' hγ hm h2
    (.of_forall fun a => QuaternionBundle.Cobordism.withWeight_mem hr
      (QuaternionBundle.Cobordism.switch_mem hr hL hC _) ε)
    (QuaternionBundle.Cobordism.withWeight_mem hr hC ε) (SliceDatum.line_transition_mem ha ε).2 hs
    hs'
  refine eventually_of_places (x := -c (.inr 0)) ?_
  filter_upwards [h4, eventually_isTestBorder hk₀ hb'] with a h5 h6
  have h7 : (Sum.elim (fun _ => -1) (fun _ => 1) (.inr 0 : Fin 1 ⊕ Fin 1) : ℝ) * (2 * a + 3) +
      c (.inr 0) = 2 * a + 3 - -c (.inr 0) := by
    rw [Sum.elim_inr]
    ring
  rw [h7] at h5 h6
  simp only [sub_neg_eq_add] at h5 h6 ⊢
  exact ⟨h5, h6⟩

/-- **Transport to a complex linear operator** with a small weight compares the signs of the
framings.  The operators `D a` change from `L` to `C` at the time `-a`. -/
theorem eventually_transportSign_iff (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀)
    (hδ : W.AreRelativeSigns w (β₁ - ε • .id ℝ _) (γ₁ - ε • .id ℝ _) (β₀ - ε • .id ℝ _)
      (γ₀ - ε • .id ℝ _) ρ₁ ρ₀ δ) {D : ℝ → PairPath → PairPath}
    (hD : ∀ a, 𝒮.IsOperator hr.isExponent (D a) (F.switch (hr.isBoundedCutoff a) L C))
    {a₁ : ℝ →ᵇ N₁.ZeroTerm} (ha₁ : ∀ t, a₁ t = (1 - endTransition t) • β₁ + endTransition t • γ₁)
    {a₀ : ℝ →ᵇ N₀.ZeroTerm} (ha₀ : ∀ t, a₀ t = (1 - endTransition t) • β₀ + endTransition t • γ₀)
    {b₁ b₀ f : Border PairPath PairPath} {s₁ s₀ : ℤ}
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hb₁ : (cylinderData V₁ G₁).IsTestBorder b₁) (hb₀ : (cylinderData V₀ G₀).IsTestBorder b₀)
    (hf : ∀ i, (fun u => f.Q u i) ∈ (cobordismSpaces V G).testForms) (hfm : Even f.m)
    (hs : (𝒮.realisation ε).HasSign (F.withWeight (hr.isExponent.const_mul ε) L) δ
      (classBorder b) s)
    (hs₁ : (𝒮₁.realisation ε).HasSign (N₁.pairLine (a₁ - .const ℝ (ε • .id ℝ _)))
      (ρ₁.carried N₁.bundle.toPairJets (toPairs N₁.frame)) (classBorder b₁) s₁)
    (hs₀ : (𝒮₀.realisation ε).HasSign (N₀.pairLine (a₀ - .const ℝ (ε • .id ℝ _)))
      (ρ₀.carried N₀.bundle.toPairJets (toPairs N₀.frame)) (classBorder b₀) s₀)
    (hfs : (𝒮.realisation ε).HasSign (F.withWeight (hr.isExponent.const_mul ε) C)
      (complexSigns w.jetStructure w.lpStructure) (classBorder f) 1) :
    ∀ᶠ t in atTop, ∀ s', TransportSign
      (fun x => (cobordismSpaces V G).extend (D (t - 2 * x * t)) ε) (𝒮.unknowns ε)
      ((cobordismSpaces V G).values ε) (cobordismSpaces V G).forms
      (classBorder (b.append (b₁.transport (shift (-t)) (shift t))))
      (classBorder (f.append (b₀.transport (shift t) (shift (-t))))) s' ↔
        s' = b.productSign b₁ * (s * s₁ * s₀) := by
  obtain ⟨γ, hγ, m₁, m₀⟩ := hδ.exists_multiplies
  filter_upwards [eventually_hasSign_left hr h hL hC h₁ hk₁ h𝒮₁ hγ m₁ ha₁ hb hb₁ hs hs₁,
    eventually_hasSign_right hr h hL hC h₀ hk₀ h𝒮₀ hγ m₀ ha₀ hf hb₀ hfs hs₀] with t e₁ e₀ s'
  have hmem (a : ℝ) := QuaternionBundle.Cobordism.withWeight_mem hr
    (QuaternionBundle.Cobordism.switch_mem hr hL hC a) ε
  have h0 : t - 2 * 0 * t = t := by ring
  have h1 : t - 2 * 1 * t = -t := by ring
  have h2 : f.productSign b₀ = 1 := (hfm.mul_right _).neg_one_pow
  rw [← 𝒮.coe_values]
  refine (Realisation.transportSign_iff_of_hasSign (R := 𝒮.realisation ε)
    (L := fun x => F.withWeight (hr.isExponent.const_mul ε)
      (F.switch (hr.isBoundedCutoff (t - 2 * x * t)) L C))
    (fun x _ => (hD _).realises ε) ?_ (isOperatorClass_of_hasSign W (hmem t) e₁.1) hγ
    (fun x _ => hmem _) (by simpa only [h0] using e₁.1) (by simpa only [h1] using e₀.1)
    (fun i => ⟨_, SobolevData.append_mem_testForms hb e₁.2.2 i, rfl⟩)
    fun i => ⟨_, SobolevData.append_mem_testForms hf e₀.2.2 i, rfl⟩).trans (Eq.congr_right ?_)
  · exact (((QuaternionBundle.continuous_switch hr.isBoundedCutoff L C).comp (by fun_prop)).sub
      continuous_const).continuousOn
  · rw [h2, one_mul, one_mul]
    ring

end Glued

private theorem gluingCutoff_eq (t x : ℝ) :
    gluingCutoff t x = fun y => endTransition (y + (t - 2 * x * t)) :=
  funext fun y => by rw [gluingCutoff, add_sub_assoc]

/-- Complex signs over a cobordism are signs for all small weights. -/
theorem areWeightSigns_complexSigns
    (hw : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (N₁.line (.const ℝ (v₁.complexPart β₁ - ε • .id ℝ _))).IsInvertible ∧
        (N₀.line (.const ℝ (v₀.complexPart β₀ - ε • .id ℝ _))).IsInvertible) :
    W.AreWeightSigns (v₁.complexPart β₁) (v₀.complexPart β₀)
      fun _ => complexSigns w.jetStructure w.lpStructure := by
  obtain ⟨ε₀, hε₀, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hi
  exact ⟨hi, ε₀, hε₀, _, (QuaternionBundle.Cobordism.isMoving_operators
    (fun ε => (h ε.2).1) fun ε => (h ε.2).2).orientsMoving_complexSigns
      w.jetStructure_comp_self w.lpStructure_comp_self fun ε _ hL => hw.isAlmostComplex hL fun
        | .inl _ => QuaternionBundle.Cobordism.line_sub_comp_jetStructure v₁ β₁ ε
        | .inr _ => QuaternionBundle.Cobordism.line_sub_comp_jetStructure v₀ β₀ ε⟩

/-- Operators over the cobordism which are read over the orbifold. -/
theorem IsReadAs.isOperator (h : IsCobordism V G A₀ R F r) {D : PairPath → PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : IsReadAs F V G R r D L) (hL' : F.IsDiracOver (fun x => (r x).1) L) :
    𝒮.IsOperator hr.isExponent D L := by
  obtain ⟨B, hB, rfl⟩ := hL'
  exact 𝒮.isOperator h hr hB hL

section Homotopy

variable (h : IsCobordism V G A₀ R F r) (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
  (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
  (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀) (hw : w.IsOf V G R r J)
include h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw

/-- **Transport to a complex linear operator** compares the signs of the framings.  The operators
`D s` change from `L` to `C` along the function `s` of the time. -/
theorem hasHomotopySign_iff {L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {γ₁ : N₁.ZeroTerm} {γ₀ : N₀.ZeroTerm} (hL : L ∈ W.operators β₁ β₀) (hC : C ∈ W.operators γ₁ γ₀)
    (hC' : F.IsDiracOver (fun x => (r x).1) C) (hc : C ∘L w.jetStructure = w.lpStructure ∘L C)
    {D : (ℝ → ℝ) → PairPath → PairPath}
    (hD : ∀ {s : ℝ → ℝ} (hs : T.IsBoundedCutoff fun x => s (r x).1),
      𝒮.IsOperator hr.isExponent (D s) (F.switch hs L C))
    (hγ : W.AreWeightSigns γ₁ γ₀ fun _ => complexSigns w.jetStructure w.lpStructure)
    (hδ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), W.AreRelativeSigns w (β₁ - ε • .id ℝ _) (γ₁ - ε • .id ℝ _)
      (β₀ - ε • .id ℝ _) (γ₀ - ε • .id ℝ _) (σ₁ ε) (σ₀ ε) (δ ε))
    {b b₁ b₀ : Border PairPath PairPath} {s : ℝ → ℤ} {s₁ s₀ : ℤ}
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hb₁ : (cylinderData V₁ G₁).IsTestBorder b₁) (hb₀ : (cylinderData V₀ G₀).IsTestBorder b₀)
    (hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (𝒮.realisation ε).HasSign
      (F.withWeight (hr.isExponent.const_mul ε) L) (δ ε) (classBorder b) (s ε))
    {a₁ : ℝ →ᵇ N₁.ZeroTerm} (ha₁ : ∀ t, a₁ t = (1 - endTransition t) • β₁ + endTransition t • γ₁)
    {a₀ : ℝ →ᵇ N₀.ZeroTerm} (ha₀ : ∀ t, a₀ t = (1 - endTransition t) • β₀ + endTransition t • γ₀)
    (hs₁ : 𝒮₁.HasSign a₁ σ₁ b₁ s₁) (hs₀ : 𝒮₀.HasSign a₀ σ₀ b₀ s₀) {τ : ℤ} :
    HasHomotopySign V G J D (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ τ ↔
      (τ = 1 ∨ τ = -1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), τ = b.productSign b₁ * (s ε * s₁ * s₀) := by
  have hD' : 𝒮.IsOperator hr.isExponent (D fun _ => 1) C :=
    F.switch_one (isBoundedCutoff_const T 1) L C ▸ hD (s := fun _ => 1) (isBoundedCutoff_const T 1)
  have key {f : Border PairPath PairPath}
      (hf : (cobordismSpaces V G).IsComplexFraming (D fun _ => 1) (oneFormStructure J)
        (valueStructure G J) f) :
      (cobordismSpaces V G).IsTransportSign (fun T r => D (gluingCutoff T r))
        (fun T => b.append (b₁.transport (shift (-T)) (shift T)))
        (fun T => f.append (b₀.transport (shift T) (shift (-T)))) τ ↔
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), τ = b.productSign b₁ * (s ε * s₁ * s₀) := by
    simp only [gluingCutoff_eq]
    refine SobolevData.isTransportSign_iff_eventually (U₀ := fun ε => 𝒮.unknowns ε) ?_
    filter_upwards [hδ, hs, hs₁, hs₀, hD'.hasSign_of_isComplexFraming hr h hC hγ hw hc hf] with ε
      hδ k k₁ k₀ kf
    filter_upwards [eventually_transportSign_iff hr h hL hC h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hδ
      (D := fun a => D fun x => endTransition (x + a)) (fun a => hD (hr.isBoundedCutoff a)) ha₁ ha₀
      hb hb₁ hb₀ hf.1.2 hf.even.1 k k₁ k₀ kf] with t h4
    exact ⟨fun x _ => (hD (hr.isBoundedCutoff _)).domain_eq ε, h4⟩
  obtain ⟨f, hf⟩ := hD'.exists_isComplexFraming hr h hC' hC hγ hw hc
  exact and_congr_right fun _ => ⟨fun ⟨_, h3⟩ => (key hf).1 (h3 f hf),
    fun h3 => ⟨⟨f, hf⟩, fun f hf => (key hf).2 h3⟩⟩

/-- **The official sign of a connection over a cobordism** is the product of the signs of the
framings. -/
theorem hasTransportSign_iff
    (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    {P : ℝ → Form → Form} {A : PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : IsReadAs F V G R r (cobordismOperator V G P A) L)
    (hL' : F.IsDiracOver (fun x => (r x).1) L) (hLW : L ∈ W.operators β₁ β₀)
    (hδ : W.AreSmallSigns w v₁ v₀ β₁ β₀ σ₁ σ₀ δ)
    (hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (N₁.line (.const ℝ (v₁.complexPart β₁ - ε • .id ℝ _))).IsInvertible ∧
        (N₀.line (.const ℝ (v₀.complexPart β₀ - ε • .id ℝ _))).IsInvertible)
    {b b₁ b₀ : Border PairPath PairPath} {s s₁ s₀ τ : ℤ}
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hb₁ : (cylinderData V₁ G₁).IsTestBorder b₁)
    (hb₀ : (cylinderData V₀ G₀).IsTestBorder b₀) (hs : 𝒮.HasSign hr.isExponent L δ b s)
    (hs₁ : 𝒮₁.HasSign (v₁.switch β₁) σ₁ b₁ s₁) (hs₀ : 𝒮₀.HasSign (v₀.switch β₀) σ₀ b₀ s₀)
    (hu : IsUnit (s * s₁ * s₀)) :
    HasTransportSign V G P J (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ A τ ↔
      τ = b.productSign b₁ * (s * s₁ * s₀) := by
  obtain ⟨ε₀, hε₀, hδ, -⟩ := hδ
  have h1 := hasHomotopySign_iff hr h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hLW
    (QuaternionBundle.Cobordism.complexPart_mem hLW hwv) (hL'.complexPart w)
    (w.complexPart_comp_jetStructure L) (D := deformedOperator V G P J A)
    (fun hs => (hL.deformedOperator h hw hs).isOperator hr h (hL'.deform w hs))
    (areWeightSigns_complexSigns hwv hi) (mem_of_superset (Ioc_mem_nhdsGT hε₀) hδ) hb hb₁ hb₀
    (s := fun _ => s) hs (a₁ := v₁.switch β₁) (fun _ => rfl) (a₀ := v₀.switch β₀) (fun _ => rfl) hs₁
    hs₀ (τ := τ)
  rw [eventually_const] at h1
  refine h1.trans ⟨And.right, fun h2 => ⟨?_, h2⟩⟩
  rw [h2, ← Int.isUnit_iff]
  exact (isUnit_neg_one.pow _).mul hu

end Homotopy

end FurtherProofs.Orbifold
