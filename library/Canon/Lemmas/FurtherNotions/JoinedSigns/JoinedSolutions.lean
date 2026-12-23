/-
The signs of solutions over a cobordism, for orientations of the connection between the base points.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.BorderSigns
import Canon.Lemmas.FurtherNotions.JoinedSigns.CoherentSigns
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedOrientations

/-!
# Signs of solutions and joined connections

A solution over a cobordism of links with an arc is joined to the connection between the base points
by paths over the two ends.  Orientations of this connection, of the base points and of the limits
of the solution give exactly one sign of the solution.  An almost complex structure on the cobordism
gives the same sign by transport to complex linear operators.

## Main results

* `FurtherProofs.Orbifold.existsUnique_hasJoinedSign`: **there is exactly one sign.**
* `FurtherProofs.Orbifold.hasJoinedSign_iff_hasProductSign`: **the sign for an almost complex
  structure.**
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm readPath)
open OrbifoldSpace (Cover)
open QuaternionBundle.Cobordism (bothForms)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r} [T2Space X]
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {c : Fin 1 ⊕ Fin 1 → ℝ} {R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {β₁ β₀ : Form} [CompactSpace (Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (Cover (𝓡 3) N₀.Slice)] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {Q : Family F Λ} {l : Λ} {A A' : PairPath} {a a' : X → FormSpace}
  {P : ℝ → Form → Form} {μ : Set (Border PairPath PairPath)}
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
  {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {v₁ : N₁.UnitForm}
  {v₀ : N₀.UnitForm} {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric}
  {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric}

omit [CompactSpace (Cover (𝓡 3) N₁.Slice)] [CompactSpace (Cover (𝓡 3) N₀.Slice)] in
/-- **The sign of a connection** for an almost complex structure is the product of the signs of
three orientations. -/
theorem hasProductSign_iff {w : F.TwoForm} {J : Gram4} {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns}
    {δ : F.WeightSigns} {β₁ : N₁.ZeroTerm} {β₀ : N₀.ZeroTerm}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {o o₁ o₀ : Set (Border PairPath PairPath)} {s s₁ s₀ σ : ℤ}
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (h : IsCobordism V G A₀ R F r)
    (h₁ : a₁.IsReadOver J₁ N₁ R₁ r₁ v₁ 𝒮₁) (h₀ : a₀.IsReadOver J₀ N₀ R₀ r₀ v₀ 𝒮₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r Γ₁.complement R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r Γ₀.complement R₀ r₀ (c (.inr 0)))
    (hw : w.IsOf V G R r J)
    (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (hL : IsReadAs F V G R r (cobordismOperator V G P A) L)
    (hL' : F.IsDiracOver (fun x => (r x).1) L) (hLW : L ∈ W.operators β₁ β₀)
    (hδ : W.AreSmallSigns w v₁ v₀ β₁ β₀ σ₁ σ₀ δ)
    (hσ₁ : N₁.AreSmallSigns (v₁.complexPart β₁) β₁ σ₁)
    (hσ₀ : N₀.AreSmallSigns (v₀.complexPart β₀) β₀ σ₀) (hs : IsUnit s) (hs₁ : IsUnit s₁)
    (hs₀ : IsUnit s₀)
    (ho : o.Nonempty ∧ ∀ b ∈ o, (∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms) ∧
      𝒮.HasSign hr.isExponent L δ b s)
    (ho₁ : o₁.Nonempty ∧ ∀ b ∈ o₁, (cylinderData Γ₁.complement a₁.metric).IsTestBorder b ∧
      𝒮₁.HasSign (v₁.switch β₁) σ₁ b s₁)
    (ho₀ : o₀.Nonempty ∧ ∀ b ∈ o₀, (cylinderData Γ₀.complement a₀.metric).IsTestBorder b ∧
      𝒮₀.HasSign (v₀.switch β₀) σ₀ b s₀) :
    HasProductSign V G P J A o o₁ o₀ σ ↔ σ = s * s₁ * s₀ := by
  have hi := (hσ₁.eventually_isInvertible.and hσ₀.eventually_isInvertible).mono fun ε h =>
    And.intro h.1.1 h.2.1
  have key {b b₁ b₀ : Border PairPath PairPath} (hb : b ∈ o) (hb₁ : b₁ ∈ o₁) (hb₀ : b₀ ∈ o₀) :=
    hasTransportSign_iff (τ := b.productSign b₁ * σ) hr h h₁.isSphere h₀.isSphere hk₁ hk₀
      h₁.isReadBy h₀.isReadBy hw hwv hL hL' hLW hδ hi (ho.2 b hb).1 (ho₁.2 b₁ hb₁).1
        (ho₀.2 b₀ hb₀).1 (ho.2 b hb).2 (ho₁.2 b₁ hb₁).2 (ho₀.2 b₀ hb₀).2 ((hs.mul hs₁).mul hs₀)
  refine ⟨fun h1 => ?_, fun e b hb b₁ hb₁ b₀ hb₀ => (key hb hb₁ hb₀).2 (congrArg _ e)⟩
  obtain ⟨⟨b, hb⟩, -⟩ := ho
  obtain ⟨⟨b₁, hb₁⟩, -⟩ := ho₁
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := ho₀
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide)) ((key hb hb₁ hb₀).1 (h1 b hb b₁ hb₁ b₀ hb₀))

omit [CompactSpace (Cover (𝓡 3) N₁.Slice)] [CompactSpace (Cover (𝓡 3) N₀.Slice)] in
/-- Signs relative to signs at the two ends are signs for all small weights. -/
theorem areWeightSigns_of_areSmallSigns {w : F.TwoForm} {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns}
    {δ : F.WeightSigns} {c₁ β₁ : N₁.ZeroTerm} {c₀ β₀ : N₀.ZeroTerm}
    (hδ : W.AreSmallSigns w v₁ v₀ β₁ β₀ σ₁ σ₀ δ) (h₁ : N₁.AreSmallSigns c₁ β₁ σ₁)
    (h₀ : N₀.AreSmallSigns c₀ β₀ σ₀) : W.AreWeightSigns β₁ β₀ δ := by
  obtain ⟨ε₀, hε₀, -, hδ⟩ := hδ
  exact ⟨(h₁.eventually_isInvertible.and h₀.eventually_isInvertible).mono fun ε h => ⟨h.1.2, h.2.2⟩,
    ε₀, hε₀, hδ⟩

variable (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (hc : c (.inl 0) ≤ c (.inr 0))
  (h : IsCobordism V G A₀ R F r) (h₁ : a₁.IsReadOver J₁ N₁ R₁ r₁ v₁ 𝒮₁)
  (h₀ : a₀.IsReadOver J₀ N₀ R₀ r₀ v₀ 𝒮₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r Γ₁.complement R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r Γ₀.complement R₀ r₀ (c (.inr 0)))
  (hQc : Q.IsCylindrical W) (hl : Q.metric l = 1)
  (hQ : ∀ {A : PairPath} {a : X → FormSpace}, F.theory.IsField a →
    (∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) →
      IsReadAs F V G R r (cobordismOperator V G P A) (Q.operator l a))
  (hQ' : ∀ {a : X → FormSpace}, F.theory.IsField a →
    F.IsDiracOver (fun x => (r x).1) (Q.operator l a))
  (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
  (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀)
  (ha : F.theory.IsField a) (ha' : F.theory.IsField a')
  (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
  (hA' : ∀ x, (r x).2 ∈ V (r x).1 → a' x = readPath R r (A' - A₀) x)
  (hl₁ : QuaternionBundle.Ends.HasLimits W
    (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁))
      (toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀))) a)
  (hl₀ : QuaternionBundle.Ends.HasLimits W
    (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (a₁.basepoint - M₁))
      (toForm Γ₀.complement R₀ r₀ N₀.bundle (a₀.basepoint - M₀))) a')
  (hi₁ : (N₁.line (.const ℝ
    (N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hβ₁)))).IsInvertible)
  (hi₀ : (N₀.line (.const ℝ
    (N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hβ₀)))).IsInvertible)
  {b : Border PairPath PairPath} (hb : (cobordismSpaces V G).IsWeightedBorder b)
  {S : F.imaginaryForms.jets × (Fin (classBorder b).m → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder b).n → ℝ)}
  (hS : (𝒮.realisation 0).IsExtension (Q.operator l a) (classBorder b) S) (i : S.IsInvertible)
  (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
  (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀)
  (hμ : μ ∈ (cobordismSpaces V G).orientations (cobordismOperator V G P A'))
include hr hc h h₁ h₀ hk₁ hk₀ hQc hl hQ hQ' hβ₁ hβ₀ ha ha' hA hA' hl₁ hl₀ hi₁ hi₀ hb hS i ho₁ ho₀ hμ

/-- **There is exactly one sign** of a solution. -/
theorem existsUnique_hasJoinedSign : ∃! σ, ∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧
    a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
      HasJoinedSign V G P a₁.basepoint a₀.basepoint β₁ β₀ A A' {b} κ₁ κ₀ μ σ := by
  have hθ₁ := a₁.isAdmissible.2.2.2.2.2.2
  have hθ₀ := a₀.isAdmissible.2.2.2.2.2.2
  have hop {A : PairPath} {a : X → FormSpace} (ha : F.theory.IsField a)
      (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) :
      𝒮.IsOperator hr.isExponent (cobordismOperator V G P A) (Q.operator l a) := by
    obtain ⟨B, hB, e⟩ := hQ' ha
    have h1 := hQ ha hA
    rw [e] at h1 ⊢
    exact 𝒮.isOperator h hr hB h1
  let x₁ (k : Bool) : N₁.ZeroTerm := k.rec
    (N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hθ₁))
    (N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hβ₁))
  let x₀ (k : Bool) : N₀.ZeroTerm := k.rec
    (N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hθ₀))
    (N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hβ₀))
  obtain ⟨ε₁, ς₁, hς₁⟩ := SliceDatum.exists_areLimitSigns v₁ x₁
  obtain ⟨ε₀, ς₀, hς₀⟩ := SliceDatum.exists_areLimitSigns v₀ x₀
  obtain ⟨δ, δ', hδ, hδ', hj⟩ := QuaternionBundle.Cobordism.exists_areJoinedSigns W
    (hς₁.areSmallSigns (.inl false) (.inl true)) (hς₀.areSmallSigns (.inl false) (.inl true))
  have hL := operator_mem_of_hasLimits hQc hl (h₁.isSphere.isConnection_toForm hβ₁)
    (h₀.isSphere.isConnection_toForm hβ₀) ha hl₁
  have hL' := operator_mem_of_hasLimits hQc hl (h₁.isSphere.isConnection_toForm hθ₁)
    (h₀.isSphere.isConnection_toForm hθ₀) ha' hl₀
  obtain ⟨s, hs, hbs⟩ := BordismSpaces.exists_hasSign_of_isExtension hr h hL hi₁ hi₀ hδ hb hS i
  have hS' := (hop ha' hA').areSigns hr h (hQ' ha') hL' hδ'
  obtain ⟨s', hs', rfl⟩ := hS'.mem_orientations_iff.1 hμ
  obtain ⟨o₁, o₁'⟩ := o₁
  obtain ⟨o₀, o₀'⟩ := o₀
  obtain ⟨p₁, hp₁, rfl⟩ :=
    (h₁.areSigns_endOperator hθ₁ hς₁ (j := false) rfl).mem_orientations_iff.1 ho₁.1.1
  obtain ⟨q₁, hq₁, rfl⟩ :=
    (h₁.areSigns_endOperator hβ₁ hς₁ (j := true) rfl).mem_orientations_iff.1 ho₁.2.1
  obtain ⟨p₀, hp₀, rfl⟩ :=
    (h₀.areSigns_endOperator hθ₀ hς₀ (j := false) rfl).mem_orientations_iff.1 ho₀.1.1
  obtain ⟨q₀, hq₀, rfl⟩ :=
    (h₀.areSigns_endOperator hβ₀ hς₀ (j := true) rfl).mem_orientations_iff.1 ho₀.2.1
  have key (σ : ℤ) := exists_hasJoinedSign_iff (σ := σ) (i := false) (j := true) hr hc h h₁ h₀ hk₁
    hk₀ hQc hl hop hθ₁ hβ₁ hθ₀ hβ₀ ha ha' hA hA' hl₁ hl₀ hς₁ hς₀ rfl rfl rfl rfl hj hp₁ hq₁ hp₀ hq₀
    hs hs' (o := {b}) ⟨singleton_nonempty b, fun _ e => e ▸ ⟨hb.2, hbs⟩⟩
    ⟨hS'.exists_isFraming hs', fun m hm => ⟨hm.1.1.2, hm.2⟩⟩
  exact ⟨_, (key _).2 rfl, fun σ => (key σ).1⟩

/-- **The sign of a solution for an almost complex structure** is the product of those of the
solution and of the connection between the base points. -/
theorem hasJoinedSign_iff_hasProductSign {w : F.TwoForm} {J : Gram4} (hw : w.IsOf V G R r J)
    (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w) {σ : ℤ} :
    (∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
      HasJoinedSign V G P a₁.basepoint a₀.basepoint β₁ β₀ A A' {b} κ₁ κ₀ μ σ) ↔
    ∃ s s', σ = s * s' ∧ HasProductSign V G P J A {b} o₁.2 o₀.2 s ∧
      HasProductSign V G P J A' μ o₁.1 o₀.1 s' := by
  have hθ₁ := a₁.isAdmissible.2.2.2.2.2.2
  have hθ₀ := a₀.isAdmissible.2.2.2.2.2.2
  have hop {A : PairPath} {a : X → FormSpace} (ha : F.theory.IsField a)
      (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) :
      𝒮.IsOperator hr.isExponent (cobordismOperator V G P A) (Q.operator l a) := by
    obtain ⟨B, hB, e⟩ := hQ' ha
    have h1 := hQ ha hA
    rw [e] at h1 ⊢
    exact 𝒮.isOperator h hr hB h1
  let x₁ (k : Bool) : N₁.ZeroTerm := k.rec
    (N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hθ₁))
    (N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hβ₁))
  let x₀ (k : Bool) : N₀.ZeroTerm := k.rec
    (N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hθ₀))
    (N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hβ₀))
  obtain ⟨ε₁, ς₁, hς₁⟩ := SliceDatum.exists_areLimitSigns v₁ x₁
  obtain ⟨ε₀, ς₀, hς₀⟩ := SliceDatum.exists_areLimitSigns v₀ x₀
  have k₁ (i : Bool) := hς₁.areSmallSigns (.inr i) (.inl i)
  have k₀ (i : Bool) := hς₀.areSmallSigns (.inr i) (.inl i)
  obtain ⟨δ, hδ⟩ := QuaternionBundle.Cobordism.exists_areSmallSigns hwv (k₁ true) (k₀ true)
  obtain ⟨δ', hδ'⟩ := QuaternionBundle.Cobordism.exists_areSmallSigns hwv (k₁ false) (k₀ false)
  have hj := QuaternionBundle.Cobordism.AreSmallSigns.areJoinedSigns (x₁ := x₁) (x₀ := x₀)
    (i := false) (j := true) hδ hδ' hwv hς₁ hς₀
  have hL := operator_mem_of_hasLimits hQc hl (h₁.isSphere.isConnection_toForm hβ₁)
    (h₀.isSphere.isConnection_toForm hβ₀) ha hl₁
  have hL' := operator_mem_of_hasLimits hQc hl (h₁.isSphere.isConnection_toForm hθ₁)
    (h₀.isSphere.isConnection_toForm hθ₀) ha' hl₀
  have hW := areWeightSigns_of_areSmallSigns hδ (k₁ true) (k₀ true)
  have hW' := areWeightSigns_of_areSmallSigns hδ' (k₁ false) (k₀ false)
  obtain ⟨s, hs, hbs⟩ := BordismSpaces.exists_hasSign_of_isExtension hr h hL hi₁ hi₀ hW hb hS i
  have hS' := (hop ha' hA').areSigns hr h (hQ' ha') hL' hW'
  obtain ⟨s', hs', rfl⟩ := hS'.mem_orientations_iff.1 hμ
  obtain ⟨o₁, o₁'⟩ := o₁
  obtain ⟨o₀, o₀'⟩ := o₀
  have hθS₁ := h₁.areSigns_endOperator hθ₁ hς₁ (j := false) rfl
  have hβS₁ := h₁.areSigns_endOperator hβ₁ hς₁ (j := true) rfl
  have hθS₀ := h₀.areSigns_endOperator hθ₀ hς₀ (j := false) rfl
  have hβS₀ := h₀.areSigns_endOperator hβ₀ hς₀ (j := true) rfl
  obtain ⟨p₁, hp₁, rfl⟩ := hθS₁.mem_orientations_iff.1 ho₁.1.1
  obtain ⟨q₁, hq₁, rfl⟩ := hβS₁.mem_orientations_iff.1 ho₁.2.1
  obtain ⟨p₀, hp₀, rfl⟩ := hθS₀.mem_orientations_iff.1 ho₀.1.1
  obtain ⟨q₀, hq₀, rfl⟩ := hβS₀.mem_orientations_iff.1 ho₀.2.1
  have hb' : ({b} : Set (Border PairPath PairPath)).Nonempty ∧ ∀ b' ∈ ({b} : Set _),
      (∀ i, (fun u => b'.Q u i) ∈ (cobordismSpaces V G).testForms) ∧
        𝒮.HasSign hr.isExponent (Q.operator l a) δ b' s :=
    ⟨singleton_nonempty b, fun _ e => e ▸ ⟨hb.2, hbs⟩⟩
  refine (exists_hasJoinedSign_iff (i := false) (j := true) hr hc h h₁ h₀ hk₁ hk₀ hQc hl hop hθ₁ hβ₁
    hθ₀ hβ₀ ha ha' hA hA' hl₁ hl₀ hς₁ hς₀ rfl rfl rfl rfl hj hp₁ hq₁ hp₀ hq₀ hs hs' hb'
      ⟨hS'.exists_isFraming hs', fun m hm => ⟨hm.1.1.2, hm.2⟩⟩).trans ?_
  have e (τ : ℤ) := hasProductSign_iff (σ := τ) hr h h₁ h₀ hk₁ hk₀ hw hwv (hQ ha hA) (hQ' ha) hL hδ
    (k₁ true) (k₀ true) hs hq₁ hq₀ hb' ⟨hβS₁.exists_isFraming hq₁, fun m hm => ⟨hm.1.1, hm.2⟩⟩
      ⟨hβS₀.exists_isFraming hq₀, fun m hm => ⟨hm.1.1, hm.2⟩⟩
  have e' (τ : ℤ) := hasProductSign_iff (σ := τ) hr h h₁ h₀ hk₁ hk₀ hw hwv (hQ ha' hA') (hQ' ha')
    hL' hδ' (k₁ false) (k₀ false) hs' hp₁ hp₀
      ⟨hS'.exists_isFraming hs', fun m hm => ⟨hm.1.1.2, hm.2⟩⟩
      ⟨hθS₁.exists_isFraming hp₁, fun m hm => ⟨hm.1.1, hm.2⟩⟩
      ⟨hθS₀.exists_isFraming hp₀, fun m hm => ⟨hm.1.1, hm.2⟩⟩
  refine ⟨fun h1 => ⟨_, _, ?_, (e _).2 rfl, (e' _).2 rfl⟩, ?_⟩
  · rw [h1]
    ring
  · rintro ⟨t, t', rfl, h1, h2⟩
    rw [(e t).1 h1, (e' t').1 h2]
    ring

end FurtherProofs.Orbifold
