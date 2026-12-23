/-
The orientation of the connection between the base points that an almost complex structure gives.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedSolutions

/-!
# Orientations and almost complex structures

An almost complex structure on a cobordism of links with an arc and framings of the base points of
the two ends give an orientation of the connection between the base points.  For this orientation
the sign of a solution compares the orientations of its two limits.

## Main results

* `FurtherProofs.Orbifold.setOf_hasProductSign_mem`: **the orientation.**
* `FurtherProofs.Orbifold.hasJoinedSign_setOf_iff`: **the signs of solutions** for it.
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
  {P : ℝ → Form → Form} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {v₁ : N₁.UnitForm}
  {v₀ : N₀.UnitForm} {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric}
  {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric} {w : F.TwoForm} {J : Gram4}
  {τ₁ τ₀ : Border PairPath PairPath}

variable (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
  (h : IsCobordism V G A₀ R F r) (h₁ : a₁.IsReadOver J₁ N₁ R₁ r₁ v₁ 𝒮₁)
  (h₀ : a₀.IsReadOver J₀ N₀ R₀ r₀ v₀ 𝒮₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r Γ₁.complement R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r Γ₀.complement R₀ r₀ (c (.inr 0)))
  (hw : w.IsOf V G R r J)
  (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
  (hQc : Q.IsCylindrical W) (hl : Q.metric l = 1)
  (hQ : ∀ {A : PairPath} {a : X → FormSpace}, F.theory.IsField a →
    (∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) →
      IsReadAs F V G R r (cobordismOperator V G P A) (Q.operator l a))
  (hQ' : ∀ {a : X → FormSpace}, F.theory.IsField a →
    F.IsDiracOver (fun x => (r x).1) (Q.operator l a))
  (ha' : F.theory.IsField a')
  (hA' : ∀ x, (r x).2 ∈ V (r x).1 → a' x = readPath R r (A' - A₀) x)
  (hl₀ : QuaternionBundle.Ends.HasLimits W
    (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (a₁.basepoint - M₁))
      (toForm Γ₀.complement R₀ r₀ N₀.bundle (a₀.basepoint - M₀))) a')
include hr h h₁ h₀ hk₁ hk₀ hw hwv hQc hl hQ hQ' ha' hA' hl₀

/-- **The orientation of the connection between the base points** which an almost complex structure
and framings of the base points give.  It compares the orientations of the base points of these
framings. -/
theorem setOf_hasProductSign_mem {o₁ o₀ : Set (Border PairPath PairPath)}
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint) (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint)
    (hτ₁ : τ₁ ∈ o₁) (hτ₀ : τ₀ ∈ o₀) {μ : Set (Border PairPath PairPath)}
    (hμ : μ = {m | (cobordismSpaces V G).IsFraming (cobordismOperator V G P A') m ∧
      HasProductSign V G P J A' {m} {τ₁} {τ₀} 1}) :
    μ ∈ (cobordismSpaces V G).orientations (cobordismOperator V G P A') ∧ μ.Nonempty ∧
      HasProductSign V G P J A' μ o₁ o₀ 1 := by
  have hθ₁ := a₁.isAdmissible.2.2.2.2.2.2
  have hθ₀ := a₀.isAdmissible.2.2.2.2.2.2
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  have hop : 𝒮.IsOperator hr.isExponent (cobordismOperator V G P A') (Q.operator l a') := by
    obtain ⟨B, hB, e⟩ := hQ' ha'
    have h1 := hQ ha' hA'
    rw [e] at h1 ⊢
    exact 𝒮.isOperator h hr hB h1
  obtain ⟨ε₁, ς₁, hς₁⟩ := SliceDatum.exists_areLimitSigns v₁ fun _ : Unit =>
    N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hθ₁)
  obtain ⟨ε₀, ς₀, hς₀⟩ := SliceDatum.exists_areLimitSigns v₀ fun _ : Unit =>
    N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hθ₀)
  have k₁ := hς₁.areSmallSigns (.inr ()) (.inl ())
  have k₀ := hς₀.areSmallSigns (.inr ()) (.inl ())
  obtain ⟨δ, hδ⟩ := QuaternionBundle.Cobordism.exists_areSmallSigns hwv k₁ k₀
  have hL := operator_mem_of_hasLimits hQc hl (h₁.isSphere.isConnection_toForm hθ₁)
    (h₀.isSphere.isConnection_toForm hθ₀) ha' hl₀
  have hS := hop.areSigns hr h (hQ' ha') hL (areWeightSigns_of_areSmallSigns hδ k₁ k₀)
  have hS₁ := h₁.areSigns_endOperator hθ₁ hς₁ (j := ()) rfl
  have hS₀ := h₀.areSigns_endOperator hθ₀ hς₀ (j := ()) rfl
  obtain ⟨p₁, hp₁, rfl⟩ := hS₁.mem_orientations_iff.1 ho₁.1
  obtain ⟨p₀, hp₀, rfl⟩ := hS₀.mem_orientations_iff.1 ho₀.1
  have key {o o₁ o₀ : Set (Border PairPath PairPath)} {s σ : ℤ} (hs : IsUnit s)
      (ho : o.Nonempty ∧ ∀ b ∈ o, (∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms) ∧
        𝒮.HasSign hr.isExponent (Q.operator l a') δ b s)
      (ho₁ : o₁.Nonempty ∧ ∀ b ∈ o₁, (cylinderData Γ₁.complement a₁.metric).IsTestBorder b ∧
        𝒮₁.HasSign (v₁.switch (N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hθ₁)))
          (ς₁ (.inl ()) (.inr ())) b p₁)
      (ho₀ : o₀.Nonempty ∧ ∀ b ∈ o₀, (cylinderData Γ₀.complement a₀.metric).IsTestBorder b ∧
        𝒮₀.HasSign (v₀.switch (N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hθ₀)))
          (ς₀ (.inl ()) (.inr ())) b p₀) :=
    hasProductSign_iff (σ := σ) hr h h₁ h₀ hk₁ hk₀ hw hwv (hQ ha' hA') (hQ' ha') hL hδ k₁ k₀ hs hp₁
      hp₀ ho ho₁ ho₀
  have e1 := Int.isUnit_mul_self (hp₁.mul hp₀)
  have q₁ := hS₁.exists_isFraming hp₁
  have q₀ := hS₀.exists_isFraming hp₀
  obtain rfl : μ = (cobordismSpaces V G).signClass (cobordismOperator V G P A')
      (𝒮.HasSign hr.isExponent (Q.operator l a') δ) (p₁ * p₀) := by
    refine hμ.trans (Set.ext fun m => and_congr_right fun hm => ?_)
    obtain ⟨s, hs, h1⟩ := hS.exists_sign hm
    rw [key hs ⟨singleton_nonempty m, fun _ e => e ▸ ⟨hm.1.2, h1⟩⟩
      ⟨singleton_nonempty τ₁, fun _ e => e ▸ ⟨hτ₁.1.1, hτ₁.2⟩⟩
      ⟨singleton_nonempty τ₀, fun _ e => e ▸ ⟨hτ₀.1.1, hτ₀.2⟩⟩]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · obtain rfl : s = p₁ * p₀ := by linear_combination -p₁ * p₀ * h2 - s * e1
      exact h1
    · rw [hS.unique hm h1 h2, mul_assoc, e1]
  exact ⟨hS.signClass_mem (hp₁.mul hp₀), hS.exists_isFraming (hp₁.mul hp₀),
    (key (hp₁.mul hp₀) ⟨hS.exists_isFraming (hp₁.mul hp₀), fun m hm => ⟨hm.1.1.2, hm.2⟩⟩
      ⟨q₁, fun m hm => ⟨hm.1.1, hm.2⟩⟩ ⟨q₀, fun m hm => ⟨hm.1.1, hm.2⟩⟩).2
        (by rw [mul_assoc, e1])⟩

variable (hc : c (.inl 0) ≤ c (.inr 0))
  (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
  (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀) (ha : F.theory.IsField a)
  (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
  (hl₁ : QuaternionBundle.Ends.HasLimits W
    (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁))
      (toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀))) a)
  (hi₁ : (N₁.line (.const ℝ
    (N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hβ₁)))).IsInvertible)
  (hi₀ : (N₀.line (.const ℝ
    (N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hβ₀)))).IsInvertible)
  {b : Border PairPath PairPath} (hb : (cobordismSpaces V G).IsWeightedBorder b)
  {S : F.imaginaryForms.jets × (Fin (classBorder b).m → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder b).n → ℝ)}
  (hS : (𝒮.realisation 0).IsExtension (Q.operator l a) (classBorder b) S) (i : S.IsInvertible)
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
  (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
  (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀)
include hc hβ₁ hβ₀ ha hA hl₁ hi₁ hi₀ hb hS i ho₁ ho₀

/-- **The sign of a solution for an almost complex structure**, for the orientation that this
structure gives, compares the orientations of the two limits. -/
theorem hasJoinedSign_setOf_iff (hτ₁ : τ₁ ∈ o₁.1) (hτ₀ : τ₀ ∈ o₀.1)
    {μ : Set (Border PairPath PairPath)}
    (hμ : μ = {m | (cobordismSpaces V G).IsFraming (cobordismOperator V G P A') m ∧
      HasProductSign V G P J A' {m} {τ₁} {τ₀} 1}) {σ : ℤ} :
    (∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
      HasJoinedSign V G P a₁.basepoint a₀.basepoint β₁ β₀ A A' {b} κ₁ κ₀ μ σ) ↔
    HasProductSign V G P J A {b} o₁.2 o₀.2 σ := by
  obtain ⟨h1, ⟨m, hm⟩, h2⟩ := setOf_hasProductSign_mem hr h h₁ h₀ hk₁ hk₀ hw hwv hQc hl hQ hQ' ha'
    hA' hl₀ ho₁.1 ho₀.1 hτ₁ hτ₀ hμ
  refine (hasJoinedSign_iff_hasProductSign hr hc h h₁ h₀ hk₁ hk₀ hQc hl hQ hQ' hβ₁ hβ₀ ha ha' hA
    hA' hl₁ hl₀ hi₁ hi₀ hb hS i ho₁ ho₀ h1 hw hwv).trans
      ⟨?_, fun h3 => ⟨σ, 1, (mul_one σ).symm, h3, h2⟩⟩
  rintro ⟨s, s', rfl, h3, h4⟩
  obtain ⟨-, ⟨f, hf⟩, h5⟩ := h4 m hm τ₁ hτ₁ τ₀ hτ₀
  have h6 := (h5 f hf).unique ((h2 m hm τ₁ hτ₁ τ₀ hτ₀).2.2 f hf)
  rwa [mul_left_cancel₀ (pow_ne_zero _ (by decide)) h6, mul_one]

end FurtherProofs.Orbifold
