/-
The sign of a solution over a cobordism of links with an arc for orientations of paths.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.BasePaths
import Canon.Lemmas.InstantonFloer.PathComplex.JoinedConnections
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedSolutions

/-!
# Signs of solutions and orientations of paths

A solution over a cobordism of links with an arc is joined to the connection between the base points
by paths over the two ends.  It carries the orientations of the paths over the incoming end to those
of the paths over the outgoing end.

## Main definition

* `SingularInstanton.IsJoinedProduct`: the sign by which a connection carries orientations of paths.

## Main results

* `FurtherProofs.Orbifold.exists_isJoinedProduct`: a solution has a sign.
* `SingularInstanton.exists_hasJoinedSign_iff_isJoinedProduct`: **the sign of a solution** for
  orientations of the base points and of the limits.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton

open FurtherProofs.Orbifold

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀}

/-- For a connection `A` from `β₁` to `β₀` and a connection `A'` from `θ₁` to `θ₀` over a cobordism,
the orientations `o` of `D_A` and `μ` of `D_{A'}` and the elements `κ₁` of `Λ(θ₁, β₁)` and `κ₀` of
`Λ(θ₀, β₀)` satisfy `o κ₁ = σ κ₀ μ`, and `σ` is `1` or `-1`.

A path `B₁` from `θ₁` to `β₁` at the time `-T`, followed by `A`, and `A'`, followed by a path `B₀`
from `θ₀` to `β₀` at the time `T`, both go from `θ₁` to `β₀`.  Transport along the segment between
these connections carries the product of `o` and `κ₁` to that of `κ₀` and `μ`, with the sign `σ`.
The paths are constant outside of a bounded interval. -/
def IsJoinedProduct {θ₁ θ₀ β₁ β₀ : Form} (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form)
    (A A' : PairPath) (o : Set (Border PairPath PairPath)) (κ₁ : a₁.PathOrientation θ₁ β₁)
    (κ₀ : a₀.PathOrientation θ₀ β₀) (μ : Set (Border PairPath PairPath)) (σ : ℤ) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ ∀ (B₁ : a₁.paths θ₁ β₁) (B₀ : a₀.paths θ₀ β₀),
    (∀ᶠ t in atBot, B₁.1 t = θ₁ ∧ B₀.1 t = θ₀) → (∀ᶠ t in atTop, B₁.1 t = β₁ ∧ B₀.1 t = β₀) →
    ∀ b ∈ o, ∀ k₁ ∈ κ₁.orientation B₁, ∀ k₀ ∈ κ₀.orientation B₀, ∀ m ∈ μ,
      (cobordismSpaces W G).IsTransportSign
        (fun T r => cobordismOperator W G P
          ((1 - r) • (A + fun t => (0, B₁.1 (t + T) - β₁)) +
            r • (A' + fun t => (0, B₀.1 (t - T) - θ₀))))
        (fun T => b.append (k₁.transport (shift (-T)) (shift T)))
        (fun T => (k₀.transport (shift T) (shift (-T))).append m)
        (b.productSign k₁ * k₀.productSign m * σ)

/-- **The sign of a connection** for orientations of the base points and of its limits is that for
the orientations of paths which these give. -/
theorem exists_hasJoinedSign_iff_isJoinedProduct {W : ℝ → Set ℍ[ℝ]} {G : Gram4}
    {P : ℝ → Form → Form} {A A' : PairPath} {β₁ β₀ : Form} {J₁ : TangentField Γ₁.link}
    {J₀ : TangentField Γ₀.link} {o μ : Set (Border PairPath PairPath)}
    {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀)
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀)
    {κ₁ : a₁.PathOrientation a₁.basepoint β₁} {κ₀ : a₀.PathOrientation a₀.basepoint β₀}
    (h₁ : ∀ p ∈ o₁.1, ∀ q ∈ o₁.2, κ₁.HasEnds J₁ p q 1)
    (h₀ : ∀ p ∈ o₀.1, ∀ q ∈ o₀.2, κ₀.HasEnds J₀ p q 1)
    (hu : ∃! σ, ∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
      HasJoinedSign W G P a₁.basepoint a₀.basepoint β₁ β₀ A A' o κ₁ κ₀ μ σ)
    (hp : ∃ σ, IsJoinedProduct W G P A A' o κ₁ κ₀ μ σ) {σ : ℤ} :
    (∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
      HasJoinedSign W G P a₁.basepoint a₀.basepoint β₁ β₀ A A' o κ₁ κ₀ μ σ) ↔
    IsJoinedProduct W G P A A' o κ₁ κ₀ μ σ := by
  have key {σ : ℤ} (h : IsJoinedProduct W G P A A' o κ₁ κ₀ μ σ) :
      ∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
        HasJoinedSign W G P a₁.basepoint a₀.basepoint β₁ β₀ A A' o κ₁ κ₀ μ σ := by
    refine ⟨_, _, (AuxData.isPathOrientation_iff_hasEnds ha₁ hβ₁ ho₁).2 h₁,
      (AuxData.isPathOrientation_iff_hasEnds ha₀ hβ₀ ho₀).2 h₀, h.1, fun b hb k₁ hk₁ k₀ hk₀ m hm =>
        ?_⟩
    have h2 := h.2 _ _ ?_ ?_ b hb k₁ hk₁ k₀ hk₀ m hm
    · refine (congrArg (fun D => (cobordismSpaces W G).IsTransportSign D _ _ _) ?_).mp h2
      funext T r
      refine congrArg₂ (fun x y => cobordismOperator W G P ((1 - r) • (A + x) + r • (A' + y)))
        (funext fun t => Prod.ext rfl ?_) (funext fun t => Prod.ext rfl ?_)
      · exact add_sub_cancel_left _ _
      · simp only [endPath]
        module
    · filter_upwards [eventually_le_atBot (-1)] with t ht
      simp [endPath, endTransition_eq_one ht]
    · filter_upwards [eventually_ge_atTop 0] with t ht
      simp [endPath, endTransition_eq_zero ht]
  refine ⟨fun h => ?_, key⟩
  obtain ⟨τ, hτ⟩ := hp
  rwa [hu.unique h (key hτ)]

end SingularInstanton

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm readPath)
open OrbifoldSpace (Cover)
open QuaternionBundle.Cobordism (bothForms)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r} [T2Space X]
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {c : Fin 1 ⊕ Fin 1 → ℝ} {R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {θ₁ θ₀ β₁ β₀ : Form} [CompactSpace (Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (Cover (𝓡 3) N₀.Slice)] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {Q : Family F Λ} {l : Λ} {A A' : PairPath} {a a' : X → FormSpace}
  {P : ℝ → Form → Form} {μ : Set (Border PairPath PairPath)}
  {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {v₁ : N₁.UnitForm}
  {v₀ : N₀.UnitForm} {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric}
  {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric}

/-- **A solution has a sign** for orientations of the paths over the two ends. -/
theorem exists_isJoinedProduct (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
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
    (hθ₁ : θ₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hθ₀ : θ₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀)
    (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀)
    (ha : F.theory.IsField a) (ha' : F.theory.IsField a')
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hA' : ∀ x, (r x).2 ∈ V (r x).1 → a' x = readPath R r (A' - A₀) x)
    (hl₁ : QuaternionBundle.Ends.HasLimits W
      (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁))
        (toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀))) a)
    (hl₀ : QuaternionBundle.Ends.HasLimits W
      (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (θ₁ - M₁))
        (toForm Γ₀.complement R₀ r₀ N₀.bundle (θ₀ - M₀))) a')
    (hi₁ : (N₁.line (.const ℝ
      (N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hβ₁)))).IsInvertible)
    (hi₀ : (N₀.line (.const ℝ
      (N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hβ₀)))).IsInvertible)
    {b : Border PairPath PairPath} (hb : (cobordismSpaces V G).IsWeightedBorder b)
    {S : F.imaginaryForms.jets × (Fin (classBorder b).m → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder b).n → ℝ)}
    (hS : (𝒮.realisation 0).IsExtension (Q.operator l a) (classBorder b) S) (i : S.IsInvertible)
    (hμ : μ ∈ (cobordismSpaces V G).orientations (cobordismOperator V G P A'))
    (κ₁ : a₁.PathOrientation θ₁ β₁) (κ₀ : a₀.PathOrientation θ₀ β₀) :
    ∃ σ, IsJoinedProduct V G P A A' {b} κ₁ κ₀ μ σ := by
  have hop {A : PairPath} {a : X → FormSpace} (ha : F.theory.IsField a)
      (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) :
      𝒮.IsOperator hr.isExponent (cobordismOperator V G P A) (Q.operator l a) := by
    obtain ⟨B, hB, e⟩ := hQ' ha
    have h1 := hQ ha hA
    rw [e] at h1 ⊢
    exact 𝒮.isOperator h hr hB h1
  obtain ⟨σ₁, hσ₁⟩ := SliceDatum.exists_areSmallSigns
    (N₁.term.inner_limitTerm (h₁.isSphere.isConnection_toForm hθ₁))
    (N₁.term.inner_limitTerm (h₁.isSphere.isConnection_toForm hβ₁))
  obtain ⟨σ₀, hσ₀⟩ := SliceDatum.exists_areSmallSigns
    (N₀.term.inner_limitTerm (h₀.isSphere.isConnection_toForm hθ₀))
    (N₀.term.inner_limitTerm (h₀.isSphere.isConnection_toForm hβ₀))
  obtain ⟨δ, δ', hδ, hδ', hj⟩ := QuaternionBundle.Cobordism.exists_areJoinedSigns W hσ₁ hσ₀
  have hL := operator_mem_of_hasLimits hQc hl (h₁.isSphere.isConnection_toForm hβ₁)
    (h₀.isSphere.isConnection_toForm hβ₀) ha hl₁
  have hL' := operator_mem_of_hasLimits hQc hl (h₁.isSphere.isConnection_toForm hθ₁)
    (h₀.isSphere.isConnection_toForm hθ₀) ha' hl₀
  obtain ⟨s, hs, hbs⟩ := BordismSpaces.exists_hasSign_of_isExtension hr h hL hi₁ hi₀ hδ hb hS i
  have hS' := (hop ha' hA').areSigns hr h (hQ' ha') hL' hδ'
  obtain ⟨s', hs', rfl⟩ := hS'.mem_orientations_iff.1 hμ
  obtain ⟨s₁, hs₁, e₁⟩ := h₁.exists_orientation_eq hθ₁ hβ₁ hσ₁ κ₁
  obtain ⟨s₀, hs₀, e₀⟩ := h₀.exists_orientation_eq hθ₀ hβ₀ hσ₀ κ₀
  refine ⟨s * s₁ * (s₀ * s'), Int.isUnit_iff.1 ((hs.mul hs₁).mul (hs₀.mul hs')),
    fun B₁ B₀ hd hd' b' hb' k₁ hk₁' k₀ hk₀' m hm => ?_⟩
  obtain rfl := mem_singleton_iff.1 hb'
  rw [e₁] at hk₁'
  rw [e₀] at hk₀'
  obtain ⟨D₁, hD₁⟩ := eventually_atBot.1 hd
  obtain ⟨D₂, hD₂⟩ := eventually_atTop.1 hd'
  have p₁ := (h₁.isPathOver hθ₁ hβ₁ B₁).isEndedPath.isConnectionPath
  have p₀ := (h₀.isPathOver hθ₀ hβ₀ B₀).isEndedPath.isConnectionPath
  exact (isTransportSign_paths_iff (D := max (-D₁) D₂) hr h h₁.isSphere h₀.isSphere hk₁ hk₀
    h₁.isReadBy h₀.isReadBy hQc hl hop hθ₁ hβ₁ hθ₀ hβ₀ ha ha' hA hA' hl₁ hl₀ p₁ p₀
    ⟨fun t ht => (hD₁ t (by linarith [le_max_left (-D₁) D₂])).1,
      fun t ht => (hD₂ t ((le_max_right _ _).trans ht)).1⟩
    ⟨fun t ht => (hD₁ t (by linarith [le_max_left (-D₁) D₂])).2,
      fun t ht => (hD₂ t ((le_max_right _ _).trans ht)).2⟩
    (K₁ := h₁.pathTerm hθ₁ hβ₁ B₁) (K₀ := h₀.pathTerm hθ₀ hβ₀ B₀) (fun _ => rfl) (fun _ => rfl) hj
    hb.2 hm.1.1.2 hk₁'.1.1 hk₀'.1.1 hbs hm.2 hk₁'.2 hk₀'.2).2 rfl

end FurtherProofs.Orbifold
