/-
The sign by which orientations of connections over a cobordism and of paths over its ends differ.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedFields
import Canon.Lemmas.FurtherNotions.JoinedSigns.PathOrientations

/-!
# Orientations of joined connections

Two connections over a cobordism of links with an arc are compared by paths that join their limits.
The orientations of the connections and of the limits have signs, and the sign of the comparison is
their product.

## Main results

* `FurtherProofs.Orbifold.hasJoinedSign_iff`: the sign for orientations of the paths.
* `FurtherProofs.Orbifold.exists_hasJoinedSign_iff`: **the sign for orientations of the limits.**
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (readPath)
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
  {K₁ : ℝ →ᵇ N₁.ZeroTerm} {K₀ : ℝ →ᵇ N₀.ZeroTerm} {P : ℝ → Form → Form} {δ δ' : F.WeightSigns}
  {o κ₁ κ₀ μ : Set (Border PairPath PairPath)} {s s' σ : ℤ}

/-- **The sign of joined connections** is the product of the signs of the four orientations. -/
theorem hasJoinedSign_iff {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ : Gram} {𝒮₁ : WeightedSpaces N₁ V₁ G₁}
    {𝒮₀ : WeightedSpaces N₀ V₀ G₀} {θ₁ θ₀ : Form}
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (hc : c (.inl 0) ≤ c (.inr 0))
    (h : IsCobordism V G A₀ R F r) (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀)
    (hQc : Q.IsCylindrical W) (hl : Q.metric l = 1)
    (hQ : ∀ {A : PairPath} {a : X → FormSpace}, F.theory.IsField a →
      (∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) →
        𝒮.IsOperator hr.isExponent (cobordismOperator V G P A) (Q.operator l a))
    (hθ₁ : θ₁ ∈ configurationSpace V₁ G₁ M₁) (hβ₁ : β₁ ∈ configurationSpace V₁ G₁ M₁)
    (hθ₀ : θ₀ ∈ configurationSpace V₀ G₀ M₀) (hβ₀ : β₀ ∈ configurationSpace V₀ G₀ M₀)
    (ha : F.theory.IsField a) (ha' : F.theory.IsField a')
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hA' : ∀ x, (r x).2 ∈ V (r x).1 → a' x = readPath R r (A' - A₀) x)
    (hl₁ : QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁))
      (toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀))) a)
    (hl₀ : QuaternionBundle.Ends.HasLimits W (bothForms (toForm V₁ R₁ r₁ N₁.bundle (θ₁ - M₁))
      (toForm V₀ R₀ r₀ N₀.bundle (θ₀ - M₀))) a')
    (hK₁ : N₁.term.AreJoinedTerms (h₁.isConnection_toForm hβ₁) (h₁.isConnection_toForm hθ₁) K₁)
    (hK₀ : N₀.term.AreJoinedTerms (h₀.isConnection_toForm hβ₀) (h₀.isConnection_toForm hθ₀) K₀)
    {σ₁ : N₁.WeightSigns} {σ₀ : N₀.WeightSigns}
    (hδ : W.AreJoinedSigns (N₁.term.limitTerm (h₁.isConnection_toForm hθ₁))
      (N₁.term.limitTerm (h₁.isConnection_toForm hβ₁))
      (N₀.term.limitTerm (h₀.isConnection_toForm hθ₀))
      (N₀.term.limitTerm (h₀.isConnection_toForm hβ₀)) σ₁ σ₀ δ δ') {s₁ s₀ : ℤ}
    (hu : IsUnit (s * s₁ * (s₀ * s')))
    (ho : o.Nonempty ∧ ∀ b ∈ o, (∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms) ∧
      𝒮.HasSign hr.isExponent (Q.operator l a) δ b s)
    (hμ : μ.Nonempty ∧ ∀ m ∈ μ, (∀ i, (fun u => m.Q u i) ∈ (cobordismSpaces V G).testForms) ∧
      𝒮.HasSign hr.isExponent (Q.operator l a') δ' m s')
    (hκ₁ : κ₁.Nonempty ∧ ∀ k ∈ κ₁, (cylinderData V₁ G₁).IsTestBorder k ∧ 𝒮₁.HasSign K₁ σ₁ k s₁)
    (hκ₀ : κ₀.Nonempty ∧ ∀ k ∈ κ₀, (cylinderData V₀ G₀).IsTestBorder k ∧ 𝒮₀.HasSign K₀ σ₀ k s₀) :
    HasJoinedSign V G P θ₁ θ₀ β₁ β₀ A A' o κ₁ κ₀ μ σ ↔ σ = s * s₁ * (s₀ * s') := by
  have key {b k₁ k₀ m : Border PairPath PairPath} (hb : b ∈ o) (h1 : k₁ ∈ κ₁) (h2 : k₀ ∈ κ₀)
      (hm : m ∈ μ) := isTransportSign_between_iff (σ := b.productSign k₁ * k₀.productSign m * σ) hr
    hc h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hQc hl hQ hθ₁ hβ₁ hθ₀ hβ₀ ha ha' hA hA' hl₁ hl₀ hK₁ hK₀ hδ
    (ho.2 b hb).1 (hμ.2 m hm).1 (hκ₁.2 k₁ h1).1 (hκ₀.2 k₀ h2).1 (ho.2 b hb).2 (hμ.2 m hm).2
    (hκ₁.2 k₁ h1).2 (hκ₀.2 k₀ h2).2
  refine ⟨fun ⟨_, h5⟩ => ?_, fun e => ⟨Int.isUnit_iff.1 (e ▸ hu), fun b hb k₁ h1 k₀ h2 m hm =>
    (key hb h1 h2 hm).2 (congrArg _ e)⟩⟩
  obtain ⟨⟨b, hb⟩, -⟩ := ho
  obtain ⟨⟨m, hm⟩, -⟩ := hμ
  obtain ⟨⟨k₁, h1⟩, -⟩ := hκ₁
  obtain ⟨⟨k₀, h2⟩, -⟩ := hκ₀
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
    ((key hb h1 h2 hm).1 (h5 b hb k₁ h1 k₀ h2 m hm))

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {v₁ : N₁.UnitForm}
  {v₀ : N₀.UnitForm} {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric}
  {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric} {ι : Type*} {x₁ : ι → N₁.ZeroTerm}
  {x₀ : ι → N₀.ZeroTerm} {ε₁ ε₀ : ℝ} {ς₁ : ι ⊕ ι → ι ⊕ ι → N₁.WeightSigns}
  {ς₀ : ι ⊕ ι → ι ⊕ ι → N₀.WeightSigns} {i j : ι}

/-- **The sign of joined connections** for orientations of their limits is the product of the signs
of all orientations. -/
theorem exists_hasJoinedSign_iff (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
    (hc : c (.inl 0) ≤ c (.inr 0)) (h : IsCobordism V G A₀ R F r)
    (h₁ : a₁.IsReadOver J₁ N₁ R₁ r₁ v₁ 𝒮₁) (h₀ : a₀.IsReadOver J₀ N₀ R₀ r₀ v₀ 𝒮₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r Γ₁.complement R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r Γ₀.complement R₀ r₀ (c (.inr 0)))
    (hQc : Q.IsCylindrical W) (hl : Q.metric l = 1)
    (hQ : ∀ {A : PairPath} {a : X → FormSpace}, F.theory.IsField a →
      (∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) →
        𝒮.IsOperator hr.isExponent (cobordismOperator V G P A) (Q.operator l a))
    (hθ₁ : a₁.basepoint ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (hθ₀ : a₀.basepoint ∈ configurationSpace Γ₀.complement a₀.metric M₀)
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
    (hς₁ : SliceDatum.AreLimitSigns v₁ x₁ ε₁ ς₁) (hς₀ : SliceDatum.AreLimitSigns v₀ x₀ ε₀ ς₀)
    (hi₁ : N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hθ₁) = x₁ i)
    (hj₁ : N₁.term.limitTerm (h₁.isSphere.isConnection_toForm hβ₁) = x₁ j)
    (hi₀ : N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hθ₀) = x₀ i)
    (hj₀ : N₀.term.limitTerm (h₀.isSphere.isConnection_toForm hβ₀) = x₀ j)
    (hδ : W.AreJoinedSigns (x₁ i) (x₁ j) (x₀ i) (x₀ j) (ς₁ (.inl j) (.inl i))
      (ς₀ (.inl j) (.inl i)) δ δ') {p₁ q₁ p₀ q₀ : ℤ} (hp₁ : IsUnit p₁) (hq₁ : IsUnit q₁)
    (hp₀ : IsUnit p₀) (hq₀ : IsUnit q₀) (hs : IsUnit s) (hs' : IsUnit s')
    (ho : o.Nonempty ∧ ∀ b ∈ o, (∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms) ∧
      𝒮.HasSign hr.isExponent (Q.operator l a) δ b s)
    (hμ : μ.Nonempty ∧ ∀ m ∈ μ, (∀ i, (fun u => m.Q u i) ∈ (cobordismSpaces V G).testForms) ∧
      𝒮.HasSign hr.isExponent (Q.operator l a') δ' m s') :
    (∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁
        ((cylinderData Γ₁.complement a₁.metric).signClass (endOperator Γ₁.complement a₁.metric
            a₁.perturbation (unitField a₁.metric J₁.toFun) a₁.basepoint)
          (𝒮₁.HasSign (v₁.switch (x₁ i)) (ς₁ (.inl i) (.inr i))) p₁,
        (cylinderData Γ₁.complement a₁.metric).signClass (endOperator Γ₁.complement a₁.metric
            a₁.perturbation (unitField a₁.metric J₁.toFun) β₁)
          (𝒮₁.HasSign (v₁.switch (x₁ j)) (ς₁ (.inl j) (.inr j))) q₁) κ₁ ∧
      a₀.IsPathOrientation J₀ β₀
        ((cylinderData Γ₀.complement a₀.metric).signClass (endOperator Γ₀.complement a₀.metric
            a₀.perturbation (unitField a₀.metric J₀.toFun) a₀.basepoint)
          (𝒮₀.HasSign (v₀.switch (x₀ i)) (ς₀ (.inl i) (.inr i))) p₀,
        (cylinderData Γ₀.complement a₀.metric).signClass (endOperator Γ₀.complement a₀.metric
            a₀.perturbation (unitField a₀.metric J₀.toFun) β₀)
          (𝒮₀.HasSign (v₀.switch (x₀ j)) (ς₀ (.inl j) (.inr j))) q₀) κ₀ ∧
      HasJoinedSign V G P a₁.basepoint a₀.basepoint β₁ β₀ A A' o κ₁ κ₀ μ σ) ↔
    σ = s * (p₁ * q₁) * (p₀ * q₀ * s') := by
  obtain ⟨K₁, hK₁⟩ := N₁.term.exists_areJoinedTerms (h₁.isSphere.isConnection_toForm hβ₁)
    (h₁.isSphere.isConnection_toForm hθ₁)
  obtain ⟨K₀, hK₀⟩ := N₀.term.exists_areJoinedTerms (h₀.isSphere.isConnection_toForm hβ₀)
    (h₀.isSphere.isConnection_toForm hθ₀)
  have e₁ (κ) := h₁.isPathOrientation_iff (κ := κ) hβ₁ hς₁ hj₁ hθ₁ hi₁ hK₁ hp₁ hq₁
  have e₀ (κ) := h₀.isPathOrientation_iff (κ := κ) hβ₀ hς₀ hj₀ hθ₀ hi₀ hK₀ hp₀ hq₀
  have aK₁ := h₁.areSigns_endPath hβ₁ hς₁ hj₁ hθ₁ hi₁ hK₁
  have aK₀ := h₀.areSigns_endPath hβ₀ hς₀ hj₀ hθ₀ hi₀ hK₀
  simp only [e₁, e₀, exists_and_left, exists_eq_left]
  rw [← hi₁, ← hj₁, ← hi₀, ← hj₀] at hδ
  exact hasJoinedSign_iff hr hc h h₁.isSphere h₀.isSphere hk₁ hk₀ h₁.isReadBy h₀.isReadBy hQc hl hQ
    hθ₁ hβ₁ hθ₀ hβ₀ ha ha' hA hA' hl₁ hl₀ hK₁ hK₀ hδ
      ((hs.mul (hp₁.mul hq₁)).mul ((hp₀.mul hq₀).mul hs')) ho hμ
      ⟨aK₁.exists_isFraming (hp₁.mul hq₁), fun k hk => ⟨hk.1.1, hk.2⟩⟩
      ⟨aK₀.exists_isFraming (hp₀.mul hq₀), fun k hk => ⟨hk.1.1, hk.2⟩⟩

end FurtherProofs.Orbifold
