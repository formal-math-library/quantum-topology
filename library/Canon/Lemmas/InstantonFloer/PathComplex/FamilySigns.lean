/-
The signs of isolated solutions over a family of cobordisms from orientations of paths.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.JoinedProducts
import Canon.Lemmas.FurtherNotions.JoinedSigns.FamilyJoined

/-!
# Signs over a family of cobordisms and the two-element sets `Λ(β)`

For a family of cobordisms with translated pieces, an isolated solution `A` from `β₁` to `β₀` at one
parameter carries elements of `Λ(β₁)` to elements of `Λ(β₀)`, for an I-orientation of the cobordism
at this parameter.  The operator `D_A` is completed by the derivatives of the equations along the
parameters.

## Main result

* `FurtherProofs.Orbifold.IsFamilyReading.hasSign_iff_isJoinedProduct`: **the sign of an isolated
  solution.**
-/

open scoped Manifold Quaternion Topology
open Set SingularInstanton TranslationFamily MeasureTheory
open Metric (sphere)
open FurtherProofs.InstantonKnot (ImaginaryForm IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (Cover)
open QuaternionBundle.Cobordism (bothForms)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4}
  {r : X → ℝ × ℍ[ℝ]} {N₁ N₀ : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (Cover (𝓡 3) N₀.Slice)]
  {Z : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {M₁ M₀ : Form}
  {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {c : Fin 1 ⊕ Fin 1 → ℝ} {v₁ : N₁.UnitForm}
  {v₀ : N₀.UnitForm} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {n n₁ n₀ : ℕ} {K : Finset (Fin n)} {hK : K.Nonempty}
  {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4} {A₀ : (Fin n → ℝ) → PairPath}
  {P : (Fin n → ℝ) → ℝ → Form → Form} {χ : Fin n → ℍ[ℝ] → ℝ} {τ : parameterSpace K}
  {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ} {θ : Λ → X → ℝ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric} {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric}
  {S : Set (ℝ × ℍ[ℝ])} {P' : ℝ → Form → Form}
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)} {β₁ β₀ : Form}
  {A : PairPath} {a : X → FormSpace} {μ : Set (Border PairPath PairPath)}

/-! ### The family at one parameter, read on the orbifold of the cobordism -/

variable (hQ : IsFamilyReading W G P χ τ r e Q θ) (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r)
  (hS : IsSingularCobordism (W τ) (G τ) P' (A₀ τ) S (lower K hK τ) (upper K hK τ) a₁ a₀)
  (hX : ∀ u : PairPath, (∀ μ, IsSmoothOver (W τ) (component u μ)) →
    (IsOrbifoldForm S (W τ) (G τ) (A₀ τ) u ↔
      ∃ a, F.IsConnection a ∧ ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r u x))
  (hP : IsPathTermOf F (W τ) R (A₀ τ) r (P τ) (Q.term (e τ))) (hZ : Q.IsCylindrical Z)
  (hr : QuaternionBundle.Ends.IsClock Z (fun x => (r x).1) c) (hc : c (.inl 0) ≤ c (.inr 0))
  (h₁ : a₁.IsReadOver J₁ N₁ R₁ r₁ v₁ 𝒮₁) (h₀ : a₀.IsReadOver J₀ N₀ R₀ r₀ v₀ 𝒮₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt Z (.inl 0) (W τ) R r Γ₁.complement R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt Z (.inr 0) (W τ) R r Γ₀.complement R₀ r₀ (c (.inr 0)))
  (hb : IsOrbifoldForm S (W τ) (G τ) (A₀ τ) (baseConnection K hK A₀ a₁ a₀ τ - A₀ τ))

include hQ h hS hX hP hZ hr hc h₁ h₀ hk₁ hk₀ hb

/-- **The sign of an isolated solution** `A` over a family of cobordisms is that by which it carries
orientations of the paths from the base points to its limits.  Let `κ₁` and `κ₀` be the elements of
`Λ(β₁)` and `Λ(β₀)` which the pairs `o₁` and `o₀` of orientations give.  Then `A` carries `o₁` to
`σ o₀`, for an I-orientation `μ`, if and only if `b κ₁ = ± σ κ₀ μ`, where `b` is the orientation of
`D_A` that the derivatives along the parameters give; the sign `±` depends on the number of the
parameters only.  Besides the reading of the family on the orbifold `F` of the cobordism, this
supposes that the critical connections over both ends are irreducible and non-degenerate, and that
`D_A`, completed by the derivatives along the parameters, is invertible. -/
theorem IsFamilyReading.hasSign_iff_isJoinedProduct
    (hA : IsIsolated K hK W G P A₀ χ a₁ a₀ τ β₁ β₀ A) (ha : F.theory.IsField a)
    (hAa : ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r (A - A₀ τ) x)
    (hl : QuaternionBundle.Ends.HasLimits Z
      (bothForms (toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁))
        (toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀))) a)
    (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular)
    (hB : (cobordismSpaces (W τ) (G τ)).IsWeightedBorder (border K hK W G P χ τ A))
    {𝒮 : BordismSpaces F (W τ) (G τ) R r}
    {L : F.imaginaryForms.jets × (Fin (classBorder (border K hK W G P χ τ A)).m → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (classBorder (border K hK W G P χ τ A)).n → ℝ)}
    (hL : (𝒮.realisation 0).IsExtension (Q.operator (e τ) a)
      (classBorder (border K hK W G P χ τ A)) L) (i : L.IsInvertible)
    (ht₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ht₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀)
    (hμ : μ ∈ orientations K hK W G P A₀ a₁ a₀ τ)
    {κ₁ : a₁.PathOrientation a₁.basepoint β₁} {κ₀ : a₀.PathOrientation a₀.basepoint β₀}
    (hκ₁ : ∀ p ∈ o₁.1, ∀ q ∈ o₁.2, κ₁.HasEnds J₁ p q 1)
    (hκ₀ : ∀ p ∈ o₀.1, ∀ q ∈ o₀.2, κ₀.HasEnds J₀ p q 1) {σ : ℤ} :
    HasSign K hK W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ ↔
      IsJoinedProduct (W τ) (G τ) (P τ) A (baseConnection K hK A₀ a₁ a₀ τ)
        {border K hK W G P χ τ A} κ₁ κ₀ μ (pointWeight (K.erase (K.min' hK)).card * σ) := by
  obtain ⟨a', ha', hAa', hl'⟩ := h.exists_isField_reference hS hX h₁.isSphere h₀.isSphere hc hk₁ hk₀
    a₁.isAdmissible.2.2.2.2.2.2 a₀.isAdmissible.2.2.2.2.2.2 hb
  obtain ⟨-, -, ⟨hβ₁, -⟩, -, ⟨hβ₀, -⟩, -⟩ := hA.1.1
  have i₁ := SliceDatum.isInvertible_limitLine hN₁
    ⟨_, (h₁.isSphere.isCritical_toForm_iff h₁.isTermOf hβ₁.1).2 hβ₁.2⟩
  have i₀ := SliceDatum.isInvertible_limitLine hN₀
    ⟨_, (h₀.isSphere.isCritical_toForm_iff h₀.isTermOf hβ₀.1).2 hβ₀.2⟩
  refine Iff.trans ⟨fun h => h.2.2.2, fun h' => ⟨hA, hμ, ⟨ho₁, ho₀⟩, h'⟩⟩
    (exists_hasJoinedSign_iff_isJoinedProduct ht₁ ht₀ hβ₁.1 hβ₀.1 ho₁ ho₀ hκ₁ hκ₀
      (existsUnique_hasJoinedSign hr hc h h₁ h₀ hk₁ hk₀ hZ hQ.metric_eq
        (fun ha hA => hQ.isReadAs_operator h hP hA Z ha) (fun ha => hQ.isDiracOver_operator h Z ha)
        hβ₁.1 hβ₀.1 ha ha' hAa hAa' hl hl' i₁ i₀ hB hL i ho₁ ho₀ hμ)
      (exists_isJoinedProduct hr h h₁ h₀ hk₁ hk₀ hZ hQ.metric_eq
        (fun ha hA => hQ.isReadAs_operator h hP hA Z ha) (fun ha => hQ.isDiracOver_operator h Z ha)
        a₁.isAdmissible.2.2.2.2.2.2 hβ₁.1 a₀.isAdmissible.2.2.2.2.2.2 hβ₀.1 ha ha' hAa hAa' hl hl'
        i₁ i₀ hB hL i hμ κ₁ κ₀))

end FurtherProofs.Orbifold
