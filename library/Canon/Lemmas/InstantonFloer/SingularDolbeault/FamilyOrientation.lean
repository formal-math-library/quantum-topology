/-
The orientations over a family of cobordisms of links by the operators `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.InstantonFloer.FamilyOrientation
import Canon.Lemmas.InstantonFloer.SingularDolbeault.Orientation
import Canon.Lemmas.FurtherNotions.JoinedSigns.FamilyBase
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilySigns

/-!
# Orientations over a family of cobordisms by the operators `∂̄ + ∂̄*`

At each parameter of a family of cobordisms with translated pieces an almost complex structure gives
an I-orientation.  It does not matter whether the linearised operator is joined to its complex
linear part or to `∂̄ + ∂̄*`.

## Main result

* `FurtherProofs.Orbifold.IsFamilyReading.complexOrientation_eq_dolbeaultOrientation`: **both
  operators** give the same I-orientation.
-/

open scoped Manifold Quaternion Topology
open Set SingularInstanton TranslationFamily MeasureTheory
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (Cover)

set_option maxSynthPendingDepth 3

/-- **The I-orientation of an almost complex structure over a family of cobordisms** is that of the
standard homotopy from the linearised operator of the connection between the base points to
`∂̄ + ∂̄*`.  The cobordism at the parameter `τ` is read over the orbifold `X`, where `w` is the
two-form of the orthogonal structure that belongs to `J τ`. -/
theorem IsFamilyReading.complexOrientation_eq_dolbeaultOrientation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4} {r : X → ℝ × ℍ[ℝ]}
    {N₁ N₀ : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N₁.Slice)]
    [CompactSpace (Cover (𝓡 3) N₀.Slice)]
    {Z : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {M₁ M₀ : Form}
    {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {c : Fin 1 ⊕ Fin 1 → ℝ} {v₁ : N₁.UnitForm}
    {v₀ : N₀.UnitForm} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    {n n₁ n₀ : ℕ} {K : Finset (Fin n)} {hK : K.Nonempty} {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]}
    {G J : (Fin n → ℝ) → Gram4} {A₀ : (Fin n → ℝ) → PairPath} {P : (Fin n → ℝ) → ℝ → Form → Form}
    {χ : Fin n → ℍ[ℝ] → ℝ} {τ : parameterSpace K} {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ}
    {θ : Λ → X → ℝ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
    {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
    {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric}
    {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric} {S : Set (ℝ × ℍ[ℝ])} {P' : ℝ → Form → Form}
    (hQ : IsFamilyReading W G P χ τ r e Q θ) (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r)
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
    -- the almost complex structure
    (hJ : IsOrientation (J τ) S (lower K hK τ) (upper K hK τ) J₁ J₀) {J' : Gram4}
    (hJ' : J' = orthogonalStructure (J τ) (G τ) (lower K hK τ) (upper K hK τ) J₁.toFun J₀.toFun)
    {w : F.TwoForm} (hw : w.IsOf (W τ) (G τ) R r J')
    (hwv : QuaternionBundle.Ends.IsAtEnds Z (fun | .inl _ => v₁ | .inr _ => v₀) w)
    {b₁ b₁' b₀ b₀' : Border PairPath PairPath}
    (hb₁ : a₁.AreMatchingFramings J₁ a₁.basepoint b₁ b₁')
    (hb₀ : a₀.AreMatchingFramings J₀ a₀.basepoint b₀ b₀') :
    complexOrientation K hK W G P A₀ J a₁ J₁ a₀ J₀ b₁ b₀ τ =
      dolbeaultOrientation (W τ) (G τ) (P τ) J' (baseConnection K hK A₀ a₁ a₀ τ) b₁' b₀' := by
  subst hJ'
  obtain ⟨a, ha, hAa, hl⟩ := h.exists_isField_reference hS hX h₁.isSphere h₀.isSphere hc hk₁ hk₀
    a₁.isAdmissible.2.2.2.2.2.2 a₀.isAdmissible.2.2.2.2.2.2 hb
  refine Eq.trans (Set.ext fun b => and_iff_right ⟨S, P', hS, hJ⟩)
    (setOf_hasProductSign_eq hr h h₁ h₀ hk₁ hk₀ hZ hQ.metric_eq (hQ.isReadAs_operator h hP hAa Z ha)
      (hQ.isDiracOver_operator h Z ha) a₁.isAdmissible.2.2.2.2.2.2 a₀.isAdmissible.2.2.2.2.2.2 ha
      hAa hl hw hwv (fun t x hx => hS.isometry_orthogonalStructure hJ hx) hb₁ hb₀)

end FurtherProofs.Orbifold
