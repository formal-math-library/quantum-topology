import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.InstantonFloer.CobordismIso

/-!
# Equivalence of bundled cobordisms is reflexive and transitive

* `InstantonFloer.BundledCobordism.Equiv.refl`, `InstantonFloer.BundledCobordism.Equiv.trans`.
* `InstantonFloer.BundledCobordism.Equiv.nonempty_iso`: equivalent bundled cobordisms have
  isomorphic oriented cobordisms.
-/

open MulOpposite
open scoped Manifold

noncomputable section

namespace InstantonFloer

variable {X₁ X₀ : BundledThreeManifold}

/-- Every bundled cobordism is equivalent to itself: by the identity maps, with no point
removed. -/
theorem BundledCobordism.Equiv.refl (c : BundledCobordism X₁ X₀) : c.Equiv c := by
  refine ⟨OrientedCobordism.Iso.refl c.toOrientedCobordism, ∅, Set.finite_empty,
    Set.empty_disjoint _, id, continuousOn_id, fun p _ => rfl, fun g p _ => rfl, fun q => rfl⟩

/-- **Equivalence of bundled cobordisms is transitive.**  The two diffeomorphisms and the two
bundle maps are composed; the finite set removed is the union of the first finite set with the
preimage of the second. -/
theorem BundledCobordism.Equiv.trans {c c' c'' : BundledCobordism X₁ X₀} (h : c.Equiv c')
    (h' : c'.Equiv c'') : c.Equiv c'' := by
  obtain ⟨ψ₁, x₁, hx₁, hb₁, Ψ₁, hc₁, hp₁, hg₁, hΦ₁⟩ := h
  obtain ⟨ψ₂, x₂, hx₂, hb₂, Ψ₂, hc₂, hp₂, hg₂, hΦ₂⟩ := h'
  have hmem : ∀ p, c.P.proj p ∉ x₁ ∪ ψ₁.toDiffeomorph ⁻¹' x₂ →
      c.P.proj p ∉ x₁ ∧ c'.P.proj (Ψ₁ p) ∉ x₂ := fun p hp => by
    have h1 : c.P.proj p ∉ x₁ := fun h => hp (Or.inl h)
    refine ⟨h1, fun h2 => hp (Or.inr ?_)⟩
    rw [hp₁ p h1] at h2
    exact h2
  refine ⟨ψ₁.trans ψ₂, x₁ ∪ ψ₁.toDiffeomorph ⁻¹' x₂,
    hx₁.union (hx₂.preimage ψ₁.toDiffeomorph.injective.injOn), ?_, Ψ₂ ∘ Ψ₁, ?_,
    fun p hp => ?_, fun g p hp => ?_, fun q => ?_⟩
  · refine Set.disjoint_union_left.2 ⟨hb₁, Set.disjoint_left.2 fun w hw hwb => ?_⟩
    rw [← c.range_incl] at hwb
    obtain ⟨y, rfl⟩ := hwb
    refine Set.disjoint_left.1 hb₂ hw ?_
    rw [← c'.range_incl]
    exact ⟨y, (ψ₁.comp_incl y).symm⟩
  · exact hc₂.comp (hc₁.mono fun p hp => (hmem p hp).1) fun p hp => (hmem p hp).2
  · show c''.P.proj (Ψ₂ (Ψ₁ p)) = ψ₂.toDiffeomorph (ψ₁.toDiffeomorph (c.P.proj p))
    rw [hp₂ _ (hmem p hp).2, hp₁ p (hmem p hp).1]
  · show Ψ₂ (Ψ₁ (op g • p)) = op g • Ψ₂ (Ψ₁ p)
    rw [hg₁ g p (hmem p hp).1, hg₂ g _ (hmem p hp).2]
  · show Ψ₂ (Ψ₁ (c.Φ q)) = c''.Φ q
    rw [hΦ₁, hΦ₂]

/-- Equivalent bundled cobordisms have isomorphic oriented cobordisms. -/
theorem BundledCobordism.Equiv.nonempty_iso {c c' : BundledCobordism X₁ X₀} (h : c.Equiv c') :
    Nonempty (c.toOrientedCobordism.Iso c'.toOrientedCobordism) := by
  obtain ⟨ψ, -⟩ := h
  exact ⟨ψ⟩

end InstantonFloer
