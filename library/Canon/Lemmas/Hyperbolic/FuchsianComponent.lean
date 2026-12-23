import Canon.Hyperbolic.DeckHolonomy

/-!
# Fuchsian components among all injective homomorphisms

Bonahon and Liu place the holonomy of a mapping torus in the component of the Fuchsian homomorphisms
in the space of all injective homomorphisms from the fundamental group of the surface to
`PSL(2, ℂ)`. The component of `Hyperbolic.IsInFuchsianComponent`, whose homomorphisms have parabolic
peripheral subgroups, lies in it.

## Main result

* `Hyperbolic.IsInFuchsianComponent.exists_mem_connectedComponentIn_injective`
-/

open scoped MatrixGroups

namespace Hyperbolic

/-- **A homomorphism in a Fuchsian component is in one among all injective homomorphisms.** -/
theorem IsInFuchsianComponent.exists_mem_connectedComponentIn_injective {S : Type*}
    [TopologicalSpace S] {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {G : Type*}
    [Group G] [MulAction G E] {p : E → S} {hp : IsQuotientCoveringMap p G}
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (h : IsInFuchsianComponent hp r) :
    ∃ r₁ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      (Function.Injective r₁ ∧ DiscreteTopology r₁.range ∧ ∀ g : G, ∃ M : SL(2, ℝ),
        (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r₁ g) ∧
      (⇑r : G → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ connectedComponentIn
        {f | ∃ s : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
          Function.Injective s ∧ ⇑s = f} ⇑r₁ := by
  obtain ⟨r₁, hinj, hdisc, hreal, hr⟩ := h
  refine ⟨r₁, ⟨hinj, hdisc, hreal⟩, connectedComponentIn_mono _ ?_ hr⟩
  exact fun _ ⟨s, hs, _, e⟩ => ⟨s, hs, e⟩

end Hyperbolic
