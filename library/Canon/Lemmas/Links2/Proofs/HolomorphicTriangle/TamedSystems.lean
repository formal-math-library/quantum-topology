import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BaseSystems
import Canon.Published2.OrientationSystem.Triangle

/-!
# Systems of orientations for tamed triangles

The input `FarFloer.Signs.HasTamedTriangleSystems` of the proofs says that any three families of
circles on a closed surface have coherent systems for the disks of their pairs which, officially,
have a compatible system for the triangles, `Published2.OrientationSystem.HasTriangleSystem`.

## Main result

* `Published2.Links.HolomorphicTriangle.hasTamedTriangleSystems_iff`
-/

open FarFloer.ContactIndependence FarFloer.Signs FloerAnalysis FloerAnalysis.Orientation
  HeegaardFloer HeegaardFloer.CurveFamily Set
open scoped Manifold ContDiff

namespace Published2.Links.HolomorphicTriangle

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ Tγ : Set X} {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}

/-- Compatible systems for triangles exist without a condition on the degrees of the first corners
when they exist with some condition at any three paths. -/
theorem hasTriangleSystem_empty_iff : OrientationSystem.HasTriangleSystem oab obc oac 𝒦 ∅ ↔
    ∀ Jab ∈ 𝒥ab, ∀ Jbc ∈ 𝒥bc, ∀ Jac ∈ 𝒥ac,
      ∃ G, Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) :=
  ⟨fun h _ h₁ _ h₂ _ h₃ => ⟨∅, h _ h₁ _ h₂ _ h₃⟩, fun h _ h₁ _ h₂ _ h₃ =>
    let ⟨_, ⟨o⟩⟩ := h _ h₁ _ h₂ _ h₃
    ⟨o.restrict subset_rfl fun _ hx => hx.elim⟩⟩

/-- **The input of the proofs on tamed triangles** says that the circles of any three families on a
closed surface have coherent systems for the disks of their pairs with a compatible system for the
triangles, for the tamed almost complex structures. -/
theorem hasTamedTriangleSystems_iff : HasTamedTriangleSystems ↔
    ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
      [CompactSpace S] (d : ℕ) (a b c : Fin d → Circle → S),
      0 < d → (∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) →
      IsCurveFamily a → IsCurveFamily b → IsCurveFamily c →
      Crosses a b → Crosses b c → Crosses a c →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ)) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) →
      ∃ (oab : CoherentOrientation
          {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
            IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
          (torus (range ∘ a)) (torus (range ∘ b)))
        (obc : CoherentOrientation
          {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
            IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
          (torus (range ∘ b)) (torus (range ∘ c)))
        (oac : CoherentOrientation
          {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
            IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
          (torus (range ∘ a)) (torus (range ∘ c))),
        OrientationSystem.HasTriangleSystem oab obc oac {K | IsTamedTriangleFamily
          (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K} ∅ := by
  constructor
  · intro h S _ _ _ _ _ d a b c hd hno ha hb hc hab hbc hac has hbs hcs
    obtain ⟨oab, obc, oac, hO⟩ := h S d a b c hd hno ha hb hc hab hbc hac has hbs hcs
    exact ⟨oab, obc, oac, hasTriangleSystem_empty_iff.2 fun _ h₁ _ h₂ _ h₃ => hO _ _ _ h₁ h₂ h₃⟩
  · intro h S _ _ _ _ _ d a b c hd hno ha hb hc hab hbc hac has hbs hcs
    obtain ⟨oab, obc, oac, hO⟩ := h S d a b c hd hno ha hb hc hab hbc hac has hbs hcs
    exact ⟨oab, obc, oac, fun _ _ _ h₁ h₂ h₃ => hasTriangleSystem_empty_iff.1 hO _ h₁ _ h₂ _ h₃⟩

end Published2.Links.HolomorphicTriangle
