import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric

/-!
# Base systems for the triangles of nearly symmetric families

Three families of circles are asked to have systems of orientations for all tamed paths of their
pairs that carry a system for triangles over the tamed families at any three tamed paths.
A nearly symmetric family over the triangle is such a family, and a nearly symmetric path is
tamed, so every triple of a multi-diagram then has base systems for the families of its data.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.HasTamedTriangleSystems`: the input.
* `FurtherProofs.DInvariant.FarFloer.Signs.exists_baseSystems`: base systems on any closed
  surface.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation

open FarFloer.ContactIndependence

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

/-- Three families of smooth circles on a closed surface have systems for all tamed paths of their
pairs that carry, at any three tamed paths, one for all tamed families over the triangle. -/
def HasTamedTriangleSystems : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    [CompactSpace S] (d : ℕ) (a b c : Fin d → Circle → S),
    0 < d → (∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) →
    IsCurveFamily a → IsCurveFamily b → IsCurveFamily c →
    Crosses a b → Crosses b c → Crosses a c →
    (∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ)) →
    (∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) →
    (∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) →
    ∃ (Oab : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
        (torus (range ∘ a)) (torus (range ∘ b)))
      (Obc : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
        (torus (range ∘ b)) (torus (range ∘ c)))
      (Oac : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
        (torus (range ∘ a)) (torus (range ∘ c))),
      ∀ Jab Jbc Jac, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) Jab →
        IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) Jbc →
        IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) Jac →
        ∃ G, Nonempty (TriangleOrientation Oab Obc Oac Jab Jbc Jac
          {K | IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K}
          G)

/-- **Base systems.**  On a closed surface the data `V`, `g` off the tori of three families have
systems for all tamed paths that carry one for the triangles of every nearly symmetric family. -/
theorem exists_baseSystems (h : HasTamedTriangleSystems) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ}
    {a b c : Fin d → Circle → S} (hd : 0 < d)
    (hno : ∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) (ha : IsCurveFamily a)
      (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (B : Set S) (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hVa : Disjoint V (torus (range ∘ a))) (hVb : Disjoint V (torus (range ∘ b)))
    (hVc : Disjoint V (torus (range ∘ c))) :
    ∃ (Oab : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
        (torus (range ∘ a)) (torus (range ∘ b)))
      (Obc : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
        (torus (range ∘ b)) (torus (range ∘ c)))
      (Oac : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
          IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
        (torus (range ∘ a)) (torus (range ∘ c))),
      ∀ Jab Jbc Jac, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac →
        ∃ (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
          (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
          (∀ (T : ℝ) (K), IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac
            T K → K ∈ 𝒦) ∧
          Nonempty (TriangleOrientation Oab Obc Oac Jab Jbc Jac 𝒦 G) := by
  obtain ⟨Oab, Obc, Oac, hO⟩ := h S d a b c hd hno ha hb hc hab hbc hac has hbs hcs
  refine ⟨Oab, Obc, Oac, fun Jab Jbc Jac h₁ h₂ h₃ => ?_⟩
  obtain ⟨G, hne⟩ := hO Jab Jbc Jac
    (isTamedPath_of_isNearlySymmetricPathFor hdiag hg ha hb has hbs
      (disjoint_union_right.2 ⟨hVa, hVb⟩) h₁)
    (isTamedPath_of_isNearlySymmetricPathFor hdiag hg hb hc hbs hcs
      (disjoint_union_right.2 ⟨hVb, hVc⟩) h₂)
    (isTamedPath_of_isNearlySymmetricPathFor hdiag hg ha hc has hcs
      (disjoint_union_right.2 ⟨hVa, hVc⟩) h₃)
  exact ⟨_, G, fun T K hK => isTamedTriangleFamily_of_isTriangleFamily ha hb hc has hbs hcs hK,
    hne⟩

end FurtherProofs.DInvariant.FarFloer.Signs

end
