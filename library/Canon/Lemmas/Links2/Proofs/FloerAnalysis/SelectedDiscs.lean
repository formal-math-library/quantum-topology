import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity

/-!
# Discs up to translation in selected classes

The proof of associativity for holomorphic triangles counts holomorphic discs up to translation in
all classes with a given property. They are the points of the official unparametrised moduli spaces
`HeegaardFloer.unparametrizedModuli` of these classes, which are disjoint.

## Main results

* `Published2.Links.FloerAnalysis.selectedDiscsEquiv`: the discs in the selected classes are the
  points of the official moduli spaces.
-/

open Metric Set HeegaardFloer FloerAnalysis
open scoped Manifold

namespace Published2.Links.FloerAnalysis

variable {n : ℕ} (D : MultiDiagram n) {a b : Fin n}

/-- For every property `Q` of classes of discs, every path `J` and all generators `p` and `q`, the
discs up to translation that the proofs select are the orbits that lie in the official
unparametrised moduli space of a class with the property `Q`. -/
noncomputable def selectedDiscsEquiv (Q : ∀ p q : D.Generator a b, D.DiscClass p q → Prop)
    (J : D.PathOn) (p q : D.Generator a b) :
    D.SelectedDiscs Q J p q ≃
      {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) //
        ∃ φ, Q p q φ ∧ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve a))
          (torus (range ∘ D.curve b)) p.1 q.1 φ} :=
  Equiv.ofBijective (fun s => ⟨s.2.1, s.1.1, s.1.2, s.2.2⟩) <| by
    refine ⟨fun s t h => ?_, fun ⟨O, φ, hφ, hO⟩ => ⟨⟨⟨φ, hφ⟩, O, hO⟩, rfl⟩⟩
    obtain ⟨u, hu, hs⟩ := s.2.2
    obtain ⟨v, hv, ht⟩ := t.2.2
    have hst : s.2.1 = t.2.1 := congrArg Subtype.val h
    have huv : IsTranslate u v := by
      have hmem : v ∈ {w | IsTranslate v w} := IsTranslate.refl v
      rwa [← ht, ← hst, hs] at hmem
    exact eq_of_heq (Sigma.mk.inj (MultiDiagram.discPoints_ext_of_start D (p := ⟨q, s⟩)
      (p' := ⟨q, t⟩) hu hs hv ht huv)).2

end Published2.Links.FloerAnalysis
