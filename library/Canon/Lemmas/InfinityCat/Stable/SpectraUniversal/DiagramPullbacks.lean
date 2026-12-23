import Canon.Lemmas.InfinityCat.Limits.PullbackDiagrams
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumDiagrams

/-!
# Pullbacks of spectrum diagrams are taken vertex by vertex

Let `S` be a quasicategory with pullbacks and a terminal object.  Spectrum diagrams in `S` are the
diagrams that carry given vertices to terminal objects and given squares to pullback squares, so
their terminal objects and pullback squares are taken vertex by vertex.

See more: Lurie, *Higher algebra*, Proposition 1.4.2.16 and Remark 1.4.2.25.

## Main results

* `InfinityFoundations.spectrumDiagrams_eq_pullbackDiagrams`
* `InfinityFoundations.spectrumDiagrams.isPullbackSquare_comp_evalAt`
* `InfinityFoundations.spectrumDiagrams.isHomTerminal_evalAt_app`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityFoundations

open InfinityCat (Band pullbackDiagrams)

variable {S : SSet.{u}}

/-- Spectrum diagrams, by their terminal objects and pullback squares. -/
theorem spectrumDiagrams_eq_pullbackDiagrams :
    spectrumDiagrams S = pullbackDiagrams
      ((Set.range fun p => (p, stdSimplex.obj₀Equiv.symm 0)) ∪
        ((Set.range fun k => (bandSquare k).app _ (unitSquareVertex 0 1)) ∪
          Set.range fun k => (bandSquare k).app _ (unitSquareVertex 1 0)))
      (Set.range bandSquare) S := by
  refine congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun F => ?_)
  change ((∀ p, _) ∧ ∀ k, _ ∧ _ ∧ _) ↔ (∀ t ∈ _, _) ∧ ∀ q ∈ _, _
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, evalAt_app_eq_homOfVertex_app]
  exact ⟨fun h => ⟨⟨fun _ ⟨p, hp⟩ => hp ▸ h.1 p, h.2.1, h.2.2.1⟩, h.2.2.2⟩,
    fun h => ⟨fun p => h.1.1 _ ⟨p, rfl⟩, h.1.2.1, h.1.2.2, h.2⟩⟩

namespace spectrumDiagrams

variable [Quasicategory S]
  (hS : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ S, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ S) (y : S _⦋0⦌),
    ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y) (hterm : ∃ t, IsHomTerminal S t)
include hS hterm

/-- **The values of spectrum diagrams carry pullback squares to pullback squares.** -/
theorem isPullbackSquare_comp_evalAt
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (spectrumDiagrams S : SSet.{u}))
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (j : (nerve Band.{u} ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ (spectrumDiagrams S).ι ≫ evalAt S j))
      ((unitSquareTriangle 1 0).map (z ≫ (spectrumDiagrams S).ι ≫ evalAt S j)) := by
  revert z
  rw [spectrumDiagrams_eq_pullbackDiagrams]
  exact fun z hz => (InfinityCat.isPullbackSquare_pullbackDiagrams_iff hS hterm z).1 hz j

/-- **Terminal spectrum diagrams** are terminal at every vertex. -/
theorem isHomTerminal_evalAt_app {v : (spectrumDiagrams S : SSet.{u}) _⦋0⦌}
    (hv : IsHomTerminal (spectrumDiagrams S : SSet.{u}) v)
    (j : (nerve Band.{u} ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    IsHomTerminal S (((spectrumDiagrams S).ι ≫ evalAt S j).app _ v) := by
  revert v
  rw [spectrumDiagrams_eq_pullbackDiagrams]
  exact fun hv => (InfinityCat.isHomTerminal_pullbackDiagrams_iff hS hterm _).1 hv j

end spectrumDiagrams

end InfinityFoundations
