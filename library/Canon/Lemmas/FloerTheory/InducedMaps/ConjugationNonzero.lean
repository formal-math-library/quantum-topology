/-
In genus zero the zero map is no conjugation map.
-/
import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.FloerTheory.InducedMaps.Composites
import Canon.Lemmas.HeegaardFloer.Conjugation.Vertices

/-!
# Conjugation maps are not zero

When the maps of elementary moves are homotopy equivalences, `η` followed by the moves back is
not homotopic to zero at a vertex of genus zero with a generator: the differentials vanish there,
`η` is invertible and zero is no composite of moves.

## Main results

* `FloerTheory.InducedMaps.not_isEtaFollowedByMoves_zero`: zero is not `η` followed by moves.
* `FloerTheory.InducedMaps.not_isConjugationMap_zero`: zero is no conjugation map.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.InducedMaps

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- At vertices of genus zero, one of them with a generator, **zero is not `η` followed by the
moves back**, when the maps of moves are homotopy equivalences. -/
theorem not_isEtaFollowedByMoves_zero
    (hmove : ∀ (a b : FloerVertex X f s') (μ : ElementaryMove a b) φ, μ.IsChainMap φ →
      ∃ ψ, a.IsHomotopyInverse b φ ψ)
    (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s)
    (n : FloerVertex X f s) (hn : n.diagram.genus = 0) (m : FloerVertex X f s')
    (hm : m.diagram.genus = 0) (x : n.diagram.spinGenerators s) (i : f.levels) :
    ¬ n.IsEtaFollowedByMoves m 0 := by
  rintro ⟨n', h, Φ, hc, hΦ, -, -, H, -, hH⟩
  have h0 : n.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero n.diagram hn n.path _ f.levels
  have h1 : m.chainDifferential = 0 :=
    SphereDiagram.levelDifferential_levelCount_eq_zero m.diagram hm m.path _ f.levels
  rw [h0, h1, LinearMap.comp_zero, LinearMap.zero_comp, add_zero, zero_sub, neg_eq_zero] at hH
  obtain ⟨e, -, -⟩ := hc.exists_equiv hs hs'
  have hback := hc.symm.conjugationIso_comp hs' hs
  rw [Homeomorph.symm_symm] at hback
  have hzero : Φ = 0 := by
    rw [← Φ.comp_id, ← hback, ← LinearMap.comp_assoc, hH, LinearMap.zero_comp]
  exact not_isChainMoveComposite_zero hmove n' (hc.1.1.trans hn) (e x) i m (hzero ▸ hΦ)

/-- At a vertex of genus zero with a generator **zero is no conjugation map**, when the maps of
moves are homotopy equivalences. -/
theorem not_isConjugationMap_zero
    (hmove : ∀ (a b : FloerVertex X f s) (μ : ElementaryMove a b) φ, μ.IsChainMap φ →
      ∃ ψ, a.IsHomotopyInverse b φ ψ)
    (n : FloerVertex X f s) (hn : n.diagram.genus = 0) (x : n.diagram.spinGenerators s)
    (i : f.levels) : ¬ n.IsConjugationMap 0 :=
  fun h => not_isEtaFollowedByMoves_zero hmove h.1 h.1 n hn n hn x i h.2

end FloerTheory.InducedMaps

end
