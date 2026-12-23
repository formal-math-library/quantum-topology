/-
Ontoness of maps of infinity complexes does not depend on the basepoint.
-/
import Canon.Lemmas.NegativeDefiniteFilling.BasepointPotential

/-!
# Ontoness at a second basepoint

A map of infinity complexes given by coefficients that is onto on homology stays so when the
coefficients are renumbered by potentials.  With
`FloerAnalysis.BasepointChange.levelCount_eq_rebaseCoeff` and
`FloerAnalysis.BasepointChange.selectedLevelCount_eq_rebaseCoeff` this says that the counts of
triangles of a fixed set of classes are onto at one basepoint when they are at another.

## Main results

* `FloerTheory.NegativeDefinite.onto_rebase`: ontoness is kept by renumbering.
* `FloerTheory.NegativeDefinite.comm_rebase`: being a chain map is kept by renumbering.
* `FloerTheory.NegativeDefinite.onto_comm_of_rebased`: the same for coefficients that equal the
  renumbered ones.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.BasepointChange

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {R : Type*} [CommRing R] {G G' : Type*} [Finite G] [Finite G'] (a : G → ℤ) (b : G' → ℤ)
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R}
  (hc : ∀ x y, {n | c x y n ≠ 0}.Finite) (hc' : ∀ x y, {n | c' x y n ≠ 0}.Finite)
  (hf : ∀ x y, {n | f x y n ≠ 0}.Finite)

include hc hc' hf

/-- **Renumbering keeps a map onto on `HF^∞`.**  If every cycle of `c'` is the image of a cycle of
`c` up to a boundary, the same holds for the renumbered coefficients. -/
theorem onto_rebase
    (h : ∀ v', levelDifferential c' Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential c Flavour.infinity.levels v = 0 ∧
        levelMap f Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential c' Flavour.infinity.levels)) :
    ∀ v', levelDifferential (rebaseCoeff b b c') Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential (rebaseCoeff a a c) Flavour.infinity.levels v = 0 ∧
        levelMap (rebaseCoeff a b f) Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential (rebaseCoeff b b c') Flavour.infinity.levels) := by
  intro v' hv'
  obtain ⟨u', rfl⟩ := (rebase R b).surjective v'
  rw [levelDifferential_rebase b hc', ← map_zero (rebase R b)] at hv'
  obtain ⟨v, hv, w, hw⟩ := h u' ((rebase R b).injective hv')
  refine ⟨rebase R a v, by rw [levelDifferential_rebase a hc, hv, map_zero], rebase R b w, ?_⟩
  rw [levelDifferential_rebase b hc', hw, map_sub, levelMap_rebase a b hf]

/-- Renumbering keeps a chain map a chain map. -/
theorem comm_rebase
    (h : ∀ v, levelDifferential c' Flavour.infinity.levels (levelMap f Flavour.infinity.levels v) =
      levelMap f Flavour.infinity.levels (levelDifferential c Flavour.infinity.levels v)) :
    ∀ v, levelDifferential (rebaseCoeff b b c') Flavour.infinity.levels
        (levelMap (rebaseCoeff a b f) Flavour.infinity.levels v) =
      levelMap (rebaseCoeff a b f) Flavour.infinity.levels
        (levelDifferential (rebaseCoeff a a c) Flavour.infinity.levels v) := by
  intro v
  obtain ⟨u, rfl⟩ := (rebase R a).surjective v
  rw [levelMap_rebase a b hf, levelDifferential_rebase b hc', h, levelDifferential_rebase a hc,
    levelMap_rebase a b hf]

/-- **Ontoness is independent of the basepoint.**  When the coefficients `c₁`, `c₁'`, `f₁` at a
second basepoint are those at the first renumbered by potentials, they give a chain map onto on
`HF^∞` if those at the first do. -/
theorem onto_comm_of_rebased {c₁ : G → G → ℤ → R} {c₁' : G' → G' → ℤ → R} {f₁ : G → G' → ℤ → R}
    (ec : ∀ x y n, c₁ x y n = rebaseCoeff a a c x y n)
    (ec' : ∀ x y n, c₁' x y n = rebaseCoeff b b c' x y n)
    (ef : ∀ x y n, f₁ x y n = rebaseCoeff a b f x y n)
    (hcomm : ∀ v, levelDifferential c' Flavour.infinity.levels
        (levelMap f Flavour.infinity.levels v) =
      levelMap f Flavour.infinity.levels (levelDifferential c Flavour.infinity.levels v))
    (honto : ∀ v', levelDifferential c' Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential c Flavour.infinity.levels v = 0 ∧
        levelMap f Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential c' Flavour.infinity.levels)) :
    (∀ v, levelDifferential c₁' Flavour.infinity.levels (levelMap f₁ Flavour.infinity.levels v) =
      levelMap f₁ Flavour.infinity.levels (levelDifferential c₁ Flavour.infinity.levels v)) ∧
    ∀ v', levelDifferential c₁' Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential c₁ Flavour.infinity.levels v = 0 ∧
        levelMap f₁ Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential c₁' Flavour.infinity.levels) := by
  obtain rfl : c₁ = rebaseCoeff a a c := funext fun x => funext fun y => funext (ec x y)
  obtain rfl : c₁' = rebaseCoeff b b c' := funext fun x => funext fun y => funext (ec' x y)
  obtain rfl : f₁ = rebaseCoeff a b f := funext fun x => funext fun y => funext (ef x y)
  exact ⟨comm_rebase a b hc hc' hf hcomm, onto_rebase a b hc hc' hf honto⟩

end FloerTheory.NegativeDefinite

end
