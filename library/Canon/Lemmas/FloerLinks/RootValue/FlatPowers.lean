/-
Lemmas only: flat pieces of discs carry the monochrome functional or cycle.
-/
import Canon.Lemmas.FloerLinks.RootValue.MoveBalanced

/-!
# Root powers of flat pieces

A flat map by discs is normalised, so if the inside of its source has only arcs it carries the
monochrome functional with a power of the value of a sphere, and if that of its target has only
arcs the monochrome cycle.  Births and saddles are of the first kind, deaths and saddles of the
second.

## Main results

* `FloerLinks.RootValue.exists_carriesFunctional_of_isFlatMap`,
  `FloerLinks.RootValue.exists_carriesVector_of_isFlatMap`.
-/

open GlFoam FoamCat FloerLinks.Monochrome

namespace FloerLinks.RootValue

open TangleMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {T : LocalTerm N}
  {f : GradedChainMap N D D' d} {a : ℕ}

/-- A flat map by discs is a normalised map made of that one piece. -/
theorem isNormalized_of_isFlatMap (h : IsFlatMap U T f) (hT : T.IsDiscs False) :
    ∃ m, AgreeOutside D D' U m ∧ D.numCrossings = m ∧ D'.numCrossings = m ∧
      IsLocalMapWith U m (fun _ _ => [T]) f ∧ IsNormalized U m False f := by
  obtain ⟨m, hA, hm, hm', -, -, -, hc⟩ := h
  refine ⟨m, hA, hm, hm', fun r r' => ⟨(hc r r').1, fun hs => ?_⟩,
    T, hT, fun r r' _ _ hs => (hc r r').2 hs⟩
  obtain ⟨W, hW, hf⟩ := (hc r r').2 hs
  refine ⟨fun _ => W, fun k => ?_, ?_⟩
  · simpa using hW
  · simp [hf, hT.1]

/-- **The functional is carried**, if the inside of the source has only arcs. -/
theorem exists_carriesFunctional_of_isFlatMap (h : IsFlatMap U T f) (hT : T.IsDiscs False)
    (hs : IsMoveShape D U D.numCrossings a 0) :
    ∃ p : ℤ, ∀ b : Fin N, CarriesFunctional (monochromeFunctional D b) (monochromeFunctional D' b)
      (f.toFun 0) (rootFactor p D D' b) := by
  obtain ⟨m, hA, hm, -, hf, hn⟩ := isNormalized_of_isFlatMap h hT
  exact exists_carriesFunctional_of_isNormalized hA hf
    (isRankedInside_of_crossingless hA.1 hA.2.2.1 hA.2.2.2.2.2.1 (hm ▸ hs)) hn

/-- **The cycle is carried**, if the inside of the target has only arcs. -/
theorem exists_carriesVector_of_isFlatMap (h : IsFlatMap U T f) (hT : T.IsDiscs False)
    (hs : IsMoveShape D' U D'.numCrossings a 0) :
    ∃ p : ℤ, ∀ (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (b : Fin N),
      CarriesVector (monochromeCycle hD b) (monochromeCycle hD' b) (f.toFun 0)
        (rootFactor p D D' b) := by
  obtain ⟨m, hA, -, hm', hf, hn⟩ := isNormalized_of_isFlatMap h hT
  obtain ⟨p, hp⟩ := exists_carriesVector_of_isNormalized hA hf
    (isRankedInside_of_crossingless hA.1 hA.2.2.1 hA.2.2.2.2.2.2.1 (hm' ▸ hs)) hn
  exact ⟨p, fun _ _ => hp⟩

end FloerLinks.RootValue
