/-
Circle codes of bordered diagrams.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.CircleCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.CodeCurves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Complements

/-!
# Circle codes of bordered diagrams

A code with small faces read off a bordered diagram is a loop code with whole circles.  It is a
circle code once a surface with the same code has connected complements of the two families.

## Main statements

* `FloerTheory.BorderedUniqueness.isCircleCode_of_isBorderedCodeAt`: the conditions.
-/

open Set Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing

namespace FloerTheory.BorderedUniqueness

open CodeSquare

variable {m g : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M} {N : Type*} [TopologicalSpace N] [T2Space N]
  {S' : Set N} {a' : Fin g → Circle → N} {b' : Fin (g + 1) → Circle → N}
  {l' : Fin 2 → Circle → N} {pt' : Fin m → N} {c' : Fin m → OpenPartialHomeomorph S' ℂ} {w' : N}
  {e₀ : OpenPartialHomeomorph S ℂ} {z₀ : M}

/-- **A code of a bordered diagram with small faces is a circle code**, when a surface with this
code has connected complements and discs for regions. -/
theorem isCircleCode_of_isBorderedCodeAt (hd : IsBorderedDiagram S a b l e₀ z₀)
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) (hs : HasSmallFaces p₀ edge P)
    (h' : IsBorderedCodeAt S' a' b' l' p₀ edge low up P pt' c' w')
    (hI : IsCellular S' a' b' l' edge P pt' c' w')
    (hα : IsPreconnected (S' \ alphaCurves a' l')) (hβ : IsPreconnected (S' \ betaCurves b')) :
    IsCircleCode p₀ edge low up P where
  toIsLoopCode := isLoopCode_of_isBorderedCodeAt h hd hs
  up_edge := CodeGluing.up_edge h hd
  exists_straight d e hiff hlow hup := by
    refine exists_straight_of_isBorderedCodeAt h hd ?_
    unfold endKey
    by_cases hA : d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2
    · have hA' : e.1 = p₀ ∨ e.2 = 0 ∨ e.2 = 2 := hiff.1 hA
      rw [if_pos hA, if_pos hA', hlow hA]
    · have hA' : ¬(e.1 = p₀ ∨ e.2 = 0 ∨ e.2 = 2) := fun w => hA (hiff.2 w)
      rw [if_neg hA, if_neg hA', hup hA]
  alpha_complement _ hf hP he := alpha_complement_of_isPreconnected h' hI hα hf hP he
  beta_complement _ hf hP he := beta_complement_of_isPreconnected h' hI hβ hf hP he

end FloerTheory.BorderedUniqueness
