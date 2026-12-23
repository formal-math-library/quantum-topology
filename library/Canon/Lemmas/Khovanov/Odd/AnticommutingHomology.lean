/-
Odd Khovanov homology for arbitrary anticommuting signs in the point model.
-/
import Canon.Lemmas.Khovanov.Odd.AnticommutingSigns
import Canon.Lemmas.Khovanov.Odd.CheckerReflection
import Canon.Lemmas.Khovanov.Odd.OrsComparison

/-!
# Every anticommuting assignment gives the same homology

Arbitrary anticommuting signs differ from signs of one convention by a change at the merges of
one side of a union of components of a checkerboard colouring, which a reflection undoes.

* `OddKhovanov.exists_pointHomology_of_isAnticommuting`: the comparison with the point model.
-/

namespace OddKhovanov

open Diagram KhovanovOdd Function

universe u

variable {D : PD}

/-- **The comparison for all anticommuting signs.**  Some arrows at under darts and some signs of
one convention give odd Khovanov homology in every bidegree. -/
theorem exists_pointHomology_of_isAnticommuting (R : Type u) [CommRing R] (o : D.Orientation)
    (a : Arrows D) (ε : Edge D → ℤˣ) (hε : IsAnticommuting a ε) :
    ∃ (k : D.Crossing → ZMod 4) (ε' : D.State → D.Crossing → ℤˣ)
      (h : IsPointSign D k false ε'), (∀ c, D.isOver (c, k c) = false) ∧
        ∀ i j : ℤ, Nonempty (homology R D o a ε i j ≃ₗ[R]
          pointHomology R h (rawHeight ⟨D, o⟩ i) (rawDegree ⟨D, o⟩ j)) := by
  obtain ⟨k, hk⟩ : ∃ k : D.Crossing → ZMod 4, ∀ c, D.isOver (c, k c) = false := by
    refine ⟨fun c => if D.isOver (c, 0) then 1 else 0, fun c => ?_⟩
    cases e : D.isOver (c, 0)
    · simp [e]
    · simpa [e] using D.isOver_rot c 0
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  obtain ⟨κ, hκ⟩ := exists_isEdgeUnit (k := k) a
  obtain ⟨T, hT, hsign⟩ :=
    exists_isPointSign_mul_flipSign h1 h2 hk (hκ.isOddSign (R := ℤ) hε)
  refine ⟨k, _, hsign, hk, fun i j => ?_⟩
  obtain ⟨e⟩ := hκ.nonempty_homologyEquiv (hκ.isOddSign (R := R) hε) o i j
  obtain ⟨e'⟩ := nonempty_homologyEquiv_sideFlipSign h1 h2 hT k (hκ.isOddSign (R := R) hε)
    (hsign.isOddSign R) (fun _ _ _ => rfl) (rawHeight ⟨D, o⟩ i) (rawDegree ⟨D, o⟩ j)
  exact ⟨e.trans e'⟩

end OddKhovanov
