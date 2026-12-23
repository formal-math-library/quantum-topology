/-
Isotopy invariance of satellites from moving marks and single moves.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkedAgreement

/-!
# Reduction to single moves

If any two markings of one diagram agree and each move of framed isotopy has one pair of markings
that agree, then all markings of framed isotopic diagrams agree, so their satellite functors are
isomorphic.

## Main results

* `FoamCat.TangleMarking.agree_of_isFramedIsotopic`: all markings along an isotopy agree.
-/

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool}

namespace TangleMarking

/-- **Markings along a framed isotopy agree**, if those of each diagram do and for each move
some pair does. -/
theorem agree_of_isFramedIsotopic
    (hmark : ∀ (T : FramedTangle r u v) (M M' : TangleMarking T), Agree k M M')
    (hmove : ∀ T T' : FramedTangle r u v, TangleStep T.layers T'.layers →
      ∃ (M : TangleMarking T) (M' : TangleMarking T'), Agree k M M')
    {T T' : FramedTangle r u v} (h : T.IsFramedIsotopic T') :
    ∀ (M : TangleMarking T) (M' : TangleMarking T'), Agree k M M' := by
  induction h with
  | rel T T' h =>
    intro M M'
    obtain ⟨N, N', hN⟩ := hmove T T' h
    exact ((hmark T M N).trans hN).trans (hmark T' N' M')
  | refl T => exact hmark T
  | symm T T' _ ih => exact fun M M' => (ih M' M).symm
  | trans T T' T'' _ _ ih ih' =>
    intro M M''
    obtain ⟨N⟩ := T'.nonempty_marking
    exact (ih M N).trans (ih' N M'')

end TangleMarking

end FoamCat
