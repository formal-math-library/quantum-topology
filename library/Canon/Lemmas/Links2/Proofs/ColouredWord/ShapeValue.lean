/-
The families of values of a bundled braid word are the coloured HOMFLY-PT invariants of its closure.
-/
import Canon.Lemmas.LMOV.Assembly.CopiesBounds
import Canon.Lemmas.LMOV.Configuration.Kink
import Canon.Lemmas.Links2.Proofs.ColouredWord.Value

/-!
# Values of a bundled word at the idempotents of the shapes

`LMOV.Assembly.IsShapeValue` says of a family of elements that it consists of the values of a
bundled braid word at the idempotents of the shapes, on however many strands the values are taken.
If the word closes to a link with framing zero on every component, and the labels of its strands are
the components, then the only family with this property consists of the coloured HOMFLY-PT
invariants of the link.
-/

namespace Published2.Links.ColouredWord

open Homfly LMOV.Cable LMOV.Configuration
open scoped Manifold

variable {k m : ℕ}

/-- Let the closure of the braid word `w` be the link `L` with framing zero on every component, let
`lab` tell on which component of `L` a strand lies, and let the bundles of the word have any sizes.
A family consists of the values of this bundled word at the idempotents of the shapes if and only if
it is the family of coloured HOMFLY-PT invariants of `L`. -/
theorem isShapeValue_iff_isColouredHomfly
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {w : List (Fin (m - 1) × Bool)} {e : Fin k → ReshetikhinTuraev.Component w}
    {lab : Fin m → Fin k} (hfc : Braid.IsFramedClosure w ⟨L.toSphere, fun _ => 0⟩ e)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x) (size : ℕ → ℕ)
    (W : (Fin k → YoungDiagram) → AQField) :
    LMOV.Assembly.IsShapeValue ⟨m, natWord w, natLab lab, size⟩ admissible_q_sq
        (circleValue AQField.a⁻¹ AQField.q)
        (heckeParam AQField.a⁻¹ AQField.q) W ↔
      IsColouredHomfly L W := by
  rw [isColouredHomfly_iff_eq_colouredValue hfc he]
  refine ⟨fun h => funext fun A => h A _ le_rfl, fun h A N hN => ?_⟩
  subst h
  exact (Bundled.value_eq_value_of_le _ _ (isWordOn_natWord w) hN _ le_rfl _).symm

end Published2.Links.ColouredWord
