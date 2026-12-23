/-
The Euler characteristic of a compact orientable surface, computed from its genus and its number of
boundary circles, and computed from its homology.
-/
import Canon.Lemmas.Links2.Proofs.Surface.SurfaceType
import Canon.Lemmas.Surface.ClosedTypes.Split
import Canon.Lemmas.Surface.TypeEuler

/-!
# The Euler characteristic of a surface of type `(g, b)`

`Canon.surfaceEulerChar g b` is the number `2 - 2g - b`.  The official
`AlgebraicTopology.eulerCharacteristic S` is the alternating sum of the Betti numbers of `S`.  The
two agree on every compact connected orientable surface of genus `g` with `b` boundary circles, and
there is such a surface for all `g` and `b`.

## Main results

* `Published2.Links.SurfaceEulerChar.eulerCharacteristic_eq`: the two agree on every surface of type
  `(g, b)`.
* `Published2.Links.SurfaceEulerChar.surfaceEulerChar_eq_iff`: the number `2 - 2g - b` is determined
  by the official Euler characteristics of those surfaces.
-/

open AlgebraicTopology

namespace Published2.Links.SurfaceEulerChar

/-- **The two Euler characteristics agree.**  The alternating sum of the Betti numbers of a compact
connected orientable surface of genus `g` with `b` boundary circles is
`Canon.surfaceEulerChar g b`. -/
theorem eulerCharacteristic_eq {S : Type} [TopologicalSpace S] {g b : ℕ}
    (h : Canon.IsSurfaceOfType g b S) : eulerCharacteristic S = Canon.surfaceEulerChar g b :=
  (Links.Surface.isSurfaceOfType_iff_isOfType.1 h).eulerCharacteristic_eq_of_compact.2

/-- `Canon.surfaceEulerChar g b` is the only number which is the official Euler characteristic of
every surface of genus `g` with `b` boundary circles. -/
theorem surfaceEulerChar_eq_iff {g b : ℕ} {k : ℤ} : Canon.surfaceEulerChar g b = k ↔
    ∀ (S : Type) [TopologicalSpace S], Surface.IsOfType S g b 0 → eulerCharacteristic S = k := by
  refine ⟨fun h S _ hS => h ▸ hS.eulerCharacteristic_eq_of_compact.2, fun h => ?_⟩
  obtain ⟨E, -, -, -, hE⟩ := _root_.Surface.exists_isOfType g b
  exact hE.eulerCharacteristic_eq_of_compact.2.symm.trans (h _ hE)

end Published2.Links.SurfaceEulerChar
