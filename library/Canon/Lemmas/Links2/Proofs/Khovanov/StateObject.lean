/-
The shifted smoothings of a link diagram and of a crossing: the versions of the proofs and the
official ones.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovBridge
import Canon.Lemmas.Links2.Proofs.Khovanov.CubeCobordism
import Canon.Published2.TangleCube

/-!
# The shifted smoothings of a link diagram

The proofs take the smoothing of the code of a link diagram in a state, shifted by the sum of the
shifts of its smoothed crossings. The official notion is the shifted resolution at a vertex of the
cube of a tangle diagram. They are equal on the tangle diagrams without ends, and the shifted
smoothings of a single crossing are the terms of its official complex.

## Main results

* `Published2.Links.TangleCube.vertexObject_ofCode`: the shifted smoothings of a state are equal.
* `Published2.Links.TangleCube.crossingBracket_X`: the terms of the complex of a crossing.
-/

open BarNatan CategoryTheory Published2.Links.CubeCobordism

namespace Published2.Links.TangleCube

/-- **The shifted smoothings are equal.** On the tangle diagram given by the code of a link diagram,
with any choice of its regions, the official object at the vertex of a state is the one of the
proofs. -/
theorem vertexObject_ofCode (Q : Diagram.PD) {n : ℕ}
    {region : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0 → Fin n}
    {base : Option (Fin Q.numCrossings) → Fin n} {sides : Fin Q.loops → Sym2 (Fin n)}
    (h : (ArcDiagram.ofPD Q).IsRegions n region base sides) (s : Q.State) :
    Published2.TangleCube.vertexObject ℚ (ofCode Q h) s = ArcDiagram.stateObj Q s :=
  congrArg (ShiftedDotted.of ℚ ((ofCode Q h).smoothing s)) (ArcDiagram.shift_stateObj Q s).symm

/-- **The shifted smoothings of a crossing** are the terms of its official complex: that in degree
`0` is the `0`-smoothing and that in degree `1` is the `1`-smoothing. -/
theorem crossingBracket_X (ov b : Bool) : (crossingBracket ℚ ov).X (if b then 1 else 0) =
    (Mat_.embedding (ShiftedDotted ℚ 4)).obj (ShiftedDotted.slotObj ℚ ov b) := by
  cases b
  · exact if_pos rfl
  · exact (if_neg (by decide)).trans (if_pos rfl)

/-- The complex of a crossing has no other terms. -/
theorem isZero_crossingBracket_X (ov : Bool) {p : ℤ} (h : ∀ b : Bool, p ≠ if b then 1 else 0) :
    Limits.IsZero ((crossingBracket ℚ ov).X p) :=
  HomologicalComplex.isZero_double_X _ _ p (h false) (h true)

end Published2.Links.TangleCube
