import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovEdge

/-!
# The cobordisms on the edges of the cube of a link code

The proofs take the cobordism between two smoothings of a link from a planar code of the link.
Officially it is taken from a record of a tangle diagram without ends.  A record consists of the
arcs and crossings of a code together with the regions of the plane.  Every code has such a record,
and the cobordisms of the code are those of each of its records.

## Main results

* `record`, `exists_isRegions`: the official records of a code.
* `stateCobordism_eq_cubeCob`: the cobordisms between the smoothings agree.
-/

namespace Published2.Links.BarNatan

open _root_.BarNatan Diagram

/-- The official record of a tangle diagram without ends that has the arcs and crossings of a code
`Q` and given regions. -/
def record (Q : PD) {n : ℕ} {region : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0 → Fin n}
    {base : Option (Fin Q.numCrossings) → Fin n} {sides : Fin Q.loops → Sym2 (Fin n)}
    (h : (ArcDiagram.ofPD Q).IsRegions n region base sides) : TangleDiagram 0 :=
  ⟨Q.numCrossings, ArcDiagram.ofPD Q, Q.oddOver, n, region, base, sides, h⟩

/-- Every code has a record: there are regions for its arcs. -/
theorem exists_isRegions (Q : PD) :
    ∃ n region base sides, (ArcDiagram.ofPD Q).IsRegions n region base sides := by
  obtain ⟨⟨A, n, ⟨region, base, sides⟩, hR⟩, hA⟩ :=
    (ArcDiagram.isDrawable_ofPD Q).exists_planarArcCode
  obtain rfl : A = ArcDiagram.ofPD Q := hA
  exact ⟨n, region, base, sides, hR⟩

/-- The cobordism that the proofs attach to two states of a link code is the official one of every
record of the code. -/
theorem stateCobordism_eq_cubeCob (Q : PD) {n region base sides}
    (h : (ArcDiagram.ofPD Q).IsRegions n region base sides) (s t : Q.State) :
    ArcDiagram.stateCobordism Q s t = (record Q h).cubeCob s t :=
  rfl

end Published2.Links.BarNatan
