import Canon.Lemmas.FloerAnalysis.NICE.DoubleCover
import Canon.Lemmas.Links2.Proofs.CombinatorialMap.CurveMap
import Canon.Published2.Voltage.DerivedMap

/-!
# Double covers of two families of circles

For two transverse families of circles on a surface and a number modulo two for every edge,
`FloerAnalysis.DartMap.doubleCover` is the double cover of the surface whose sheets are exchanged
along the edges with the number `1`, with the families of circles lifted to it.  These numbers are
voltages in the group of order two, and the double cover is the official derived map
`Published2.Voltage.derivedMap`.

## Main results

* `Published2.Links.CurveMap.exists_toDartMap_eq_doubleCover`
-/

open FloerAnalysis

namespace Published2.Links.CurveMap

variable {D V E F : Type*} [Finite D] (N : Published2.CurveMap D V E F) (c : D → ZMod 2)
  (hc : ∀ d, c (N.flip d) = c d)

include hc in
/-- The shifts of the sheets by the numbers of the edges are voltages. -/
theorem isVoltageAssignment_addRight :
    Voltage.IsVoltageAssignment N.toCombinatorialMapB fun d => Equiv.addRight (c d) := fun d =>
  Equiv.ext fun i => congrArg (i + ·) ((hc d).trans (ZModModule.neg_eq_self (c d)).symm)

/-- **Double covers agree**: the double cover of two families of circles is the official derived map
with the lifts of the two families. -/
theorem exists_toDartMap_eq_doubleCover :
    ∃ N' : Published2.CurveMap (D × ZMod 2) (V × ZMod 2) _ _,
      N'.toCombinatorialMapB = Voltage.derivedMap N.toCombinatorialMapB
        (fun d => Equiv.addRight (c d)) (isVoltageAssignment_addRight N c hc) ∧
      (∀ p, N'.edge p ∈ N'.first ↔ N.edge p.1 ∈ N.first) ∧
      toDartMap N' = (toDartMap N).doubleCover c hc := by
  let M := Voltage.derivedMap N.toCombinatorialMapB
    (fun d => Equiv.addRight (c d)) (isVoltageAssignment_addRight N c hc)
  have h : ∀ p, M.edge p ∈ M.edge '' {p | N.edge p.1 ∈ N.first} ↔ N.edge p.1 ∈ N.first := by
    refine fun p => ⟨?_, fun h => ⟨p, h, rfl⟩⟩
    rintro ⟨q, hq, h⟩
    rcases (M.edge_eq_iff q p).1 h with rfl | rfl
    · exact hq
    · exact (congrArg (· ∈ N.first) ((N.edge_eq_iff q.1 (N.flip q.1)).2 (.inr rfl))).mp hq
  refine ⟨{ M with
    first := M.edge '' {p | N.edge p.1 ∈ N.first}
    rot_four := fun p => Prod.ext (N.rot_four p.1) rfl
    rot_two_ne := fun p h => N.rot_two_ne p.1 (congrArg Prod.fst h)
    edge_rot_mem_iff := fun p => (h _).trans ((N.edge_rot_mem_iff p.1).trans (not_congr (h p)).symm)
    }, rfl, h, dartMap_ext rfl (Equiv.ext fun _ => rfl) fun p => ?_⟩
  exact (colour_toDartMap _ p).trans ((h p).trans (colour_toDartMap N p.1).symm)

end Published2.Links.CurveMap
