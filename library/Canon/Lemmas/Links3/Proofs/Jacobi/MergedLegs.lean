import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.Invariance.STUDiagram
import Canon.Published2.JacobiRelation

/-!
# The first diagram of the STU relation for named diagrams

The proofs work with diagrams on the circle whose vertices and legs have numbers as names.  The
diagram `Jacobi.Invariance.stuDiagram v i q l R`, in which the leg `q` of `R` and the one before it
come together at a new vertex, is the official diagram `Published2.JacobiRelation.attachLeg` for
these two legs: the new vertex is called `v`, its slots are turned by `i`, and the new leg is called
`l`.

## Main result

* `Published3.Links.stuDiagram_toTangleDiagram`
-/

namespace Published3.Links

open _root_.Jacobi _root_.Jacobi.Invariance _root_.Jacobi.Diagram _root_.Jacobi.TangleDiagram
open Published2.JacobiRelation (attachLeg)

/-- **The first diagram of the STU relation.**  The diagram of the proofs is the official one, with
the names `v` and `l` for the new vertex and the new leg, up to the choice `i` of the first slot in
the cyclic order at the new vertex; and the legs have the same cyclic order on the circle. -/
theorem stuDiagram_toTangleDiagram {t m : ℕ} (v : Fin (t + 1)) (i : Fin 3) (q : Fin (m + 2))
    (l : Fin (m + 1)) (R : Diagram (Fin t) (Fin (m + 2))) (h : R.IsLegLinked) :
    stuDiagram v i q l R =
        ((attachLeg (R.toTangleDiagram h) (q - 1) q (sub_one_ne q)).graph.map
          (halfEdgeEquiv (finSuccEquiv' v).symm (legShift q l))).conj (slotShift v i) ∧
      (((attachLeg (R.toTangleDiagram h) (q - 1) q (sub_one_ne q)).legs ()).map
        (legShift q l)).IsRotated (List.finRange (m + 1)) := by
  refine ⟨Diagram.ext fun _ => rfl, ?_⟩
  have hq : q + 1 + Fin.last (m + 1) = q := by
    rw [add_assoc, add_comm (1 : Fin (m + 2)), Fin.last_add_one, add_zero]
  have hne (x : Fin (m + 1)) : q + 1 + x.castSucc ≠ q := fun e =>
    (Fin.castSucc_lt_last x).ne (add_left_cancel (e.trans hq.symm))
  have hlegs (x : Fin (m + 1)) : legShift q l ⟨q + 1 + x.castSucc, hne x⟩ = l + 1 + x := by
    rw [← Equiv.eq_symm_apply]
    simp [legShift]
  have h' : ((((List.finRange (m + 2)).map (q + 1 + ·)).filterMap fun a =>
      if h : a ≠ q then some (⟨a, h⟩ : {a // a ≠ q}) else none).map (legShift q l)) =
        (List.finRange (m + 1)).map (l + 1 + ·) := by
    rw [List.finRange_succ_last (n := m + 1), List.map_append, List.map_singleton, hq,
      List.filterMap_append, List.filterMap_cons_none (by simp), List.filterMap_nil,
      List.append_nil, List.map_map, List.filterMap_map, List.map_filterMap,
      ← List.filterMap_eq_map]
    refine List.filterMap_congr fun x _ => ?_
    simp only [Function.comp_apply, dif_pos (hne x), Option.map_some, hlegs]
  have h'' := (finRange_isRotated_map_add (l + 1)).symm
  rw [← h'] at h''
  exact (((finRange_isRotated_map_add (q + 1)).filterMap _).map _).trans h''

end Published3.Links
