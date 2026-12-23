/-
The corner of the product of an edge with a diagram.
-/
import Canon.CobordismGeneral.Values.Proofs.Targets.Corner

/-!
# The corner of the product of an edge with a diagram

The proofs on the values of cobordism categories multiply a diagram `W` of simplicial sets with an
edge in a new first direction.  In this product they use the simplices that lie over an end of the
edge, or only over the first end, together with those in a subdiagram `s` of `W`.  At each index
these form Mathlib's subcomplex `SSet.Subcomplex.unionProd`, for the ends of the edge and for the
subcomplex that `s` has there.

## Main definition and results

* `Published3.Links.EdgeCorner.over`: the simplices over a subcomplex of the edge.
* `Published3.Links.EdgeCorner.edgeCorner_set`, `Published3.Links.EdgeCorner.edgeFirst_set`
-/

open CategoryTheory Opposite Simplicial SSet CobordismLow CobordismGeneral.Values

namespace Published3.Links.EdgeCorner

variable {m : ℕ} {W : Local.Diagram m}

/-- At an index whose first entry is `q`, the edge has the maps from `q` to `[1]` as simplices.
These are the ones that lie in the subcomplex `T` of the standard edge. -/
def over (T : (Δ[1] : SSet.{0}).Subcomplex) (d : Local.Index (m + 1)) :
    ((headHom (.mk 1) m).obj d).Subcomplex where
  obj _ := {f | stdSimplex.objEquiv.symm f ∈ T.obj (op (d.2.unop 0))}
  map _ _ h := h

/-- A map to a set with two elements is constant exactly when it is not surjective. -/
theorem exists_eq_iff_not_surjective {α : Type*} [Nonempty α] (f : α → Fin 2) :
    (∃ x, ∀ k, f k = x) ↔ ¬ Function.Surjective f := by
  have h2 : ∀ x : Fin 2, x ≠ 1 - x := by decide
  have h2' : ∀ x y : Fin 2, x ≠ y → x = 1 - y := by decide
  constructor
  · rintro ⟨x, hx⟩ h
    obtain ⟨k, hk⟩ := h (1 - x)
    exact h2 x ((hx k).symm.trans hk)
  · intro h
    obtain ⟨y, hy⟩ := not_forall.1 h
    exact ⟨1 - y, fun k => h2' _ _ fun e => hy ⟨k, e⟩⟩

/-- **The corner** is, at each index, the union of the product of the two ends of the edge with `W`
and of the product of the edge with `s`. -/
theorem edgeCorner_set (s : Local.Sub W) (d : Local.Index (m + 1)) :
    (edgeCorner s).set d = (over ∂Δ[1] d).unionProd (s.set ((tailIndex m).obj d)) := by
  refine Subfunctor.ext (funext fun l => Set.ext fun z => ?_)
  refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ z).symm
  exact or_comm.trans (or_congr Iff.rfl (exists_eq_iff_not_surjective _))

/-- The subdiagram with the first end is, at each index, the union of the product of this end with
`W` and of the product of the edge with `s`. -/
theorem edgeFirst_set (s : Local.Sub W) (d : Local.Index (m + 1)) :
    (edgeFirst s).set d =
      (over (stdSimplex.face {0}) d).unionProd (s.set ((tailIndex m).obj d)) := by
  refine Subfunctor.ext (funext fun l => Set.ext fun z => ?_)
  refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ z).symm
  refine or_comm.trans (or_congr Iff.rfl ?_)
  refine Iff.trans ?_ (stdSimplex.mem_face_iff _ _).symm
  exact forall_congr' fun _ => Finset.mem_singleton.symm

end Published3.Links.EdgeCorner
