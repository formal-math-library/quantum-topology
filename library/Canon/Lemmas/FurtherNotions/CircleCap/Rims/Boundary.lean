/-
The boundary of a cell with rims.
-/
import Canon.ChainFactorization.OpenClosedCategory
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Projection
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Relations

/-!
# The boundary of a cell with rims

A property of ribbon graphs that does not change when an edge is contracted holds for the faces of
a cell if and only if it holds for the cell.  So the projection to the surfaces with the property is
a chain map.

## Main results

* `FurtherNotions.CircleCap.IsInvariant.boundaryTerms_iff`: the faces of a cell.
* `FurtherNotions.CircleCap.IsInvariant.boundaryChain_proj`: the projection is a chain map.
-/

universe w u

namespace FurtherNotions.CircleCap.IsInvariant

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList List

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {l : CellList α β} {T : CellList α β → Prop} (hT : IsInvariant T)
  (h : ∀ {l l' : CellList α β} {p q : ℕ}, l.IsNodal → IsContraction l l' p q → (T l' ↔ T l))

include hT h

/-- **The faces of a cell** have the same properties. -/
theorem boundaryTerms_iff (hl : l.IsNodal) {t : ℤ × CellList α β} (ht : t ∈ l.boundaryTerms d) :
    T t.2 ↔ T l := by
  have hs := (isNodal_boundaryTerms d hl ht).1
  obtain ⟨f, hf⟩ := hl.exists_map_shift
  rw [boundaryTerms, hf] at ht
  obtain ⟨pre, x, post, hg, u, hu, e⟩ := exists_of_mem_splitList ht
  obtain ⟨mk, w, v, V, U, hk, -, rfl, hw, hv, e'⟩ := exists_of_mem_splitTerms hu
  have hmk (z : List (ℕ × Option L)) : (mk z).word = z ∧ (mk z).ends = [] := by
    rcases hk with ⟨h, -⟩ | ⟨c, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have hp : t.2.Perm
      (mk v :: disc (V ++ [(1, lastBrane (V ++ U))]) :: edge 0 1 :: (pre ++ post)) := by
    rw [e, e', append_assoc]
    exact perm_append_comm_assoc pre [mk v, disc _, edge 0 1] post
  rw [← hT.perm_iff hs hp, ← hT.map_slots_iff hl f, hg,
    ← hT.perm_iff (hg ▸ hl.map_slots f) perm_middle]
  refine (h (hs.of_perm hp) (isContraction_merge (U := U.map Prod.fst) (V := V.map Prod.fst)
    (hs.of_perm hp) ?_ ?_ ?_ (hmk v).2 rfl (hmk w).2)).symm
  · rw [(hmk v).1]
    simpa using hv.map Prod.fst
  · simpa [word] using IsRotated.refl (map Prod.fst V ++ [1])
  · rw [(hmk w).1]
    simpa using hw.map Prod.fst

/-- **The projection is a chain map.** -/
theorem boundaryChain_proj (x : SurfaceChains K d α β) :
    boundaryChain K d α β (hT.proj K d x) = hT.proj K d (boundaryChain K d α β x) :=
  hT.isCellKind.boundaryChain_proj (fun hl ht => hT.boundaryTerms_iff h hl ht) x

end FurtherNotions.CircleCap.IsInvariant
