import Canon.Lemmas.FurtherNotions.BoundaryParts
import Canon.Lemmas.StatementNotions.PLBlobs.Summands
import Canon.Lemmas.StatementNotions.PLUnion.Values

/-!
# The rest of the boundary of a union

Let `W` be the union of `M` and `M'` along a part of their boundaries.  The rest of the boundary of
`M` is a part of the boundary of `W`; what remains is the rest of the boundary of `M'`.

## Main definitions

* `PLBlob.GluedAlong.restPart`
-/

open Set PLTopology

noncomputable section

namespace PLBlob.GluedAlong

variable {k : ℕ} {M M' W : Manifold (k + 1)} {Y : Manifold k} (G : GluedAlong M M' Y W)

/-- The rest of the boundary of `M'` is the closure of the complement of that of `M`. -/
theorem exists_range_eq_closure : ∃ r : G.right.rest → W.boundary, IsPL r ∧ Function.Injective r ∧
    range r = closure (range G.exists_restIncl.choose)ᶜ ∧
      W.incl ∘ r = G.inr ∘ M'.incl ∘ G.right.restIncl := by
  obtain ⟨hβ, -, hβW⟩ := G.exists_restIncl.choose_spec
  obtain ⟨r, hβ', hβi', hβW'⟩ := G.symm.exists_restIncl
  refine ⟨r, hβ', hβi', subset_antisymm ?_ (closure_minimal (fun w hw => ?_)
    (isCompact_range hβ'.continuous).isClosed), hβW'⟩
  · rintro _ ⟨y, rfl⟩
    refine map_mem_closure hβ'.continuous (G.right.rest.dense_compl_rim y) fun y hy => ?_
    rintro ⟨x, hx⟩
    obtain ⟨z, -, hz⟩ := (G.inl_rest_eq_iff x y).1 ((congrFun hβW x).symm.trans
      ((congrArg W.incl hx).trans (congrFun hβW' y)))
    obtain ⟨ι, -, hι, hι'⟩ := G.right.exists_corner
    obtain ⟨z, rfl, -⟩ := (hι' _ _).1 hz
    exact hy (hι z)
  · obtain ⟨x, hx⟩ | ⟨x, hx⟩ := G.mem_range_incl.1 ⟨w, rfl⟩
    · exact (hw ⟨x, W.incl_injective ((congrFun hβW x).trans hx)⟩).elim
    · exact ⟨x, W.incl_injective ((congrFun hβW' x).trans hx)⟩

/-- The rest of the boundary of `M`, as a part of the boundary of the union. -/
def restPart : BoundaryPart W G.left.rest where
  incl := G.exists_restIncl.choose
  isPL_incl := G.exists_restIncl.choose_spec.1
  incl_injective := G.exists_restIncl.choose_spec.2.1
  exists_rest := let ⟨r, hr, hr', h, _⟩ := G.exists_range_eq_closure; ⟨_, r, hr, hr', h⟩

theorem incl_restPart (x : G.left.rest) :
    W.incl (G.restPart.incl x) = G.inl (M.incl (G.left.restIncl x)) :=
  congrFun G.exists_restIncl.choose_spec.2.2 x

/-- What remains is the rest of the boundary of `M'`. -/
theorem exists_homeo_restPart : ∃ e : G.right.rest.Homeo G.restPart.rest,
    ∀ x, W.incl (G.restPart.restIncl (e x)) = G.inr (M'.incl (G.right.restIncl x)) :=
  let ⟨_, hr, hr', h, hW⟩ := G.exists_range_eq_closure
  let ⟨e, he⟩ := FurtherNotions.BoundaryParts.exists_homeo_rest G.restPart hr hr' h
  ⟨e, fun x => (congrArg W.incl (he x)).trans (congrFun hW x)⟩

end PLBlob.GluedAlong
