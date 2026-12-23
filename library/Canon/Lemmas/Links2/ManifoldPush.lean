import Canon.Published2.ManifoldPush

/-!
# The map underlying the canonical morphism from a family of manifolds to its push

## Main definitions

* `Published2.ManifoldPush.pushMap`: the map of pointed disjoint unions from a finite family of
  manifolds to its push along a map of pointed finite sets.
* `Published2.ManifoldPush.pushSection`: its section.
-/

universe u

open FactorizationHomology Topology

namespace Published2.ManifoldPush

variable {n l : ℕ} {X : MfldOp.Fam.{u} n} {α : Fin X.1 → Option (Fin l)}

/-- The map of pointed disjoint unions that includes `M_i` in the disjoint union `N_j` if `α i = j`
and sends `M_i` to the base point if `α` sends `i` to the base point. -/
def pushMap (α : Fin X.1 → Option (Fin l)) : X.pointed → (push X α).pointed :=
  Sum.elim (fun x => if h : (α x.1).isSome then
    .inl ⟨(α x.1).get h, ⟨x.1, (Option.some_get h).symm⟩, x.2⟩ else .inr ⟨⟩) .inr

theorem pushMap_some {i : Fin X.1} {j : Fin l} (h : α i = some j) (m : X.2 i) :
    pushMap α (.inl ⟨i, m⟩) = .inl ⟨j, ⟨i, h⟩, m⟩ := by
  have hi : (α i).isSome := h ▸ rfl
  obtain rfl : j = (α i).get hi := (Option.get_of_eq_some hi h).symm
  exact dif_pos hi

theorem pushMap_none {i : Fin X.1} (h : α i = none) (m : X.2 i) :
    pushMap α (.inl ⟨i, m⟩) = .inr ⟨⟩ :=
  dif_neg (by simp [h])

theorem indexPt_pushMap (x : X.pointed) :
    (push X α).indexPt (pushMap α x) = (X.indexPt x).bind α := by
  rcases x with ⟨i, m⟩ | _
  · refine Eq.trans ?_ (Option.bind_some i α).symm
    cases h : α i with
    | none => rw [pushMap_none h]; rfl
    | some j => rw [pushMap_some h]; rfl
  · rfl

theorem continuous_pushMap : Continuous (pushMap (X := X) α) := by
  refine continuous_sum_dom.2 ⟨continuous_sigma fun i => ?_, continuous_inr⟩
  cases h : α i with
  | none => exact continuous_const.congr fun m => (pushMap_none h m).symm
  | some j =>
    exact (continuous_inl.comp (continuous_sigmaMk.comp continuous_sigmaMk)).congr
      fun m => (pushMap_some h m).symm

/-- The map in the other direction that is the inclusion of `M_i` on the summand `M_i` of `N_j`. -/
def pushSection (α : Fin X.1 → Option (Fin l)) : C((push X α).pointed, X.pointed) :=
  ⟨Sum.map (fun y => ⟨y.2.1, y.2.2⟩) id, by
    refine Continuous.sumMap (continuous_sigma fun j => continuous_sigma fun i => ?_) continuous_id
    exact continuous_sigmaMk (σ := fun i => (X.2 i : Type u))⟩

theorem pushMap_pushSection (y : (push X α).pointed) : pushMap α (pushSection α y) = y := by
  rcases y with ⟨j, i, m⟩ | _
  · exact pushMap_some i.2 m
  · rfl

theorem pushSection_pushMap {x : X.pointed} (hx : pushMap α x ∈ Set.range Sum.inl) :
    pushSection α (pushMap α x) = x := by
  rcases x with ⟨i, m⟩ | _
  · cases h : α i with
    | none => simp [pushMap_none h] at hx
    | some j =>
      rw [pushMap_some h]
      rfl
  · rfl

theorem isEmbedding_pushMap :
    IsEmbedding ((Set.range Sum.inl).restrictPreimage (pushMap (X := X) α)) :=
  Function.LeftInverse.isEmbedding
    (f := fun y => ⟨pushSection α y, by simp [pushMap_pushSection]⟩)
    (fun x => Subtype.ext (pushSection_pushMap x.2))
    (((pushSection α).continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_pushMap.restrictPreimage

end Published2.ManifoldPush
