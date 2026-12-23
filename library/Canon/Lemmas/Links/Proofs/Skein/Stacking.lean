import Canon.Lemmas.Skein.Stacking
import Canon.Published.Skein.Stacking

/-!
# Two constructions of the stacking of relative graphs

To stack a relative graph `g` on a relative graph `f`, one removes the sink of `f` and the source of
`g` and joins the last edge of `f` to the first edge of `g`. In `Skein.RelGraphRep.stackGraph` the
vertices and edges are taken from the disjoint sum of the two graphs, and the last edge of `f`
stands for the joined edge. The graph `Published.Skein.stackGraph` has a separate joined edge. The
two graphs are isomorphic, by an isomorphism that identifies the relative graphs
`Skein.RelGraphRep.stack` and `Published.Skein.stackRep`.

## Main results

* `Published.Links.Stacking.stackGraphIso`: the isomorphism of the two graphs.
* `Published.Links.Stacking.stack_map_comp_realize`: it carries the map of one stacking to the map
  of the other.
* `Published.Links.Stacking.mk_stack`: the two stackings are in the same class.
-/

open unitInterval

namespace Published.Links.Stacking

open _root_.Skein _root_.Skein.SikoraGraph

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {n : ℕ} (f g : RelGraphRep X x₀ n)

/-- The two choices of the edge that ends at the sink are equal. -/
theorem lastEdge_eq : Published.Skein.lastEdge f.isGnPrime.sink = f.lastEdge :=
  ((Published.Skein.tgt_eq_iff f.isGnPrime.sink f.lastEdge).1 f.tgt_lastEdge).symm

/-- The two choices of the edge that begins at the source are equal. -/
theorem firstEdge_eq : Published.Skein.firstEdge f.isGnPrime.source = f.firstEdge :=
  ((Published.Skein.src_eq_iff f.isGnPrime.source f.firstEdge).1 f.src_firstEdge).symm

/-- The vertices of the two stackings. -/
def vertexEquiv : Published.Skein.StackVertex f.t g.s ≃ (f.stackGraph g).V where
  toFun := Sum.elim (fun v => ⟨.inl v, fun h => h.elim (fun h => v.2 (Sum.inl_injective h))
      fun h => Sum.inl_ne_inr h⟩)
    fun v => ⟨.inr v, fun h => h.elim (fun h => Sum.inr_ne_inl h)
      fun h => v.2 (Sum.inr_injective h)⟩
  invFun
    | ⟨.inl v, hv⟩ => .inl ⟨v, fun h => hv (.inl (congrArg Sum.inl h))⟩
    | ⟨.inr v, hv⟩ => .inr ⟨v, fun h => hv (.inr (congrArg Sum.inr h))⟩
  left_inv := by rintro (v | v) <;> rfl
  right_inv := by rintro ⟨v | v, hv⟩ <;> rfl

/-- The edges of the two stackings: the joined edge `none` corresponds to the last edge of `f`. -/
noncomputable def edgeMap : Published.Skein.StackEdge f.t g.s → (f.stackGraph g).E
  | none => ⟨.inl f.lastEdge, Sum.inl_ne_inr⟩
  | some (.inl e) => ⟨.inl e, Sum.inl_ne_inr⟩
  | some (.inr e) => ⟨.inr e, fun h => e.2 (Sum.inr_injective h ▸ g.src_firstEdge)⟩

theorem edgeMap_bijective : Function.Bijective (edgeMap f g) := by
  constructor
  · rintro (_ | e | e) (_ | e' | e') h
    · rfl
    · exact absurd (Sum.inl_injective (congrArg Subtype.val h) ▸ f.tgt_lastEdge) e'.2
    · exact absurd (congrArg Subtype.val h) Sum.inl_ne_inr
    · exact absurd (Sum.inl_injective (congrArg Subtype.val h) ▸ f.tgt_lastEdge) e.2
    · exact congrArg (some ∘ Sum.inl) (Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))
    · exact absurd (congrArg Subtype.val h) Sum.inl_ne_inr
    · exact absurd (congrArg Subtype.val h) Sum.inr_ne_inl
    · exact absurd (congrArg Subtype.val h) Sum.inr_ne_inl
    · exact congrArg (some ∘ Sum.inr) (Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)))
  · rintro ⟨e | e, he⟩
    · by_cases h : f.graph.tgt e = f.t
      · exact ⟨none, Subtype.ext (congrArg Sum.inl (RelGraphRep.eq_lastEdge h).symm)⟩
      · exact ⟨some (.inl ⟨e, h⟩), rfl⟩
    · exact ⟨some (.inr ⟨e, fun h => he (congrArg Sum.inr (RelGraphRep.eq_firstEdge h))⟩), rfl⟩

theorem stackEdge_true_none : f.stackEdge g true (edgeMap f g none) = .inr g.firstEdge :=
  f.stackEdge_true_of_eq g rfl

theorem stackEdge_true_inl (e : {e // f.graph.tgt e ≠ f.t}) :
    f.stackEdge g true (edgeMap f g (some (.inl e))) = .inl e.1 :=
  f.stackEdge_true_of_ne g fun h => e.2 (Sum.inl_injective h ▸ f.tgt_lastEdge)

theorem stackEdge_true_inr (e : {e // g.graph.src e ≠ g.s}) :
    f.stackEdge g true (edgeMap f g (some (.inr e))) = .inr e.1 :=
  f.stackEdge_true_of_ne g Sum.inr_ne_inl

/-- **The stacking of graphs.** For relative graphs `f` and `g` the graph
`Published.Skein.stackGraph` is isomorphic to the graph `Skein.RelGraphRep.stackGraph`. The
isomorphism is the identity on the vertices, edges and loops of the two graphs, and it sends the
joined edge to the last edge of `f`. -/
noncomputable def stackGraphIso :
    Iso (Published.Skein.stackGraph f.isGnPrime.sink g.isGnPrime.source) (f.stackGraph g) where
  V := vertexEquiv f g
  E := Equiv.ofBijective (edgeMap f g) (edgeMap_bijective f g)
  L := Equiv.refl _
  src_comm := by
    rintro (_ | e | e)
    · exact Subtype.ext (congrArg (Sum.inl ∘ f.graph.src) (lastEdge_eq f).symm)
    · rfl
    · rfl
  tgt_comm := by
    rintro (_ | e | e)
    · exact Subtype.ext ((congrArg (f.endVertex g true) (stackEdge_true_none f g)).trans
        (congrArg (Sum.inr ∘ g.graph.tgt) (firstEdge_eq g).symm))
    · exact Subtype.ext (congrArg (f.endVertex g true) (stackEdge_true_inl f g e))
    · exact Subtype.ext (congrArg (f.endVertex g true) (stackEdge_true_inr f g e))
  index_comm := by
    rintro ⟨_ | e | e, _ | _⟩
    · exact congrArg (fun e => f.graph.incidenceIndex (e, false)) (lastEdge_eq f).symm
    · exact (congrArg (fun e => (f.graph.sum g.graph).incidenceIndex (e, true))
        (stackEdge_true_none f g)).trans
        (congrArg (fun e => g.graph.incidenceIndex (e, true)) (firstEdge_eq g).symm)
    · rfl
    · exact congrArg (fun e => (f.graph.sum g.graph).incidenceIndex (e, true))
        (stackEdge_true_inl f g e)
    · rfl
    · exact congrArg (fun e => (f.graph.sum g.graph).incidenceIndex (e, true))
        (stackEdge_true_inr f g e)

/-- The isomorphism of the stackings carries the source to the source. -/
theorem stackGraphIso_source :
    (stackGraphIso f g).V (Published.Skein.stackRep f g).s = (f.stack g).s := rfl

/-- The isomorphism of the stackings carries the sink to the sink. -/
theorem stackGraphIso_sink :
    (stackGraphIso f g).V (Published.Skein.stackRep f g).t = (f.stack g).t := rfl

/-- **The stacking of relative graphs.** The isomorphism of the graphs carries the map of the
relative graph `Skein.RelGraphRep.stack` to the map of the relative graph
`Published.Skein.stackRep`. -/
theorem stack_map_comp_realize :
    (f.stack g).map.comp (stackGraphIso f g).realize = (Published.Skein.stackRep f g).map := by
  ext x : 1
  induction x using Quot.ind with
  | mk c =>
    rcases c with (v | v) | ⟨_ | e | e, τ⟩ | ⟨l | l, τ⟩
    · rfl
    · rfl
    · change f.joinEdgeMap g (f.stackSumMap g) (f.stackSumMap_mid g) ⟨.inl f.lastEdge, _⟩ τ =
        Published.Skein.stackEdgePath _ _ _ _ (Published.Skein.compressLower_map_t f g) none τ
      rw [Published.Skein.stackEdgePath_none_apply, lastEdge_eq, firstEdge_eq]
      refine (if_pos rfl).trans ?_
      unfold RelGraphRep.joinPath
      rw [Path.trans_apply]
      split_ifs <;> rfl
    · have h : (Sum.inl e.1 : f.graph.E ⊕ g.graph.E) ≠ .inl f.lastEdge := fun h =>
        e.2 (Sum.inl_injective h ▸ f.tgt_lastEdge)
      exact if_neg h
    · have h : (Sum.inr e.1 : f.graph.E ⊕ g.graph.E) ≠ .inl f.lastEdge := Sum.inr_ne_inl
      change f.joinEdgeMap g (f.stackSumMap g) (f.stackSumMap_mid g) ⟨.inr e.1, _⟩ τ = _
      refine (if_neg h).trans ?_
      rfl
    · rfl
    · rfl

/-- The relative graphs `Skein.RelGraphRep.stack` and `Published.Skein.stackRep` are in the same
class of relative graphs up to isomorphism and homotopy. -/
theorem mk_stack :
    (Quot.mk _ (f.stack g) : RelGraphIn X x₀ n) = Quot.mk _ (Published.Skein.stackRep f g) :=
  (Quot.sound ⟨stackGraphIso f g,
    (stack_map_comp_realize f g).symm ▸ ContinuousMap.HomotopicRel.refl _⟩).symm

end Published.Links.Stacking
