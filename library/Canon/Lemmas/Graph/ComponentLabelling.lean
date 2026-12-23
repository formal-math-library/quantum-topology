import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting connected components with a labelling

The connected components of a multigraph `G` (Mathlib's `Graph α β`) are those of its simple
graph `G.toSimpleGraph`. A labelling of the vertices that is constant along every edge and
separates vertices not joined by a path counts them: the number of components is the number of
labels used. Such a labelling is computed by merging labels along a list of pairs of vertices,
one pair at a time.
-/

namespace Graph

variable {α β ι : Type*}

/-- The two ends of an edge of a multigraph are joined by a path in its simple graph. -/
theorem IsLink.reachable_toSimpleGraph {G : Graph α β} {e : β} {x y : α} (h : G.IsLink e x y) :
    G.toSimpleGraph.Reachable ⟨x, h.left_mem⟩ ⟨y, h.right_mem⟩ := by
  by_cases hxy : x = y
  · subst hxy
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨fun h' => hxy (congrArg Subtype.val h'), e, h⟩

/-- An equivalence relation on the vertices that contains every link of a multigraph contains
the relation of being joined by a path. -/
theorem rel_of_reachable_toSimpleGraph {G : Graph α β} {R : α → α → Prop} (hR : Equivalence R)
    (h : ∀ e x y, G.IsLink e x y → R x y) {x y : V(G)}
    (hxy : G.toSimpleGraph.Reachable x y) : R x y := by
  obtain ⟨w⟩ := hxy
  induction w with
  | nil => exact hR.refl _
  | cons hadj _ ih =>
    obtain ⟨-, e, he⟩ := hadj
    exact hR.trans (h e _ _ he) ih

/-- Counting the connected components of a multigraph with a labelling of the vertices: if the two
ends of every edge have the same label and two vertices with the same label are always joined by a
path, then the number of components is the number of labels used. -/
theorem natCard_connectedComponent_eq_ncard_image {G : Graph α β} (f : α → ι)
    (h1 : ∀ e x y, G.IsLink e x y → f x = f y)
    (h2 : ∀ x y : V(G), f x = f y → G.toSimpleGraph.Reachable x y) :
    Nat.card G.toSimpleGraph.ConnectedComponent = (f '' V(G)).ncard := by
  have hf : ∀ x y : V(G), G.toSimpleGraph.Reachable x y → f x = f y := fun x y hxy =>
    rel_of_reachable_toSimpleGraph (R := fun a b => f a = f b)
      ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ h1 hxy
  let g : G.toSimpleGraph.ConnectedComponent → (f '' V(G)) :=
    fun c => SimpleGraph.ConnectedComponent.lift
      (fun v : V(G) => (⟨f v, Set.mem_image_of_mem f v.2⟩ : (f '' V(G))))
      (fun v w p _ => Subtype.ext (hf v w ⟨p⟩)) c
  have hg : Function.Bijective g := by
    constructor
    · intro c d
      induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
      induction d using SimpleGraph.ConnectedComponent.ind with | _ w =>
      intro hcd
      exact SimpleGraph.ConnectedComponent.eq.mpr (h2 v w (congrArg Subtype.val hcd))
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨G.toSimpleGraph.connectedComponentMk ⟨x, hx⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective g hg), Nat.card_coe_set_eq]

/-! ### Merging labels along a list of pairs -/

/-- One step of merging labels: every vertex that carries the label of the second entry of the
pair `p` gets the label of the first entry. -/
def mergeLabel [DecidableEq α] (l : α → α) (p : α × α) : α → α :=
  fun w => if l w = l p.2 then l p.1 else l w

/-- Merging never separates two vertices that already have the same label. -/
theorem foldl_mergeLabel_eq_of_eq [DecidableEq α] (ps : List (α × α)) (l : α → α) {x y : α}
    (h : l x = l y) : ps.foldl mergeLabel l x = ps.foldl mergeLabel l y := by
  induction ps generalizing l with
  | nil => exact h
  | cons p ps ih =>
    rw [List.foldl_cons]
    apply ih
    simp only [mergeLabel, h]

/-- After merging along a list of pairs, the two entries of each pair have the same label. -/
theorem foldl_mergeLabel_fst_eq_snd [DecidableEq α] (ps : List (α × α)) (l : α → α)
    {p : α × α} (hp : p ∈ ps) : ps.foldl mergeLabel l p.1 = ps.foldl mergeLabel l p.2 := by
  induction ps generalizing l with
  | nil => simp at hp
  | cons q ps ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · apply foldl_mergeLabel_eq_of_eq
      simp only [mergeLabel, if_true]
      split_ifs <;> rfl
    · exact ih _ hp'

/-- Two vertices that have the same label after merging along a list of pairs are related by
every equivalence relation that contains the pairs and the equality of labels before merging. -/
theorem rel_of_foldl_mergeLabel_eq [DecidableEq α] {S : α → α → Prop} (hS : Equivalence S)
    (ps : List (α × α)) (l : α → α) (hl : ∀ x y, l x = l y → S x y)
    (hps : ∀ p ∈ ps, S p.1 p.2) {x y : α}
    (h : ps.foldl mergeLabel l x = ps.foldl mergeLabel l y) : S x y := by
  induction ps generalizing l with
  | nil => exact hl x y h
  | cons p ps ih =>
    rw [List.foldl_cons] at h
    refine ih (mergeLabel l p) ?_ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) h
    intro a b hab
    have hp : S p.1 p.2 := hps p List.mem_cons_self
    simp only [mergeLabel] at hab
    by_cases ha : l a = l p.2 <;> by_cases hb : l b = l p.2
    · exact hl a b (ha.trans hb.symm)
    · rw [if_pos ha, if_neg hb] at hab
      exact hS.trans (hS.trans (hl a p.2 ha) (hS.symm hp)) (hl p.1 b hab)
    · rw [if_neg ha, if_pos hb] at hab
      exact hS.trans (hS.trans (hl a p.1 hab) hp) (hS.symm (hl b p.2 hb))
    · rw [if_neg ha, if_neg hb] at hab
      exact hl a b hab

end Graph
