import Canon.Lemmas.Links2.Proofs.Subfactor.LoopFunction
import Canon.Lemmas.Links2.Proofs.Subfactor.StringAlgebra
import Canon.Lemmas.Subfactor.ADE.CupTransfer

/-!
# The insertion of a cup in a function on walks

The proofs insert cups in functions on the walks of a graph, which are lists of vertices.  On the
closed walks of even length this is the official action of the annular tangle with one cup on the
planar algebra of the graph.

## Main result

* `Published2.Links.CupInsertion.act_cup_listFun`
-/

open ShadedPlanar BipartiteMultigraph Subfactor

namespace Published2.Links.CupInsertion

/-- A function on lists of vertices as an element of the planar algebra of a graph: its value on a
loop is that on the list of the vertices, from the base back to the base. -/
def listFun {V : Type*} {G : BipartiteMultigraph V} (F : List V → ℂ) {c : Colour}
    (l : G.Loop c) : ℂ :=
  F (l.1.1 :: l.1.2.map Dart.dst)

variable {K : StringGraph}

/-- There is at most one edge between two vertices. -/
theorem adj_le_one (v w : K.V) : (StringAlgebra.graph K).adj v w ≤ 1 := by
  change (if K.adj v w then 1 else 0) ≤ 1
  split_ifs <;> simp

open Classical in
/-- The insertion of a cup at two edges of a path. -/
theorem cupIns_path (F : List K.V → ℂ) {v w : K.V} {α β : List (StringAlgebra.graph K).Dart}
    {d e : (StringAlgebra.graph K).Dart} (h : IsPath v (α ++ d :: e :: β) w) :
    K.cupIns α.length F (v :: (α ++ d :: e :: β).map Dart.dst) =
      if e = d.rev then (√(K.μ d.dst / K.μ d.src) : ℂ) * F (v :: (α ++ β).map Dart.dst) else 0 := by
  induction α generalizing v F with
  | nil =>
    obtain ⟨rfl, he, -⟩ := h
    exact if_congr (LoopFunction.eq_rev_iff adj_le_one he).symm rfl rfl
  | cons a α ih => exact ih (fun r => F (v :: r)) h.2

/-- **The insertion of a cup** after the entry `i` of a list of vertices is the official action of
the annular tangle with a cup between the points `i` and `i + 1`, for every function on lists and
all loops of a finite graph. -/
theorem act_cup_listFun (F : List K.V → ℂ) {s : Bool} {m : ℕ} (i : Fin (2 * m + 1)) :
    ((StringAlgebra.graph K).planarAlgebra K.μ K.μ_pos).act (AnnularTangle.cup s m i)
      (fun _ => listFun F) = listFun (K.cupIns i F) := by
  classical
  funext ⟨(v, L), h⟩
  obtain ⟨i, hi⟩ := i
  obtain ⟨α, d, e, β, rfl, rfl⟩ := LoopFunction.exists_eq_append_cons_cons (L := L) (i := i)
    (by have := h.2.1; dsimp only at this; omega)
  refine (AnnularTangle.act_cup K.μ_pos _ hi h).trans (Eq.trans ?_ (cupIns_path F h.2.2).symm)
  by_cases hd : e = d.rev
  · subst hd
    rw [if_pos rfl, if_pos rfl,
      Checks.HalfTop.extend_of_isLoop _ (LoopFunction.isLoop_backtrack_iff.1 h).1]
    rfl
  · rw [if_neg hd, if_neg hd]

end Published2.Links.CupInsertion
