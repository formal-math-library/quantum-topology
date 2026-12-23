import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Published2.Graph.Cayley
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Edge paths in a Cayley graph

The edge path that reads a word ends at the product of its first vertex and the value of the word.
-/

namespace Published2.Graph

variable {ι G : Type*} [Group G] (ν : ι → G)

/-- An edge `(g, a)` starts at `g` and its reverse starts at `g * ν a`. -/
@[simp]
theorem source_cayley (e : G × ι × Bool) :
    (cayley ν).source e = if e.2.2 then e.1 else e.1 * ν e.2.1 := by
  cases h : e.2.2 <;> simp [LinkGraph.source, cayley, h]

@[simp]
theorem target_cayley (e : G × ι × Bool) :
    (cayley ν).target e = if e.2.2 then e.1 * ν e.2.1 else e.1 :=
  rfl

@[simp]
theorem reverse_cayley (e : G × ι × Bool) : (cayley ν).reverse e = (e.1, e.2.1, !e.2.2) :=
  rfl

/-- The path of a word followed by another: the second one starts where the first one ends. -/
theorem cayleyPath_append (g : G) (v w : List (ι × Bool)) :
    cayleyPath ν g (v ++ w) =
      cayleyPath ν g v ++ cayleyPath ν (g * FreeGroup.lift ν (.mk v)) w := by
  induction v generalizing g with
  | nil => simp [cayleyPath]
  | cons s v ih =>
    obtain ⟨a, _ | _⟩ := s <;> simp [cayleyPath, ih, mul_assoc]

/-- The edge path of a word leads from `g` to the product of `g` and the value of the word. -/
theorem isEdgePath_cayleyPath (g : G) (w : List (ι × Bool)) :
    IsEdgePath (cayley ν) g (cayleyPath ν g w) (g * FreeGroup.lift ν (.mk w)) := by
  induction w generalizing g with
  | nil => simp [cayleyPath, IsEdgePath]
  | cons s w ih =>
    obtain ⟨a, _ | _⟩ := s
    · have h := ih (g * (ν a)⁻¹)
      simp only [FreeGroup.lift_mk, List.map_cons, List.prod_cons, mul_assoc] at h ⊢
      exact ⟨by simp, h⟩
    · have h := ih (g * ν a)
      simp only [FreeGroup.lift_mk, List.map_cons, List.prod_cons, mul_assoc] at h ⊢
      exact ⟨by simp, h⟩

variable {ν}

/-- Every edge path from `g` is the edge path of a single word, that of the labels of its edges. -/
theorem eq_cayleyPath_iff {g h : G} {p : List (G × ι × Bool)} (hp : IsEdgePath (cayley ν) g p h)
    (w : List (ι × Bool)) : p = cayleyPath ν g w ↔ w = p.map (·.2) := by
  induction p generalizing g w with
  | nil => cases w with
    | nil => simp [cayleyPath]
    | cons s w => obtain ⟨a, _ | _⟩ := s <;> simp [cayleyPath]
  | cons e p ih =>
    obtain ⟨k, a, b⟩ := e
    obtain ⟨rfl, hp⟩ := hp
    cases w with
    | nil => simp [cayleyPath]
    | cons s w =>
      obtain ⟨c, d⟩ := s
      by_cases hs : (c, d) = (a, b)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs
        cases d <;> simpa [cayleyPath] using ih (by simpa using hp) w
      · refine iff_of_false (fun h => hs ?_) fun h => hs (List.cons.inj h).1
        cases d <;> exact (congrArg Prod.snd (List.cons.inj h).1).symm

/-- The word of a reduced edge path is reduced. -/
theorem isReduced_map_snd {g h : G} {p : List (G × ι × Bool)} (hp : IsEdgePath (cayley ν) g p h)
    (hr : IsReduced (cayley ν) p) : FreeGroup.IsReduced (p.map (·.2)) := by
  induction p generalizing g with
  | nil => exact .nil
  | cons e p ih =>
    cases p with
    | nil => exact .singleton
    | cons e' p =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hr
      refine List.isChain_cons_cons.2 ⟨fun ha => ?_, ih hp.2 h2⟩
      have h3 := hp.2.1
      obtain ⟨k, a, b⟩ := e
      obtain ⟨k', a', b'⟩ := e'
      obtain rfl : a = a' := ha
      by_contra hb
      obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      refine h1 ?_
      cases b <;> simp_all

end Published2.Graph
