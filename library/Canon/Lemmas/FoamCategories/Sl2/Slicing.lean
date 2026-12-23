/-
Every planar code can be cut into slices with one minimum, maximum or crossing each.
-/
import Canon.Diagram.Sliced
import Canon.Lemmas.Diagram.Realization.Planar

/-!
# Slices of a planar code

The sweep of a planar code (`Diagram.Realization.Sweepable`) takes it apart by three moves; two of
them are a crossing with one or two maxima on it.  Read upwards it presents the code as a word in
minima, maxima and crossings with two lower and two upper ends, which is the shape of a composite
of ladders in the foam categories.

A line across such a picture is a list of darts: the entry of a strand is the dart at the end of
its arc towards which the strand runs upwards.  Each entry has a mark, which is `true` only if
the strand followed downwards from the line falls into a crossing; a maximum needs a marked left
end, so no component without crossings is made.

## Main definitions and results

* `FoamCat.sliceRow`: one piece between vertical strands.
* `FoamCat.Slice`: the words and lines reached from the empty line by minima, maxima and crossings.
* `FoamCat.exists_slice`: a planar code is reached, using every crossing once.
-/

namespace FoamCat

open Diagram Diagram.Realization

/-- One piece with `x` vertical strands on its left and `y` on its right. -/
def sliceRow (x : ℕ) (e : Elementary) (y : ℕ) : List Elementary :=
  List.replicate x .id ++ e :: List.replicate y .id

/-- The crossing whose bottom left end is on the over strand when `b` is true. -/
def crossPiece (b : Bool) : Elementary := if b then .crossPos else .crossNeg

variable {n : ℕ}

/-- The sliced words of the pictures built up from the empty line, with their crossings, the
highest first, and their upper lines.  A minimum inserts the two ends of an arc as neighbours, a
maximum removes them, and a crossing with the lower ends `(c, i)`, `(c, i + 1)` replaces them by
the far ends of the arcs of its upper ends `(c, i + 3)`, `(c, i + 2)`. -/
inductive Slice (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (isOver : Fin n × ZMod 4 → Bool) :
    List (List Elementary) → List (Fin n) → List ((Fin n × ZMod 4) × Bool) → Prop
  | nil : Slice edge isOver [] [] []
  | strands {w : List (List Elementary)} {cs : List (Fin n)}
      {L : List ((Fin n × ZMod 4) × Bool)} (h : Slice edge isOver w cs L) :
      Slice edge isOver (List.replicate L.length .id :: w) cs L
  | birth {w : List (List Elementary)} {cs : List (Fin n)}
      {L₁ L₂ : List ((Fin n × ZMod 4) × Bool)} (p : Fin n × ZMod 4)
      (h : Slice edge isOver w cs (L₁ ++ L₂)) :
      Slice edge isOver (sliceRow L₁.length .min L₂.length :: w) cs
        (L₁ ++ (p, false) :: (edge p, false) :: L₂)
  | death {w : List (List Elementary)} {cs : List (Fin n)}
      {L₁ L₂ : List ((Fin n × ZMod 4) × Bool)} (p : Fin n × ZMod 4) (b : Bool)
      (h : Slice edge isOver w cs (L₁ ++ (p, true) :: (edge p, b) :: L₂)) :
      Slice edge isOver (sliceRow L₁.length .max L₂.length :: w) cs (L₁ ++ L₂)
  | crossing {w : List (List Elementary)} {cs : List (Fin n)}
      {L₁ L₂ : List ((Fin n × ZMod 4) × Bool)} (c : Fin n) (i : ZMod 4) (b b' : Bool)
      (h : Slice edge isOver w cs (L₁ ++ ((c, i), b) :: ((c, i + 1), b') :: L₂)) :
      Slice edge isOver (sliceRow L₁.length (crossPiece (isOver (c, i))) L₂.length :: w) (c :: cs)
        (L₁ ++ (edge (c, i + 3), true) :: (edge (c, i + 2), true) :: L₂)

/-- A state of the sweep is reached by slices that use each crossing below it once. -/
theorem exists_slice_of_sweepable {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
    {isOver : Fin n × ZMod 4 → Bool} (hee : ∀ d, edge (edge d) = d) {A : Finset (Fin n)}
    {L : List (Fin n × ZMod 4)} (h : Sweepable edge A L) :
    ∃ (w : List (List Elementary)) (cs : List (Fin n)) (M : List ((Fin n × ZMod 4) × Bool)),
      cs.Nodup ∧ cs.toFinset = A ∧ M.map Prod.fst = L ∧ Slice edge isOver w cs M := by
  induction h with
  | nil => exact ⟨[], [], [], List.nodup_nil, rfl, rfl, .nil⟩
  | @root A c hc _ ih =>
    obtain ⟨w, cs, M, hnd, hA, hM, hs⟩ := ih
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff] at hM
    obtain ⟨⟨_, b₀⟩, _, rfl, rfl, ⟨_, b₁⟩, _, rfl, rfl, ⟨_, b₂⟩, _, rfl, rfl, ⟨_, b₃⟩, _, rfl,
      rfl, rfl⟩ := hM
    have h1 := Slice.crossing (L₁ := []) (L₂ := [((c, 2), b₂), ((c, 3), b₃)]) c 0 b₀ b₁
      (by simpa using hs)
    rw [zero_add, zero_add, List.nil_append] at h1
    have h2 := Slice.death (edge := edge) (isOver := isOver) (cs := c :: cs)
      (L₁ := [(edge (c, 3), true)]) (L₂ := [((c, 3), b₃)]) (edge (c, 2)) b₂
      (by rwa [hee, List.singleton_append])
    have h3 := Slice.death (edge := edge) (isOver := isOver) (cs := c :: cs) (L₁ := []) (L₂ := [])
      (edge (c, 3)) b₃ (by rwa [hee, List.nil_append])
    exact ⟨_, c :: cs, [], List.nodup_cons.2 ⟨fun h => by simp [← List.mem_toFinset, hA] at h,
      hnd⟩, by rw [List.toFinset_cons, hA, Finset.insert_erase hc], rfl, h3⟩
  | @cross A L₁ L₂ p c i hc hp _ ih =>
    obtain ⟨w, cs, M, hnd, hA, hM, hs⟩ := ih
    simp only [List.map_eq_append_iff, List.map_eq_cons_iff] at hM
    obtain ⟨M₁, _, rfl, rfl, ⟨_, b₁⟩, _, rfl, rfl, ⟨_, b₂⟩, _, rfl, rfl, ⟨_, b₃⟩, M₂, rfl, rfl,
      rfl⟩ := hM
    have e2 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    have e3 : i + 1 + 3 = i := by rw [add_assoc]; exact add_zero i
    have e4 : i + 1 + 2 = i + 3 := by rw [add_assoc]; rfl
    have h1 := Slice.crossing (L₁ := M₁) (L₂ := ((c, i + 3), b₃) :: M₂) c (i + 1) b₁ b₂
      (by rwa [e2])
    rw [e3, e4, ← hp, hee] at h1
    have h2 := Slice.death (edge := edge) (isOver := isOver) (cs := c :: cs)
      (L₁ := M₁ ++ [(p, true)]) (L₂ := M₂) (edge (c, i + 3)) b₃ (by simpa [hee] using h1)
    exact ⟨_, c :: cs, M₁ ++ (p, true) :: M₂, List.nodup_cons.2
      ⟨fun h => by simp [← List.mem_toFinset, hA] at h, hnd⟩,
      by rw [List.toFinset_cons, hA, Finset.insert_erase hc], by simp, by simpa using h2⟩
  | cup L₁ L₂ p q hpq _ ih =>
    obtain ⟨w, cs, M, hnd, hA, hM, hs⟩ := ih
    obtain ⟨M₁, M₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hM
    exact ⟨_, cs, _, hnd, hA, by simp [hpq], Slice.birth p hs⟩

/-- **Every planar code can be sliced**: its crossings, each once, are reached from the empty line
by minima, maxima and crossings, ending with the empty line. -/
theorem exists_slice (D : PD) : ∃ (w : List (List Elementary)) (cs : List D.Crossing),
    cs.Nodup ∧ (∀ c, c ∈ cs) ∧ Slice D.edge D.isOver w cs [] := by
  obtain ⟨w, cs, M, hnd, hA, hM, hs⟩ := exists_slice_of_sweepable (isOver := D.isOver) D.edge_edge
    (sweepable_univ D.edge_edge D.edge_ne fun z hz hc =>
      exists_flow_potential D.edge D.edge_edge D.edge_ne
        ((isPlanarPairing_iff D.edge_edge).1 D.planar.out) z hz hc)
  obtain rfl := List.map_eq_nil_iff.1 hM
  exact ⟨w, cs, hnd, fun c => by rw [← List.mem_toFinset, hA]; exact Finset.mem_univ c, hs⟩

end FoamCat
