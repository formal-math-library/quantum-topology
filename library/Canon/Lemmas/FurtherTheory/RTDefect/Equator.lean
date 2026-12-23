/-
Equators of decorated spheres.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.StrandObjects
import Canon.Lemmas.FurtherTheory.RTDefect.WallArcs

/-!
# Rows of punctures on an equator

The equator of a surface `R(S, τ)` runs through the punctures, which lie in two rows.  The walls at
a puncture are met in order along it.

## Main definitions

* `DefectTQFT.RTDefect.EquatorialSphere P E`: the surfaces with an equator.
* `DefectTQFT.RTDefect.EquatorialSphere.ends d b i behind`: the walls at a puncture.
* `DefectTQFT.RTDefect.EquatorialSphere.HasArcs d`: no wall comes back to the same puncture.

## Main results

* `DefectTQFT.RTDefect.EquatorialSphere.nodup_circle`: the vertices on the equator.
* `DefectTQFT.RTDefect.EquatorialSphere.exists_isPuncture`: the order around a puncture.
* `DefectTQFT.RTDefect.exists_mark_of_piece`: from every piece of a wall one comes to a puncture.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

/-- If the edges of the walls lie on arcs between marks, one comes from them to a mark. -/
theorem exists_mark_of_piece {L : Fin 4 → Type u} {S : StratifiedComplex L 1}
    {marks : Bool → List ℕ} {u w : ℕ}
    (h : ∃ l, IsArc S {v | ∃ b, v ∈ marks b} l ∧ [u, w] <:+: l) :
    ∃ p b, p ∈ marks b ∧ Relation.ReflTransGen (IsWallEdge S) u p := by
  obtain ⟨l, hl, s, t, rfl⟩ := h
  have hne : (u :: w :: t) ≠ [] := List.cons_ne_nil _ _
  obtain ⟨b, hb⟩ := (hl.2.2 ((u :: w :: t).getLast hne) (by simp)).2 (.inr (by
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
      List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne]))
  have hc : (u :: w :: t).IsChain (IsWallEdge S) := by
    have := hl.2.1
    rw [List.append_assoc] at this
    exact (List.isChain_append.1 this).2.1
  exact ⟨_, b, hb, List.relationReflTransGen_of_exists_isChain_cons (w :: t) hc rfl⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- A puncture is no point of a region. -/
theorem SphereDrawing.label_ne_region (d : SphereDrawing P E) {b : Bool} {v : ℕ}
    (hv : v ∈ d.marks b) (c : ι) : d.sphere.label {v} ≠ some ⟨3, c⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have h := (d.isPuncture b ⟨i, hi⟩).label_point
  intro hc
  match d.strand b ⟨i, hi⟩, h with
  | .inl x, h => exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hc.symm.trans h.1))) (by norm_num)
  | .inr w, h => exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hc.symm.trans h.1))) (by norm_num)

variable (P E) in
/-- A surface `R(S, τ)` with an equator: a circle of edges in the regions that runs from a left end
through the positive punctures to a right end and back through the negative ones.  The tangent
vectors of all punctures point along it to the right, and the walls lie behind it or in front of it.
-/
structure EquatorialSphere extends SphereDrawing P E where
  /-- The left end. -/
  left : ℕ
  /-- The right end. -/
  right : ℕ
  left_ne_right : left ≠ right
  label_ends : ∀ v ∈ [left, right], ∃ c, sphere.label {v} = some ⟨3, c⟩
  chain_circle : Cycle.Chain (fun u w => ∃ c, sphere.label {u, w} = some ⟨3, c⟩)
    (left :: marks true ++ right :: (marks false).reverse : List ℕ)
  /-- The next vertices in the walls at every puncture behind the equator and in front of it. -/
  next : ∀ b, Fin (marks b).length → Bool → List ℕ
  next_append : ∀ b i, next b i true ++ next b i false = around b i
  isAround : ∀ b i, ∃ l, [l, (marks b)[i], tangent b i] <:+: left :: marks b ++ [right] ∧
    IsAround sphere (marks b)[i] (if b then 1 else -1)
      (tangent b i :: next b i true ++ l :: next b i false)

namespace EquatorialSphere

variable (d : EquatorialSphere P E)

/-- The numbers of walls behind the equator at the punctures. -/
abbrev back (b : Bool) (i : Fin (d.marks b).length) : ℕ :=
  (d.next b i true).length

/-- The walls at a puncture behind the equator or in front of it: the next vertex in the wall, the
wall, its sign and its action. -/
def ends (b : Bool) (i : Fin (d.marks b).length) (behind : Bool) :
    List (ℕ × WallAction P E (d.strand b i).obj) :=
  (d.next b i behind).zip ((d.strand b i).actions.drop (if behind then 0 else d.back b i))

/-- No wall comes back to the puncture where it begins, so that all walls consist of arcs. -/
def HasArcs : Prop :=
  ∀ u w, IsWallEdge d.sphere u w →
    ∃ l, IsArc d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [u, w] <:+: l

/-- The ends of the equator and the punctures are different vertices. -/
theorem nodup_circle : (d.left :: d.marks true ++ d.right :: (d.marks false).reverse).Nodup := by
  have hn := d.nodup_marks
  rw [List.nodup_append] at hn
  have hl {b : Bool} {v : ℕ} (hv : v ∈ d.marks b) : v ≠ d.left ∧ v ≠ d.right := by
    constructor <;> rintro rfl
    · obtain ⟨c, hc⟩ := d.label_ends d.left (by simp)
      exact d.label_ne_region hv c hc
    · obtain ⟨c, hc⟩ := d.label_ends d.right (by simp)
      exact d.label_ne_region hv c hc
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
    List.mem_reverse, List.nodup_reverse, not_or]
  exact ⟨⟨fun h => (hl h).1 rfl, d.left_ne_right, fun h => (hl h).1 rfl⟩, hn.2.1,
    ⟨fun h => (hl h).2 rfl, hn.1⟩, fun a ha b hb => hb.elim (fun e => e ▸ (hl ha).2)
      fun hb e => hn.2.2 b hb a ha e.symm⟩

/-- Around a puncture one meets the next vertex on the equator, the walls behind the equator, the
vertex before and the walls in front of it. -/
theorem exists_isPuncture (b : Bool) (i : Fin (d.marks b).length) :
    ∃ l r, [l, (d.marks b)[i], r] <:+: d.left :: d.marks b ++ [d.right] ∧
      IsAround d.sphere (d.marks b)[i] (if b then 1 else -1)
        (r :: d.next b i true ++ l :: d.next b i false) ∧
      IsPuncture d.sphere {q | q.1 ∈ d.marks (decide (q.2 = 1))} (d.marks b)[i] (d.strand b i) r
        (if b then 1 else -1) (d.next b i true ++ d.next b i false) := by
  obtain ⟨l, h⟩ := d.isAround b i
  exact ⟨l, _, h.1, h.2, d.next_append b i ▸ d.isPuncture b i⟩

end EquatorialSphere

end DefectTQFT.RTDefect

end
