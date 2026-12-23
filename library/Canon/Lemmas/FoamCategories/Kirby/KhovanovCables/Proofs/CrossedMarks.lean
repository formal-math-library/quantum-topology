/-
Markings of framed tangles right after crossings.
-/
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkRotation

/-!
# Marks right after crossings

The marked point of a component of a framed tangle may be any of its points, so right after a
crossing, if it takes part in one.

## Main results

* `FoamCat.FramedTangle.exists_marking_crossing`: such a marking.
-/

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- A way once around a component can begin where any of its segments ends. -/
theorem FramedTangle.exists_isCircuit_tail (T : FramedTangle r u v) {s : ℕ × ℕ} {σ : Segment r}
    {i : Fin r} (hs : segmentAt T.layers s = some σ) (hi : σ.strand.1 = some i) :
    ∃ path, IsCircuit T.layers i path ∧
      (path.head?.bind (segmentAt T.layers)).elim (0, 0) Segment.tail = σ.head := by
  choose path hpath using T.exists_circuit
  let M : TangleMarking T := ⟨path, hpath⟩
  have hrot : ∀ n, ∃ N : TangleMarking T, N.path i = (M.path i).rotate n := fun n => by
    induction n with
    | zero => exact ⟨M, (List.rotate_zero _).symm⟩
    | succ n ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N', -, hN'⟩ := N.exists_isMarkTurn i
      exact ⟨N', by rw [hN', hN, List.rotate_rotate]⟩
  obtain ⟨n, hn, hsn⟩ := List.getElem_of_mem ((M.isCircuit i).2 s σ hs hi)
  obtain ⟨N, hN⟩ := hrot (n + 1)
  refine ⟨N.path i, N.isCircuit i, ?_⟩
  have hlt : (n + 1) % (M.path i).length < (M.path i).length := Nat.mod_lt _ (by omega)
  have hf := M.follows_path i hn hlt (by
    rcases Nat.lt_or_ge (n + 1) (M.path i).length with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · have e : n + 1 = (M.path i).length := le_antisymm hn h
      exact Or.inr ⟨e, by rw [e, Nat.mod_self]⟩)
  obtain ⟨σ', τ, hσ', hτ, e⟩ := hf
  obtain rfl : σ' = σ := Option.some_injective _ (by rw [← hσ', ← hs, hsn])
  have hhead : (N.path i).head? = some (M.path i)[(n + 1) % (M.path i).length] := by
    rw [hN, List.head?_eq_getElem?, List.getElem?_rotate (by omega), Nat.zero_add,
      List.getElem?_eq_getElem hlt]
  rw [hhead, Option.bind_some, hτ, Option.elim_some, e]

/-- **Some marking has its marked points right after crossings**, on all components that take part
in one. -/
theorem FramedTangle.exists_marking_crossing (T : FramedTangle r u v) :
    ∃ M : TangleMarking T, ∀ (i : Fin r) (l : TangleLayer r) (x y : TangleStrand r) (o : Bool),
      l ∈ T.layers → l.2.1 = .inr (.inr (.inr (x, y, o))) → (x.1 = some i ∨ y.1 = some i) →
        ∃ (j : ℕ) (p q : List (TangleStrand r)) (x y : TangleStrand r) (o : Bool),
          T.layers[j]? = some (p, .inr (.inr (.inr (x, y, o))), q) ∧
            (x.1 = some i ∧ M.point i = (if x.2 then (j + 1, p.length + 1) else (j, p.length)) ∨
              y.1 = some i ∧ M.point i = if y.2 then (j + 1, p.length) else (j, p.length + 1)) := by
  have key : ∀ i : Fin r, ∃ path, IsCircuit T.layers i path ∧
      ∀ (l : TangleLayer r) (x y : TangleStrand r) (o : Bool),
      l ∈ T.layers → l.2.1 = .inr (.inr (.inr (x, y, o))) → (x.1 = some i ∨ y.1 = some i) →
        ∃ (j : ℕ) (p q : List (TangleStrand r)) (x y : TangleStrand r) (o : Bool),
          T.layers[j]? = some (p, .inr (.inr (.inr (x, y, o))), q) ∧
            let P := (path.head?.bind (segmentAt T.layers)).elim (0, 0) Segment.tail
            (x.1 = some i ∧ P = (if x.2 then (j + 1, p.length + 1) else (j, p.length)) ∨
              y.1 = some i ∧ P = if y.2 then (j + 1, p.length) else (j, p.length + 1)) := by
    intro i
    by_cases h : ∃ (l : TangleLayer r) (x y : TangleStrand r) (o : Bool),
      l ∈ T.layers ∧ l.2.1 = .inr (.inr (.inr (x, y, o))) ∧ (x.1 = some i ∨ y.1 = some i)
    · obtain ⟨⟨p, e, q⟩, x, y, o, hl, he, hxy⟩ := h
      obtain rfl : e = .inr (.inr (.inr (x, y, o))) := he
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hl
      rcases hxy with hx | hy
      · obtain ⟨path, hpath, hP⟩ := T.exists_isCircuit_tail (s := (j, p.length)) (i := i)
          (σ := .ofUpward x (j, p.length) (j + 1, p.length + 1))
          (by simp [segmentAt, hj, layerSegments])
          (by rw [Segment.ofUpward]; split_ifs <;> exact hx)
        refine ⟨path, hpath, fun _ _ _ _ _ _ _ => ⟨j, p, q, x, y, o, hj, Or.inl ⟨hx, ?_⟩⟩⟩
        rw [hP, Segment.ofUpward]
        split_ifs <;> rfl
      · obtain ⟨path, hpath, hP⟩ := T.exists_isCircuit_tail (s := (j, p.length + 1)) (i := i)
          (σ := .ofUpward y (j, p.length + 1) (j + 1, p.length))
          (by simp [segmentAt, hj, layerSegments])
          (by rw [Segment.ofUpward]; split_ifs <;> exact hy)
        refine ⟨path, hpath, fun _ _ _ _ _ _ _ => ⟨j, p, q, x, y, o, hj, Or.inr ⟨hy, ?_⟩⟩⟩
        rw [hP, Segment.ofUpward]
        split_ifs <;> rfl
    · obtain ⟨path, hpath⟩ := T.exists_circuit i
      exact ⟨path, hpath, fun l x y o hl he hxy => absurd ⟨l, x, y, o, hl, he, hxy⟩ h⟩
  choose path hpath h using key
  exact ⟨⟨path, hpath⟩, h⟩

end FoamCat
