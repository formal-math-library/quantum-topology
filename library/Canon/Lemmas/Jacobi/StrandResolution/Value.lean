/-
Values of states on strands and their invariance under moving closed blocks.
-/
import Canon.Lemmas.Jacobi.StrandResolution.Word

/-!
# Resolving the trivalent vertices of a graph along strands

A state of a graph is as in `Canon.Lemmas.Jacobi.Resolution.Ends`, a set of vertices still to be
resolved and a list of ends, together with a strand for every end; the ends of a strand follow
each other in the order of the list.  The STU relation at a site puts the two new ends in the
place, and on the strand, of the old one.  When no vertex is left the value is the class of the
chord diagram on the strands.

## Main definitions

* `Jacobi.StrandResolution.stepCol`: the strands after a site is resolved.
* `Jacobi.StrandResolution.value`: the value of a state.

## Main results

* `Jacobi.StrandResolution.value_slide`: a closed block moves past a neighbour on its strand.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.StrandResolution

open StrandChord Diagram

variable {V L X : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq X]

/-- The strands of the half-edges after those at the vertex `v` are put on the strand `c`. -/
def vertexCol (col : HalfEdge V L → X) (v : V) (c : X) : HalfEdge V L → X :=
  Sum.elim (fun t => if t.1 = v then c else col (Sum.inl t)) fun l => col (Sum.inr l)

omit [DecidableEq L] [DecidableEq X] in
/-- The slots of the vertex take the new strand. -/
@[simp]
theorem vertexCol_slot (col : HalfEdge V L → X) (v : V) (c : X) (i : Fin 3) :
    vertexCol col v c (Sum.inl (v, i)) = c :=
  if_pos rfl

omit [DecidableEq L] [DecidableEq X] in
/-- The slots of another vertex keep their strands. -/
theorem vertexCol_of_ne (col : HalfEdge V L → X) {v u : V} (c : X) (i : Fin 3) (h : u ≠ v) :
    vertexCol col v c (Sum.inl (u, i)) = col (Sum.inl (u, i)) :=
  if_neg h

omit [DecidableEq L] [DecidableEq X] in
/-- The strands of two vertices are set independently. -/
theorem vertexCol_comm (col : HalfEdge V L → X) {v w : V} (c d : X) (h : v ≠ w) :
    vertexCol (vertexCol col v c) w d = vertexCol (vertexCol col w d) v c := by
  funext x
  rcases x with ⟨u, i⟩ | l
  · by_cases hw : u = w
    · subst hw
      rw [vertexCol_slot, vertexCol_of_ne _ _ _ h.symm, vertexCol_slot]
    · by_cases hv : u = v
      · subst hv
        rw [vertexCol_of_ne _ _ _ hw, vertexCol_slot, vertexCol_slot]
      · rw [vertexCol_of_ne _ _ _ hw, vertexCol_of_ne _ _ _ hv, vertexCol_of_ne _ _ _ hv,
          vertexCol_of_ne _ _ _ hw]
  · rfl

variable {G : Diagram V L}

omit [DecidableEq L] [DecidableEq X] in
/-- The ends of a state keep their strands when a vertex still to be resolved is recoloured. -/
theorem vertexCol_of_mem {R : Finset V} {ls : List (HalfEdge V L)} (hS : G.IsState R ls) {v : V}
    (hv : v ∈ R) (col : HalfEdge V L → X) (c : X) {x : HalfEdge V L} (hx : x ∈ ls) :
    vertexCol col v c x = col x := by
  rcases x with ⟨u, i⟩ | l
  · exact vertexCol_of_ne col c i fun e => hS.notMem (u, i) (e ▸ hv) hx
  · rfl

omit [DecidableEq V] [DecidableEq L] [DecidableEq X] in
/-- With no vertex left the edges pair the ends. -/
theorem pairs_of_isState [DecidableEq (HalfEdge V L)] {ls : List (HalfEdge V L)}
    (hS : G.IsState ∅ ls) : Pairs G.pair ls.toFinset := fun x hx =>
  ⟨List.mem_toFinset.mpr ((hS.closed x (Or.inl (List.mem_toFinset.mp hx))).elim id
      fun ⟨_, ht, _⟩ => absurd ht (Finset.notMem_empty _)),
    G.pair_pair x, G.pair_ne x⟩

variable (G)

/-- The strands after the site `s` is resolved: its vertex goes to the strand of the end at the
site. -/
def stepCol (col : HalfEdge V L → X) (s : V × Fin 3) : HalfEdge V L → X :=
  vertexCol col s.1 (col (G.pair (Sum.inl s)))

variable (k : Type*) [CommRing k]

/-- The value of a state, by induction on the number of vertices left. -/
def valueAux : ℕ → (HalfEdge V L → X) → Finset V → List (HalfEdge V L) → ChordAlgebra k X
  | 0, col, R, ls => if R = ∅ then word k G.pair col ls else 0
  | n + 1, col, R, ls =>
    open scoped Classical in
    if h : ∃ s, G.IsSite R ls s then
      valueAux n (stepCol G col h.choose) (R.erase h.choose.1)
          (replaceEnd (G.pair (Sum.inl h.choose)) (newEnds h.choose) ls)
        - valueAux n (stepCol G col h.choose) (R.erase h.choose.1)
          (replaceEnd (G.pair (Sum.inl h.choose)) (newEnds h.choose).reverse ls)
    else if R = ∅ then word k G.pair col ls else 0

/-- The value of a state on strands. -/
def value (col : HalfEdge V L → X) (R : Finset V) (ls : List (HalfEdge V L)) : ChordAlgebra k X :=
  valueAux G k R.card col R ls

/-- The STU relation at a site, between values of states. -/
def valueAt (col : HalfEdge V L → X) (R : Finset V) (ls : List (HalfEdge V L)) (s : V × Fin 3) :
    ChordAlgebra k X :=
  value G k (stepCol G col s) (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) (newEnds s) ls)
    - value G k (stepCol G col s) (R.erase s.1)
      (replaceEnd (G.pair (Sum.inl s)) (newEnds s).reverse ls)

/-- With no vertex left the value is the class of the chord diagram. -/
theorem value_empty (col : HalfEdge V L → X) (ls : List (HalfEdge V L)) :
    value G k col ∅ ls = word k G.pair col ls := by
  simp [value, valueAux]

/-- Without a site and with vertices left the value is zero. -/
theorem value_eq_zero {col : HalfEdge V L → X} {R : Finset V} {ls : List (HalfEdge V L)}
    (hR : R ≠ ∅) (h : ∀ s, ¬ G.IsSite R ls s) : value G k col R ls = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, R.card = n + 1 :=
    ⟨R.card - 1, by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR); omega⟩
  rw [value, hn, valueAux, dif_neg (not_exists.mpr h), if_neg hR]

/-- With a site the value is the STU relation at one of them, whatever the strands. -/
theorem exists_value_eq_valueAt {R : Finset V} {ls : List (HalfEdge V L)}
    (h : ∃ s, G.IsSite R ls s) :
    ∃ s, G.IsSite R ls s ∧
      ∀ col : HalfEdge V L → X, value G k col R ls = valueAt G k col R ls s := by
  classical
  have hmem := h.choose_spec.1
  obtain ⟨n, hn⟩ : ∃ n, R.card = n + 1 :=
    ⟨R.card - 1, by have := Finset.card_pos.mpr ⟨_, hmem⟩; omega⟩
  refine ⟨h.choose, h.choose_spec, fun col => ?_⟩
  have hc : (R.erase h.choose.1).card = n := by
    rw [Finset.card_erase_of_mem hmem, hn]; rfl
  rw [value, hn, valueAux, dif_pos h, valueAt, value, value, hc]

/-- The value depends only on the strands of the ends of the state. -/
theorem value_congr : ∀ {R : Finset V} {ls : List (HalfEdge V L)} {col col' : HalfEdge V L → X},
    G.IsState R ls → (∀ x ∈ ls, col' x = col x) → value G k col' R ls = value G k col R ls := by
  intro R
  induction R using Finset.strongInduction with
  | _ R ih =>
    intro ls col col' hS h
    by_cases hs : ∃ s, G.IsSite R ls s
    · obtain ⟨s, hs, e⟩ := exists_value_eq_valueAt (X := X) G k hs
      have hsub : R.erase s.1 ⊂ R := Finset.erase_ssubset hs.1
      have key : ∀ l : List (HalfEdge V L), l.Perm (newEnds s) →
          ∀ x ∈ replaceEnd (G.pair (Sum.inl s)) l ls, stepCol G col' s x = stepCol G col s x := by
        intro l hl x hx
        rcases mem_replaceEnd.mp hx with ⟨hx, -⟩ | ⟨-, hx⟩
        · rw [stepCol, stepCol, vertexCol_of_mem hS hs.1 _ _ hx, vertexCol_of_mem hS hs.1 _ _ hx,
            h x hx]
        · obtain ⟨j, -, rfl⟩ := mem_newEnds.mp (hl.mem_iff.mp hx)
          rw [stepCol, stepCol, vertexCol_slot, vertexCol_slot, h _ hs.2]
      rw [e, e, valueAt, valueAt, ih _ hsub (hS.resolve hs) (key _ (List.Perm.refl _)),
        ih _ hsub (hS.resolve_reverse hs) (key _ (List.reverse_perm _))]
    · by_cases hR : R = ∅
      · subst hR
        rw [value_empty, value_empty]
        exact word_congr (pairs_of_isState hS) h
      · rw [value_eq_zero G k hR (not_exists.mp hs), value_eq_zero G k hR (not_exists.mp hs)]

variable (X)

/-- The value does not depend on the choice of site on states with at most `n` vertices left. -/
def IndependentUpTo (n : ℕ) : Prop :=
  ∀ (col : HalfEdge V L → X) R ls, R.card ≤ n → G.IsState R ls → ∀ s, G.IsSite R ls s →
    value G k col R ls = valueAt G k col R ls s

variable {G k X}

/-- The independence of the sites, one vertex lower. -/
theorem IndependentUpTo.mono {m n : ℕ} (h : IndependentUpTo X G k n) (hmn : m ≤ n) :
    IndependentUpTo X G k m :=
  fun col R ls hR => h col R ls (hR.trans hmn)

/-- Moving a closed block past a neighbour on its strand when no vertex is left. -/
theorem value_slide_empty {col : HalfEdge V L → X} {A W B : List (HalfEdge V L)}
    {q : HalfEdge V L} (hS : G.IsState ∅ (A ++ W ++ q :: B))
    (hW : G.IsLiveClosed ∅ W) (hcol : ∀ x ∈ W, col x = col q) :
    value G k col ∅ (A ++ W ++ q :: B) = value G k col ∅ (A ++ q :: (W ++ B)) := by
  rw [value_empty, value_empty]
  exact word_slide hS.nodup (pairs_of_isState hS) (fun x hx =>
    (hW x (Or.inl hx)).elim id fun ⟨_, ht, _⟩ => absurd ht (Finset.notMem_empty _)) hcol

/-- **A closed block moves past a neighbour on its strand.**  The block `W` is closed together
with the vertices `U`. -/
theorem value_slide {n : ℕ} (hind : IndependentUpTo X G k n) :
    ∀ {col : HalfEdge V L → X} {R U : Finset V} {A W B : List (HalfEdge V L)} {q : HalfEdge V L},
      R.card ≤ n → G.IsState R (A ++ W ++ q :: B) → U ⊆ R → G.IsLiveClosed U W →
      (∀ x ∈ W, col x = col q) →
      value G k col R (A ++ W ++ q :: B) = value G k col R (A ++ q :: (W ++ B)) := by
  induction n with
  | zero =>
    intro col R U A W B q hR hS hUR hW hcol
    obtain rfl : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hR)
    obtain rfl : U = ∅ := Finset.subset_empty.mp hUR
    exact value_slide_empty hS hW hcol
  | succ n ih =>
    intro col R U A W B q hR hS hUR hW hcol
    have hp : (A ++ W ++ q :: B).Perm (A ++ q :: (W ++ B)) := by
      rw [List.append_assoc]
      exact List.perm_middle.append_left A
    by_cases h : ∃ s, G.IsSite R (A ++ W ++ q :: B) s
    swap
    · by_cases hR0 : R = ∅
      · subst hR0
        obtain rfl : U = ∅ := Finset.subset_empty.mp hUR
        exact value_slide_empty hS hW hcol
      · rw [value_eq_zero G k hR0 (not_exists.mp h),
          value_eq_zero G k hR0 fun s hs => h ⟨s, hs.of_mem_iff fun _ => hp.symm.mem_iff⟩]
    obtain ⟨s, hs⟩ := h
    have hind' := hind.mono n.le_succ
    have hc : (R.erase s.1).card ≤ n := by
      rw [Finset.card_erase_of_mem hs.1]; omega
    rw [hind col R _ hR hS s hs,
      hind col R _ hR (hS.perm hp) s (hs.of_mem_iff fun _ => hp.mem_iff), valueAt, valueAt]
    have hsW : Sum.inl s ∉ W := fun e => hS.notMem s hs.1 (by simp [e])
    have hnW : ∀ t : V × Fin 3, t.1 ∈ U → Sum.inl t ∉ W := fun t ht e =>
      hS.notMem t (hUR ht) (by simp [e])
    have hUW : s.1 ∈ U → G.pair (Sum.inl s) ∈ W := fun hU => by
      rcases hW _ (Or.inr ⟨s, hU, rfl⟩) with e | ⟨t, ht, e⟩
      · exact e
      · exact absurd (e ▸ hs.2) (hS.notMem t (hUR ht))
    set col' := stepCol G col s with hcol'
    have hold : ∀ x ∈ A ++ W ++ q :: B, col' x = col x := fun x hx =>
      vertexCol_of_mem hS hs.1 _ _ hx
    have hnew : ∀ x ∈ (newEnds s : List (HalfEdge V L)), col' x = col (G.pair (Sum.inl s)) :=
      fun x hx => by
        obtain ⟨j, -, rfl⟩ := mem_newEnds.mp hx
        exact vertexCol_slot _ _ _ _
    have hqc : col' q = col q := hold q (by simp)
    have step : ∀ l : List (HalfEdge V L), l.Perm (newEnds s) →
        G.IsState (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) l (A ++ W ++ q :: B)) →
        value G k col' (R.erase s.1) (replaceEnd (G.pair (Sum.inl s)) l (A ++ W ++ q :: B)) =
          value G k col' (R.erase s.1)
            (replaceEnd (G.pair (Sum.inl s)) l (A ++ q :: (W ++ B))) := by
      intro l hl hst
      rw [replaceEnd_append, replaceEnd_append, replaceEnd_cons] at hst ⊢
      rw [replaceEnd_append, replaceEnd_cons, replaceEnd_append]
      by_cases hq : q = G.pair (Sum.inl s)
      · rw [if_pos hq] at hst ⊢
        have hqW : G.pair (Sum.inl s) ∉ W := fun e => by
          rw [← hq] at e
          exact List.disjoint_of_nodup_append hS.nodup (List.mem_append_right A e)
            List.mem_cons_self
        rw [replaceEnd_of_notMem l hqW] at hst ⊢
        have hsub : U ⊆ R.erase s.1 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun e => hqW (hUW (e ▸ hx)), hUR hx⟩
        have hl' : ∀ x ∈ l, col' x = col q := fun x hx => by
          rw [hnew x (hl.mem_iff.mp hx), hq]
        obtain ⟨a, b, rfl⟩ : ∃ a b, l = [a, b] := by
          have hlen := hl.length_eq
          match l, hlen with
          | [a, b], _ => exact ⟨a, b, rfl⟩
        have hWa : ∀ z ∈ [a, b], ∀ x ∈ W, col' x = col' z := fun z hz x hx => by
          rw [hold x (by simp [hx]), hl' z hz, hcol x hx]
        set A' := replaceEnd (G.pair (Sum.inl s)) [a, b] A
        set B' := replaceEnd (G.pair (Sum.inl s)) [a, b] B
        have hst' : G.IsState (R.erase s.1) (A' ++ W ++ a :: (b :: B')) := by simpa using hst
        have h1 := ih hind' hc hst' hsub hW (hWa a (by simp))
        have hst'' : G.IsState (R.erase s.1) (A' ++ [a] ++ W ++ b :: B') := by
          refine hst'.perm ?_
          simp only [List.append_assoc, List.singleton_append]
          exact List.perm_middle.append_left A'
        have h2 := ih hind' hc hst'' hsub hW (hWa b (by simp))
        simpa [List.append_assoc] using h1.trans (by simpa [List.append_assoc] using h2)
      · rw [if_neg hq] at hst ⊢
        set A' := replaceEnd (G.pair (Sum.inl s)) l A
        set B' := replaceEnd (G.pair (Sum.inl s)) l B
        set W' := replaceEnd (G.pair (Sum.inl s)) l W with hW'
        have hst' : G.IsState (R.erase s.1) (A' ++ W' ++ q :: B') := by simpa using hst
        have hcW : ∀ x ∈ W', col' x = col' q := fun x hx => by
          rcases mem_replaceEnd.mp hx with ⟨hx, -⟩ | ⟨hh, hx⟩
          · rw [hqc, hold x (by simp [hx]), hcol x hx]
          · rw [hqc, hnew x (hl.mem_iff.mp hx), hcol _ hh]
        by_cases hqW : G.pair (Sum.inl s) ∈ W
        · have hU : s.1 ∈ U := by
            rcases hW _ (Or.inl hqW) with e | ⟨t, ht, e⟩
            · rw [G.pair_pair] at e
              exact absurd e hsW
            · rw [G.pair_pair] at e
              exact (congrArg Prod.fst (Sum.inl_injective e)) ▸ ht
          have hW'' : G.IsLiveClosed (U.erase s.1) W' :=
            (hW.resolve hU hqW hnW).of_mem_iff fun _ =>
              (replaceEnd_perm_of_perm _ hl.symm _).mem_iff
          exact ih hind' hc hst' (Finset.erase_subset_erase _ hUR) hW'' hcW
        · have hsub : U ⊆ R.erase s.1 := fun x hx =>
            Finset.mem_erase.mpr ⟨fun e => hqW (hUW (e ▸ hx)), hUR hx⟩
          have e : W' = W := replaceEnd_of_notMem l hqW
          exact ih hind' hc hst' hsub (e.symm ▸ hW) hcW
    rw [step _ (List.Perm.refl _) (hS.resolve hs),
      step _ (List.reverse_perm _) (hS.resolve_reverse hs)]

end Jacobi.StrandResolution

end
