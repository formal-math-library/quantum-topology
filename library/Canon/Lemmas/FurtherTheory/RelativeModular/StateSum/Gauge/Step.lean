/-
A step of the sweep of a vertex as a 2–3 move.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.SplitColouring
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Moves.TwoThree

/-!
# A step of the sweep

Let the tetrahedron `t` at `v` meet the split set `X` across one of its three sides at `v`, with
the edge from `v` to the vertex `R` opposite to that side on no tetrahedron of `X`. The splits
along `X` and along `X ∪ {t}` then differ by a 2–3 move around the new edge from `w` to `R`. With
`t = v A R B` listed positively the five points are `v w A R B`.

## Main definitions and results

* `SpineCalculus.TetComplex.IsSideStep`: the hypothesis, for a positive listing of `t`.
* `SpineCalculus.TetComplex.exists_isSideStep`: a listing exists.
* `SpineCalculus.TetComplex.IsSideStep.twoThree`: the move; kept edges and faces keep their names.
* `SpineCalculus.TetComplex.IsSideStep.extends_twoThree`: the colouring after the step extends the
  one before.
* `SpineCalculus.TetComplex.IsSideStep.rankedSum_split`: the step keeps the state sum.
-/

open scoped Classical
open Finset

noncomputable section

namespace SpineCalculus

namespace TetComplex

variable (K : TetComplex) (v : K.Vertex) (X : Finset K.Tet)

/-- A positive listing `P` of a tetrahedron `t` outside `X` with `v` in the place `0`, the mate of
the side opposite to the place `2` in `X`, those opposite to `1` and `3` outside, and the edge
between the places `0` and `2` on no tetrahedron of `X`. -/
structure IsSideStep (t : K.Tet) (P : Equiv.Perm (Fin 4)) : Prop where
  /-- The listing is positive. -/
  sign_eq : Equiv.Perm.sign P = 1
  /-- It begins with `v`. -/
  vertex_eq : K.vertex t (P 0) = v
  /-- The tetrahedron is outside. -/
  notMem : t ∉ X
  /-- One side looks into the set. -/
  mate_mem : (K.mate (t, P 2)).1 ∈ X
  /-- The other two sides at `v` look away from it. -/
  mate_notMem : (K.mate (t, P 1)).1 ∉ X ∧ (K.mate (t, P 3)).1 ∉ X
  /-- The edge to the vertex opposite to the first side is off the set. -/
  edge_ne : ∀ u ∈ X, ∀ a b, a ≠ b → K.edge u a b ≠ K.edge t (P 0) (P 2)

variable {K v X}

/-- A tetrahedron at `v` with one of its three sides at `v` towards `X` and the opposite edge off
`X` has such a listing. -/
theorem exists_isSideStep {t : K.Tet} {i j : Fin 4} (hi : K.vertex t i = v) (hij : i ≠ j)
    (ht : t ∉ X) (hj : (K.mate (t, j)).1 ∈ X)
    (hout : ∀ a, a ≠ i → a ≠ j → (K.mate (t, a)).1 ∉ X)
    (he : ∀ u ∈ X, ∀ a b, a ≠ b → K.edge u a b ≠ K.edge t i j) :
    ∃ P, K.IsSideStep v X t P ∧ P 0 = i ∧ P 2 = j := by
  have key : ∀ i j : Fin 4, i ≠ j → ∃ P : Equiv.Perm (Fin 4),
      Equiv.Perm.sign P = 1 ∧ P 0 = i ∧ P 2 = j := by
    decide
  obtain ⟨P, hs, rfl, rfl⟩ := key i j hij
  exact ⟨P, ⟨hs, hi, ht, hj, ⟨hout _ (P.injective.ne (by decide)) (P.injective.ne (by decide)),
    hout _ (P.injective.ne (by decide)) (P.injective.ne (by decide))⟩, he⟩, rfl, rfl⟩

namespace SweepStep

variable (t : K.Tet) (P : Equiv.Perm (Fin 4))

/-- The face that goes, between the two old tetrahedra. -/
def sharedCell : K.SplitCell := .inl (K.faceOf t (P 2), false)

/-- The three faces that come, at the new edge. -/
def innerCell : Fin 3 → K.SplitCell :=
  ![.inr (K.edge t (P 0) (P 2)), .inl (K.faceOf t (P 3), true), .inl (K.faceOf t (P 1), true)]

/-- The place in `t` of a point of the bipyramid, the new vertex counting as `v`. -/
def corner (p : Fin 5) : Fin 4 := P (![0, 0, 1, 2, 3] p)

/-- The name of the edge between two points of the bipyramid. -/
def spanName (p q : Fin 5) : K.SplitEdge :=
  if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) then .inr ()
  else .inl (K.edge t (corner P p) (corner P q), decide (p = 1 ∨ q = 1))

/-- The orders of the two tetrahedra before the step. -/
def oldOrder : Fin 2 → Equiv.Perm (Fin 4) :=
  ![P, K.gluing (t, P 2) * P * Equiv.swap 1 2]

/-- The orders of the three tetrahedra after the step. -/
def newOrder : Fin 3 → Equiv.Perm (Fin 4) :=
  ![P * (Equiv.swap 2 3 * Equiv.swap 1 2), P, P]

/-- The points of the bipyramid. -/
def stepPoint (p : Fin 5) : Option K.Vertex :=
  if p = 1 then none else some (K.vertex t (corner P p))

/-- The faces that remain. -/
abbrev Outer (v : K.Vertex) (X : Finset K.Tet) : Type :=
  {c : K.SplitCell // c ∈ Set.range (splitCell (v := v) (X := X)) ∧ c ≠ sharedCell t P}

end SweepStep

open SweepStep

namespace IsSideStep

variable {t : K.Tet} {P : Equiv.Perm (Fin 4)} (h : K.IsSideStep v X t P)
include h

/-- The tetrahedron of the split over the side towards the set. -/
def oldSide : K.CutSide v X :=
  ⟨((K.mate (t, P 2)).1, (K.mate (t, P 2)).2, K.gluing (t, P 2) (P 0)), h.mate_mem,
    ((K.vertex_gluing (t, P 2)) (P 0) (P.injective.ne (by decide))).1.trans h.vertex_eq,
    fun he => P.injective.ne (by decide : (0 : Fin 4) ≠ 2)
      ((K.gluing (t, P 2)).injective (he.trans (K.gluing_apex (t, P 2)).symm)),
    by rw [Prod.mk.eta, K.mate_mate]; exact h.notMem⟩

/-- The tetrahedra of the split over the two other sides after the step. -/
def newSide (m : Fin 4) (hm : m = 1 ∨ m = 3) : K.CutSide v (insert t X) :=
  ⟨(t, P m, P 0), mem_insert_self t X, h.vertex_eq,
    P.injective.ne (by rcases hm with rfl | rfl <;> decide), fun hc => by
      rcases mem_insert.1 hc with he | he
      · exact K.mate_fst_ne (t, P m) he
      · rcases hm with rfl | rfl
        · exact h.mate_notMem.1 he
        · exact h.mate_notMem.2 he⟩

omit h in
/-- Every element of `Fin 2`, `Fin 3` or `Fin 4` is one of the listed ones. -/
theorem fin_cases_aux : (∀ j : Fin 2, j = 0 ∨ j = 1) ∧ (∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) ∧
    ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  decide

/-- Only the first place of the listing is at `v`. -/
theorem vertex_eq_iff (k : Fin 4) : K.vertex t (P k) = v ↔ k = 0 :=
  ⟨fun he => P.injective (K.vertex_injective t (he.trans h.vertex_eq.symm)),
    fun he => he ▸ h.vertex_eq⟩

/-- A side with its apex off `v` that looks out of `X` into `t` is the side towards `t`. -/
theorem eq_oldSide (p : K.CutSide v X) (hp : (K.mate (p.1.1, p.1.2.1)).1 = t) :
    p = h.oldSide := by
  obtain ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩ := p
  obtain ⟨k, hk⟩ := P.surjective (K.mate (u, j)).2
  have hmate : K.mate (u, j) = (t, P k) := Prod.ext hp hk.symm
  have hback : K.mate (t, P k) = (u, j) := by rw [← hmate, K.mate_mate]
  have hgl : K.vertex t (K.gluing (u, j) i) = v := by
    have := (K.vertex_gluing (u, j) i hij).1
    rw [hmate] at this
    exact this.trans hi
  have hgi : K.gluing (u, j) i = P 0 := by
    obtain ⟨l, hl⟩ := P.surjective (K.gluing (u, j) i)
    rw [← hl] at hgl ⊢
    rw [(h.vertex_eq_iff l).1 hgl]
  have hk2 : k = 2 := by
    have fin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases fin4 k with rfl | rfl | rfl | rfl
    · exact absurd ((K.gluing (u, j)).injective (hgi.trans (by
        rw [K.gluing_apex, hmate]))) hij
    · exact absurd (congrArg Prod.fst hback ▸ hu : (K.mate (t, P 1)).1 ∈ X) h.mate_notMem.1
    · rfl
    · exact absurd (congrArg Prod.fst hback ▸ hu : (K.mate (t, P 3)).1 ∈ X) h.mate_notMem.2
  subst hk2
  refine Subtype.ext ?_
  simp only [oldSide, hback]
  congr
  have h' := congrArg (fun R : Equiv.Perm (Fin 4) => R i) (K.gluing_mate_mul (u, j))
  simp only [hmate, Equiv.Perm.mul_apply, hgi, Equiv.Perm.one_apply] at h'
  exact h'.symm

/-- The kept tetrahedra. -/
abbrev Kept : Type := {s : K.SplitTet v X // s ≠ .inl t ∧ s ≠ .inr h.oldSide}

/-- A kept tetrahedron after the step. -/
def keptTet : h.Kept → K.SplitTet v (insert t X)
  | ⟨.inl u, _⟩ => .inl u
  | ⟨.inr p, hp⟩ => .inr ⟨p.1, mem_insert_of_mem p.2.1, p.2.2.1, p.2.2.2.1, fun hc =>
      (mem_insert.1 hc).elim (fun he => hp.2 (congrArg Sum.inr (h.eq_oldSide p he)))
        p.2.2.2.2⟩

/-- Kept tetrahedra keep the names of vertices, edges and faces. -/
theorem split_keptTet (s : h.Kept) :
    splitVertex (h.keptTet s) = splitVertex s.1 ∧
      splitEdge (h.keptTet s) = splitEdge s.1 ∧
      ∀ a, splitCell (h.keptTet s, a) = splitCell (s.1, a) := by
  obtain ⟨u | p, hs⟩ := s
  · have hu : u ≠ t := fun he => hs.1 (by rw [he])
    refine ⟨funext fun a => ?_, funext fun a => funext fun b => ?_, fun a => ?_⟩ <;>
      simp [keptTet, splitVertex, splitEdge, splitCell, hu]
  · exact ⟨rfl, rfl, fun _ => rfl⟩

/-- The vertices of the tetrahedra before the step: of `t` and of the side towards the set. -/
theorem splitVertex_old (k : Fin 4) :
    splitVertex (.inl t : K.SplitTet v X) (P k) = some (K.vertex t (P k)) ∧
      splitVertex (.inr h.oldSide : K.SplitTet v X) (K.gluing (t, P 2) (P k)) =
        if k = 2 then none else some (K.vertex t (P k)) := by
  refine ⟨by simp [splitVertex, h.notMem], ?_⟩
  simp only [splitVertex, oldSide, ← K.gluing_apex (t, P 2), (K.gluing (t, P 2)).injective.eq_iff,
    P.injective.eq_iff]
  split_ifs with hk
  · rfl
  · rw [(K.vertex_gluing (t, P 2) (P k) (P.injective.ne hk)).1]

/-- The faces of the side towards the set. -/
theorem splitCell_oldSide (k : Fin 4) :
    splitCell ((.inr h.oldSide : K.SplitTet v X), K.gluing (t, P 2) (P k)) =
      if k = 2 then .inl (K.faceOf t (P 2), false) else if k = 0 then .inl (K.faceOf t (P 2), true)
      else .inr (K.edge t (P 0) (P (2 - k - 2 - 0))) := by
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (a j i : Fin 4), a ≠ j → a ≠ i → i ≠ j →
      2 - σ a - σ j - σ i = σ (2 - a - j - i) := by
    decide
  have hne : ∀ k : Fin 4, k ≠ 2 → k ≠ 0 → 2 - k - 2 - 0 ≠ 2 ∧ 2 - k - 2 - 0 ≠ 0 := by decide
  have hf : K.faceOf (K.mate (t, P 2)).1 (K.gluing (t, P 2) (P 2)) = K.faceOf t (P 2) := by
    rw [K.gluing_apex]; exact K.faceOf_mate (t, P 2)
  simp only [splitCell, oldSide, ← K.gluing_apex (t, P 2), (K.gluing (t, P 2)).injective.eq_iff,
    P.injective.eq_iff]
  split_ifs with h2 h0
  · rw [hf]
  · rw [hf]
  · obtain ⟨hm2, hm0⟩ := hne k h2 h0
    rw [show 2 - K.gluing (t, P 2) (P k) - K.gluing (t, P 2) (P 2) - K.gluing (t, P 2) (P 0) =
        K.gluing (t, P 2) (P (2 - k - 2 - 0)) from key (K.gluing (t, P 2) * P) k 2 0 h2 h0
        (by decide)]
    exact congrArg Sum.inr (((K.vertex_gluing (t, P 2)) _ (P.injective.ne hm2)).2 _
      (P.injective.ne (by decide)) (P.injective.ne hm0.symm))

/-- The faces of `t` before the step. -/
theorem splitCell_old (k : Fin 4) :
    splitCell ((.inl t : K.SplitTet v X), P k) = .inl (K.faceOf t (P k), false) := by
  simp [splitCell, h.notMem]

/-- The faces of `t` after the step. -/
theorem splitCell_new (k : Fin 4) :
    splitCell ((.inl t : K.SplitTet v (insert t X)), P k) =
      .inl (K.faceOf t (P k), decide (k ≠ 0)) := by
  simp [splitCell, h.vertex_eq_iff]

/-- The faces of a new tetrahedron. -/
theorem splitCell_newSide (m : Fin 4) (hm : m = 1 ∨ m = 3) (k : Fin 4) :
    splitCell ((.inr (h.newSide m hm) : K.SplitTet v (insert t X)), P k) =
      if k = m then .inl (K.faceOf t (P m), false) else if k = 0 then .inl (K.faceOf t (P m), true)
      else .inr (K.edge t (P 0) (P (2 - k - m - 0))) := by
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (a j i : Fin 4), a ≠ j → a ≠ i → i ≠ j →
      2 - σ a - σ j - σ i = σ (2 - a - j - i) := by
    decide
  simp only [splitCell, newSide, P.injective.eq_iff]
  split_ifs with h2 h0
  · rfl
  · rfl
  · rw [key P k m 0 h2 h0 (by rcases hm with rfl | rfl <;> decide)]

/-- The new faces do not occur before the step. -/
theorem innerCell_notMem (k : Fin 3) :
    (innerCell t P) k ∉ Set.range (splitCell (v := v) (X := X)) := by
  rintro ⟨⟨s, a⟩, hs⟩
  have hface : ∀ (u : K.Tet) (c : Fin 4), u ∈ X → ∀ m : Fin 4, m = 1 ∨ m = 3 →
      K.faceOf u c ≠ K.faceOf t (P m) := fun u c hu m hm he => by
    rcases K.eq_or_eq_mate (x := (t, P m)) (y := (u, c)) he with h' | h'
    · obtain ⟨h1, -⟩ := Prod.ext_iff.1 h'
      simp only at h1
      exact h.notMem (h1 ▸ hu)
    · obtain ⟨h1, -⟩ := Prod.ext_iff.1 h'
      simp only at h1
      have hu' : (K.mate (t, P m)).1 ∈ X := h1 ▸ hu
      rcases hm with rfl | rfl
      · exact h.mate_notMem.1 hu'
      · exact h.mate_notMem.2 hu'
  rcases s with u | p
  · fin_cases k <;> simp [innerCell, splitCell] at hs
    · exact hface u a hs.2.1 3 (.inr rfl) hs.1
    · exact hface u a hs.2.1 1 (.inl rfl) hs.1
  · simp only [splitCell] at hs
    split_ifs at hs with h1 h2 <;> fin_cases k <;> simp [innerCell] at hs
    · exact hface _ _ p.2.1 3 (.inr rfl) hs
    · exact hface _ _ p.2.1 1 (.inl rfl) hs
    · refine h.edge_ne _ p.2.1 _ _ ?_ hs
      obtain ⟨Q, h0, -, h3, -⟩ := fourth_corner a p.1.2.1 p.1.2.2 h1 h2 p.2.2.2.1
      exact h3 ▸ h0 ▸ Q.injective.ne (by decide)

/-- The shared face does not occur after the step. -/
theorem sharedCell_notMem :
    (sharedCell t P) ∉ Set.range (splitCell (v := v) (X := insert t X)) := by
  rintro ⟨⟨s, a⟩, hs⟩
  have hap : K.vertex (K.mate (t, P 2)).1 (K.mate (t, P 2)).2 ≠ v := fun he =>
    h.oldSide.2.2.2.1 (K.vertex_injective _ (h.oldSide.2.2.1.trans he.symm))
  rcases s with u | q
  · simp [splitCell, sharedCell] at hs
    rcases K.eq_or_eq_mate (x := (t, P 2)) (y := (u, a)) hs.1 with h' | h'
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      simp only at h1 h2
      subst h1 h2
      exact absurd ((h.vertex_eq_iff 2).1 (hs.2 (.inl rfl))) (by decide)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      simp only at h1 h2
      subst h1 h2
      exact hap (hs.2 (.inr h.mate_mem))
  · simp only [splitCell, sharedCell] at hs
    split_ifs at hs with h1
    · simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at hs
      rcases K.eq_or_eq_mate (x := (t, P 2)) (y := (q.1.1, q.1.2.1)) hs with h' | h'
      · exact q.2.2.2.2 (h' ▸ mem_insert_of_mem h.mate_mem)
      · exact q.2.2.2.2 (by rw [h', K.mate_mate]; exact mem_insert_self t X)
    · simp at hs

/-- The tetrahedra before the step. -/
def oldTet : h.Kept ⊕ Fin 2 → K.SplitTet v X :=
  Sum.elim Subtype.val ![.inl t, .inr h.oldSide]

/-- The tetrahedra after the step. -/
def newTet : h.Kept ⊕ Fin 3 → K.SplitTet v (insert t X) :=
  Sum.elim h.keptTet
    ![.inr (h.newSide 3 (.inr rfl)), .inr (h.newSide 1 (.inl rfl)), .inl t]

/-- The two tetrahedra before the step. -/
theorem oldTet_inr :
    h.oldTet (.inr 0) = .inl t ∧ h.oldTet (.inr 1) = .inr h.oldSide :=
  ⟨rfl, rfl⟩

/-- The three tetrahedra after the step. -/
theorem newTet_inr :
    h.newTet (.inr 0) = .inr (h.newSide 3 (.inr rfl)) ∧
      h.newTet (.inr 1) = .inr (h.newSide 1 (.inl rfl)) ∧ h.newTet (.inr 2) = .inl t :=
  ⟨rfl, rfl, rfl⟩

/-- The tetrahedra before the step are matched. -/
theorem bijective_oldTet : Function.Bijective h.oldTet := by
  constructor
  · rintro (⟨s, hs⟩ | j) (⟨s', hs'⟩ | j') he
    · simp only [oldTet, Sum.elim_inl] at he; simp [he]
    · fin_cases j' <;> simp [oldTet] at he
      exacts [absurd he hs.1, absurd he hs.2]
    · fin_cases j <;> simp [oldTet] at he
      exacts [absurd he.symm hs'.1, absurd he.symm hs'.2]
    · fin_cases j <;> fin_cases j' <;> first | rfl | simp [oldTet] at he
  · intro s
    by_cases h0 : s = .inl t
    · exact ⟨.inr 0, h0.symm⟩
    by_cases h1 : s = .inr h.oldSide
    · exact ⟨.inr 1, h1.symm⟩
    exact ⟨.inl ⟨s, h0, h1⟩, rfl⟩

/-- The tetrahedra after the step are matched. -/
theorem bijective_newTet : Function.Bijective h.newTet := by
  constructor
  · have hkept : ∀ (s : h.Kept) (j : Fin 3), h.newTet (.inl s) ≠ h.newTet (.inr j) := by
      rintro ⟨u | p, hs⟩ j he
      · fin_cases j <;> simp [newTet, keptTet] at he
        exact hs.1 (by rw [he])
      · fin_cases j <;> simp [newTet, keptTet, newSide] at he <;>
          exact h.notMem (by
            have := p.2.1
            rwa [show p.1.1 = t by rw [he]] at this)
    rintro (⟨u | p, hs⟩ | j) (⟨u' | p', hs'⟩ | j') he
    · simp [newTet, keptTet] at he; simp [he]
    · simp [newTet, keptTet] at he
    · exact absurd he (hkept _ _)
    · simp [newTet, keptTet] at he
    · simp [newTet, keptTet] at he
      simp [Subtype.ext he]
    · exact absurd he (hkept _ _)
    · exact absurd he.symm (hkept _ _)
    · exact absurd he.symm (hkept _ _)
    · fin_cases j <;> fin_cases j' <;> first | rfl | simp [newTet, newSide] at he
  · rintro (u | ⟨⟨u, j, i⟩, hu, hi, hij, hout⟩)
    · by_cases hu : u = t
      · exact ⟨.inr 2, by simp [newTet, hu]⟩
      · exact ⟨.inl ⟨.inl u, by simp [hu], by simp⟩, rfl⟩
    · rcases mem_insert.1 hu with rfl | hu'
      · obtain ⟨k, rfl⟩ := P.surjective j
        obtain ⟨l, rfl⟩ := P.surjective i
        obtain rfl := (h.vertex_eq_iff l).1 hi
        have fin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
        rcases fin4 k with rfl | rfl | rfl | rfl
        · exact absurd rfl hij
        · exact ⟨.inr 1, rfl⟩
        · exact absurd (mem_insert_of_mem h.mate_mem) hout
        · exact ⟨.inr 0, rfl⟩
      · refine ⟨.inl ⟨.inr ⟨(u, j, i), hu', hi, hij, fun hm => hout (mem_insert_of_mem hm)⟩,
          by simp, fun he => ?_⟩, rfl⟩
        have hv := congrArg Subtype.val (Sum.inr_injective he)
        simp only [oldSide, Prod.mk.injEq] at hv
        obtain ⟨hv1, hv2, -⟩ := hv
        refine hout ?_
        rw [hv1, hv2, Prod.mk.eta, K.mate_mate]
        exact mem_insert_self t X

omit h in
/-- The orders after the step by places. -/
theorem newOrder_apply : newOrder P 0 0 = P 0 ∧ newOrder P 0 1 = P 3 ∧ newOrder P 0 2 = P 1 ∧
    newOrder P 0 3 = P 2 ∧ ∀ a, newOrder P 1 a = P a ∧ newOrder P 2 a = P a := by
  refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩ <;> exact congrArg P (by decide)

/-- The edges of the two tetrahedra have their names. -/
theorem splitEdge_oldTet (j : Fin 2) (a b : Fin 4) (hab : a < b) :
    splitEdge (h.oldTet (.inr j)) (oldOrder t P j a) (oldOrder t P j b) =
      spanName t P (oldPoint j a) (oldPoint j b) := by
  have hg : ∀ c d : Fin 4, c ≠ 2 → d ≠ 2 → c ≠ d →
      K.edge (K.mate (t, P 2)).1 (K.gluing (t, P 2) (P c)) (K.gluing (t, P 2) (P d)) =
        K.edge t (P c) (P d) := fun c d hc hd hcd =>
    (K.vertex_gluing (t, P 2) (P d) (P.injective.ne hd)).2 _ (P.injective.ne hc)
      (P.injective.ne hcd)
  have hv := h.vertex_eq_iff
  obtain ⟨fin2, fin3, fin4⟩ := fin_cases_aux
  rcases fin2 j with rfl | rfl <;> rcases fin4 a with rfl | rfl | rfl | rfl <;>
    rcases fin4 b with rfl | rfl | rfl | rfl <;>
    simp [h.oldTet_inr, oldOrder, oldPoint, spanName, corner, splitEdge, oldSide, h.notMem,
      ← K.gluing_apex (t, P 2), Equiv.swap_apply_def, hg, hv] at hab ⊢

/-- The edges of the three tetrahedra have their names. -/
theorem splitEdge_newTet (j : Fin 3) (a b : Fin 4) (hab : a < b) :
    splitEdge (h.newTet (.inr j)) (newOrder P j a) (newOrder P j b) =
      spanName t P (newPoint j a) (newPoint j b) := by
  have hv := h.vertex_eq_iff
  have hrows : newPoint 0 = ![0, 1, 2, 3] ∧ newPoint 1 = ![0, 1, 3, 4] ∧
      newPoint 2 = ![1, 2, 3, 4] := ⟨rfl, rfl, rfl⟩
  obtain ⟨fin2, fin3, fin4⟩ := fin_cases_aux
  rcases fin3 j with rfl | rfl | rfl <;> rcases fin4 a with rfl | rfl | rfl | rfl <;>
    rcases fin4 b with rfl | rfl | rfl | rfl <;>
    simp [h.newTet_inr, newOrder_apply, hrows, spanName, corner, splitEdge, newSide,
      hv] at hab ⊢

/-- An edge of the split along `X` occurs after the step. -/
theorem used_of_used {x : K.SplitEdge}
    (hx : ∃ (s : K.SplitTet v X) (a b : Fin 4), a ≠ b ∧ splitEdge s a b = x) :
    ∃ (s : K.SplitTet v (insert t X)) (a b : Fin 4), a ≠ b ∧ splitEdge s a b = x := by
  obtain ⟨s, a, b, hab, rfl⟩ := hx
  obtain ⟨s | j, rfl⟩ := h.bijective_oldTet.2 s
  · exact ⟨h.keptTet s, a, b, hab, congrFun (congrFun (h.split_keptTet s).2.1 a) b⟩
  obtain ⟨a, rfl⟩ := (oldOrder t P j).surjective a
  obtain ⟨b, rfl⟩ := (oldOrder t P j).surjective b
  wlog hlt : a < b generalizing a b
  · have hne : a ≠ b := fun he => hab (by rw [he])
    rw [splitEdge_symm]
    exact this b a (fun he => hne ((oldOrder t P j).injective he).symm)
      (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  have key : ∀ j : Fin 2, ∀ a b : Fin 4, a < b → ∃ i : Fin 3, ∃ a' b' : Fin 4,
      a' < b' ∧ newPoint i a' = oldPoint j a ∧ newPoint i b' = oldPoint j b := by
    decide
  obtain ⟨i, a', b', h', ha, hb⟩ := key j a b hlt
  exact ⟨_, _, _, (newOrder P i).injective.ne h'.ne, by
    rw [h.splitEdge_newTet i a' b' h', ha, hb, h.splitEdge_oldTet j a b hlt]⟩

/-- The new edge does not occur before the step. -/
theorem axis_notUsed :
    ¬∃ (s : K.SplitTet v X) (a b : Fin 4), a ≠ b ∧
      splitEdge s a b = .inl (K.edge t (P 0) (P 2), true) := by
  rintro ⟨s | p, a, b, hab, he⟩
  · simp [splitEdge] at he
    exact h.edge_ne s he.2.1 a b hab he.1
  · simp only [splitEdge] at he
    split_ifs at he with h1 h2 h3 h4 <;> simp at he
    · exact h.edge_ne _ p.2.1 _ _ (fun hc => h2 hc.symm) he
    · exact h.edge_ne _ p.2.1 _ _ (fun hc => h4 hc.symm) he

/-- An edge after the step occurs before it or is the new one. -/
theorem used_or_eq_axis {x : K.SplitEdge}
    (hx : ∃ (s : K.SplitTet v (insert t X)) (a b : Fin 4), a ≠ b ∧ splitEdge s a b = x) :
    (∃ (s : K.SplitTet v X) (a b : Fin 4), a ≠ b ∧ splitEdge s a b = x) ∨
      x = .inl (K.edge t (P 0) (P 2), true) := by
  obtain ⟨s, a, b, hab, rfl⟩ := hx
  obtain ⟨s | j, rfl⟩ := h.bijective_newTet.2 s
  · exact .inl ⟨s.1, a, b, hab, (congrFun (congrFun (h.split_keptTet s).2.1 a) b).symm⟩
  obtain ⟨a, rfl⟩ := (newOrder P j).surjective a
  obtain ⟨b, rfl⟩ := (newOrder P j).surjective b
  wlog hlt : a < b generalizing a b
  · have hne : a ≠ b := fun he => hab (by rw [he])
    rw [splitEdge_symm]
    exact this b a (fun he => hne ((newOrder P j).injective he).symm)
      (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  rw [h.splitEdge_newTet j a b hlt]
  have key : ∀ j : Fin 3, ∀ a b : Fin 4, a < b →
      (newPoint j a = 1 ∧ newPoint j b = 3) ∨ ∃ i : Fin 2, ∃ a' b' : Fin 4,
        a' < b' ∧ oldPoint i a' = newPoint j a ∧ oldPoint i b' = newPoint j b := by
    decide
  rcases key j a b hlt with ⟨ha, hb⟩ | ⟨i, a', b', h', ha, hb⟩
  · right
    simp [ha, hb, spanName, corner]
  · exact .inl ⟨_, _, _, (oldOrder t P i).injective.ne h'.ne, by
      rw [h.splitEdge_oldTet i a' b' h', ha, hb]⟩

/-- The six outer faces, as sides before the step. -/
def outerSide (j : Fin 2) (k : Fin 3) : K.SplitTet v X × Fin 4 :=
  ![((.inl t : K.SplitTet v X), P (![0, 1, 3] k)),
    (.inr h.oldSide, K.gluing (t, P 2) (P (![0, 1, 3] k)))] j

/-- The outer faces differ from the shared one. -/
theorem splitCell_outerSide_ne (j : Fin 2) (k : Fin 3) :
    splitCell (h.outerSide j k) ≠ (sharedCell t P) := by
  intro he
  have hne : ∀ m : Fin 4, m ≠ 2 → K.faceOf t (P m) ≠ K.faceOf t (P 2) := fun m hm hf => by
    rcases K.eq_or_eq_mate (x := (t, P 2)) (y := (t, P m)) hf with h' | h'
    · exact hm (P.injective (Prod.ext_iff.1 h').2)
    · exact K.mate_fst_ne (t, P 2) (Prod.ext_iff.1 h').1.symm
  obtain ⟨fin2, fin3, -⟩ := fin_cases_aux
  rcases fin2 j with rfl | rfl <;> rcases fin3 k with rfl | rfl | rfl <;>
    simp [outerSide, sharedCell, h.splitCell_oldSide, h.splitCell_old, hne] at he

/-- The kept sides differ from the shared face. -/
theorem splitCell_kept_ne (s : h.Kept) (a : Fin 4) : splitCell (s.1, a) ≠ (sharedCell t P) :=
  fun he => h.sharedCell_notMem ⟨(h.keptTet s, a), ((h.split_keptTet s).2.2 a).trans he⟩

/-- An outer face, as a cell that occurs before the step. -/
def outerCell (j : Fin 2) (k : Fin 3) :
    {c : K.SplitCell // c ∈ Set.range (splitCell (v := v) (X := X)) ∧ c ≠ (sharedCell t P)} :=
  ⟨_, ⟨h.outerSide j k, rfl⟩, h.splitCell_outerSide_ne j k⟩

/-- The faces of the two tetrahedra. -/
theorem splitCell_oldTet (j : Fin 2) (a : Fin 4) :
    splitCell (h.oldTet (.inr j), oldOrder t P j a) =
      (oldFace h.outerCell j a).elim Subtype.val fun _ => (sharedCell t P) := by
  obtain ⟨fin2, fin3, fin4⟩ := fin_cases_aux
  rcases fin2 j with rfl | rfl <;> rcases fin4 a with rfl | rfl | rfl | rfl <;>
    simp [h.oldTet_inr, oldOrder, oldFace, outerCell, outerSide, sharedCell, Equiv.swap_apply_def,
      h.splitCell_oldSide, h.splitCell_old]

/-- The faces of the three tetrahedra. -/
theorem splitCell_newTet (j : Fin 3) (a : Fin 4) :
    splitCell (h.newTet (.inr j), newOrder P j a) =
      (newFace h.outerCell j a).elim Subtype.val (innerCell t P) := by
  have hrows :
      newFace h.outerCell 0 = ![.inr 1, .inl (h.outerCell 0 2), .inr 0, .inl (h.outerCell 1 2)] ∧
      newFace h.outerCell 1 = ![.inr 2, .inl (h.outerCell 0 1), .inl (h.outerCell 1 1), .inr 0] ∧
      newFace h.outerCell 2 = ![.inl (h.outerCell 0 0), .inr 2, .inl (h.outerCell 1 0), .inr 1] :=
    ⟨rfl, rfl, rfl⟩
  obtain ⟨fin2, fin3, fin4⟩ := fin_cases_aux
  rcases fin3 j with rfl | rfl | rfl <;> rcases fin4 a with rfl | rfl | rfl | rfl <;>
    simp [h.newTet_inr, newOrder_apply, hrows, outerCell, outerSide, innerCell,
      h.splitCell_oldSide, h.splitCell_newSide, h.splitCell_old, h.splitCell_new]

/-- A cell that occurs before the step, other than the shared one, occurs after it. -/
theorem range_of_range {c : K.SplitCell} (hc : c ∈ Set.range (splitCell (v := v) (X := X)))
    (hne : c ≠ (sharedCell t P)) : c ∈ Set.range (splitCell (v := v) (X := insert t X)) := by
  obtain ⟨⟨s, a⟩, rfl⟩ := hc
  obtain ⟨s | j, rfl⟩ := h.bijective_oldTet.2 s
  · exact ⟨(h.keptTet s, a), (h.split_keptTet s).2.2 a⟩
  obtain ⟨a, rfl⟩ := (oldOrder t P j).surjective a
  rw [h.splitCell_oldTet] at hne ⊢
  have key : ∀ j : Fin 2, ∀ a : Fin 4, oldFace Prod.mk j a = .inr () ∨
      ∃ i : Fin 3, ∃ b : Fin 4, ∃ y : Fin 2 × Fin 3,
        oldFace Prod.mk j a = .inl y ∧ newFace Prod.mk i b = .inl y := by
    decide
  rw [oldFace_eq_map] at hne ⊢
  rcases key j a with hk | ⟨i, b, y, hk, hk'⟩ <;> rw [hk] at hne ⊢
  · exact absurd rfl hne
  · refine ⟨(h.newTet (.inr i), newOrder P i b), ?_⟩
    rw [h.splitCell_newTet, newFace_eq_map, hk']
    rfl

/-- A cell that occurs after the step is one of the old ones but the shared, or one of the three
new ones. -/
theorem range_cases {c : K.SplitCell}
    (hc : c ∈ Set.range (splitCell (v := v) (X := insert t X))) :
    (c ∈ Set.range (splitCell (v := v) (X := X)) ∧ c ≠ (sharedCell t P)) ∨
      ∃ k, c = (innerCell t P) k := by
  obtain ⟨⟨s, a⟩, rfl⟩ := hc
  obtain ⟨s | j, rfl⟩ := h.bijective_newTet.2 s
  · exact .inl ⟨⟨(s.1, a), ((h.split_keptTet s).2.2 a).symm⟩,
      ((h.split_keptTet s).2.2 a).trans_ne (h.splitCell_kept_ne s a)⟩
  obtain ⟨a, rfl⟩ := (newOrder P j).surjective a
  rw [h.splitCell_newTet]
  rcases newFace h.outerCell j a with y | k
  · exact .inl y.2
  · exact .inr ⟨k, rfl⟩

variable (hX : K.IsSplitSet v X) (hX' : K.IsSplitSet v (insert t X)) (eS : K.Edge)

/-- The faces before the step. -/
def faceEquiv : Outer t P v X ⊕ Unit ≃ (splitData hX eS).complex.Face :=
  Equiv.ofBijective
    (Sum.elim (fun y => ⟨y.1, y.2.1⟩) fun _ => ⟨(sharedCell t P), (.inl t, P 2),
      by simp [splitCell, sharedCell, h.notMem]⟩) <| by
    refine ⟨?_, fun c => ?_⟩
    · rintro (y | u) (y' | u') he
      · simp only [Sum.elim_inl, Subtype.mk.injEq] at he; rw [Subtype.ext he]
      · exact absurd (congrArg Subtype.val he) y.2.2
      · exact absurd (congrArg Subtype.val he).symm y'.2.2
      · rfl
    · by_cases hc : c.1 = (sharedCell t P)
      · exact ⟨.inr (), Subtype.ext hc.symm⟩
      · exact ⟨.inl ⟨c.1, c.2, hc⟩, rfl⟩

/-- The three new faces occur after the step. -/
theorem innerCell_mem (k : Fin 3) :
    (innerCell t P) k ∈ Set.range (splitCell (v := v) (X := insert t X)) := by
  have key : ∀ k : Fin 3, ∃ j : Fin 3, ∃ a : Fin 4, newFace Prod.mk j a = .inr k := by decide
  obtain ⟨j, a, hk⟩ := key k
  refine ⟨(h.newTet (.inr j), newOrder P j a), ?_⟩
  rw [h.splitCell_newTet, newFace_eq_map, hk]
  rfl

/-- The faces after the step. -/
def faceEquiv' : Outer t P v X ⊕ Fin 3 ≃ (splitData hX' eS).complex.Face :=
  Equiv.ofBijective
    (Sum.elim (fun y => ⟨y.1, h.range_of_range y.2.1 y.2.2⟩)
      fun k => ⟨(innerCell t P) k, h.innerCell_mem k⟩) <| by
    refine ⟨?_, fun c => ?_⟩
    · rintro (y | k) (y' | k') he
      · simp only [Sum.elim_inl, Subtype.mk.injEq] at he; rw [Subtype.ext he]
      · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at he
        exact absurd (he ▸ y.2.1) (h.innerCell_notMem k')
      · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at he
        exact absurd (he ▸ y'.2.1) (h.innerCell_notMem k)
      · have he' := congrArg Subtype.val he
        have hne : K.faceOf t (P 3) ≠ K.faceOf t (P 1) := fun hf => by
          rcases K.eq_or_eq_mate (x := (t, P 1)) (y := (t, P 3)) hf with h' | h'
          · exact absurd (P.injective (Prod.ext_iff.1 h').2) (by decide)
          · exact K.mate_fst_ne (t, P 1) (Prod.ext_iff.1 h').1.symm
        fin_cases k <;> fin_cases k' <;> simp [innerCell, hne, hne.symm] at he' ⊢
    · rcases h.range_cases c.2 with hc | ⟨k, hk⟩
      · exact ⟨.inl ⟨c.1, hc⟩, rfl⟩
      · exact ⟨.inr k, Subtype.ext hk.symm⟩

/-- The new edge occurs after the step. -/
theorem axis_used : ∃ (s : K.SplitTet v (insert t X)) (a b : Fin 4), a ≠ b ∧
    splitEdge s a b = .inl (K.edge t (P 0) (P 2), true) :=
  ⟨.inl t, P 0, P 2, P.injective.ne (by decide), by simp [splitEdge, h.vertex_eq]⟩

/-- The edges of the two complexes. -/
def edgeEquiv : (splitData hX eS).complex.Edge ⊕ Unit ≃ (splitData hX' eS).complex.Edge :=
  Equiv.ofBijective
    (Sum.elim (fun x => ⟨x.1, h.used_of_used x.2⟩) fun _ => ⟨_, h.axis_used⟩) <| by
    refine ⟨?_, fun x => ?_⟩
    · rintro (x | u) (x' | u') he
      · simp only [Sum.elim_inl, Subtype.mk.injEq] at he; rw [Subtype.ext he]
      · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at he
        exact absurd (he ▸ x.2) h.axis_notUsed
      · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at he
        exact absurd (he ▸ x'.2) h.axis_notUsed
      · rfl
    · rcases h.used_or_eq_axis x.2 with hx | hx
      · exact ⟨.inl ⟨x.1, hx⟩, rfl⟩
      · exact ⟨.inr (), Subtype.ext hx.symm⟩

/-- The edge between two points of the bipyramid after the step. -/
def stepSpan (p q : Fin 5) : (splitData hX' eS).complex.Edge :=
  if hu : ∃ (s : K.SplitTet v (insert t X)) (a b : Fin 4),
      a ≠ b ∧ splitEdge s a b = spanName t P p q
  then ⟨_, hu⟩ else ⟨_, h.axis_used⟩

/-- **A step across one side is a 2–3 move** from the split along `X` to the split along
`X ∪ {t}`. -/
def twoThree (hS : K.edge t (P 0) (P 2) ≠ eS) :
    (splitData hX eS).complex.TwoThree (splitData hX' eS).complex where
  vertexMap := Function.Embedding.refl _
  edgeMap := h.edgeEquiv hX hX' eS
  OuterFace := Outer t P v X
  fintypeOuterFace :=
    Fintype.ofInjective (fun y => h.faceEquiv hX eS (.inl y))
      ((Equiv.injective _).comp Sum.inl_injective)
  face := h.faceEquiv hX eS
  face' := h.faceEquiv' hX' eS
  Kept := h.Kept
  fintypeKept := Fintype.ofInjective Subtype.val Subtype.val_injective
  tet := Equiv.ofBijective _ h.bijective_oldTet
  tet' := Equiv.ofBijective _ h.bijective_newTet
  vertex_kept s a := congrFun (h.split_keptTet s).1 a
  edge_kept s a b hab := Subtype.ext <| by
    refine Eq.trans ?_ ((congrFun (congrFun (h.split_keptTet s).2.1 a) b).trans ?_)
    · simp only [splitData, dif_neg hab]
      rfl
    · show _ = ((splitData hX eS).edge _ a b).1
      simp only [splitData, dif_neg hab]
      rfl
  face_kept s a := by
    refine ⟨⟨splitCell (s.1, a), ⟨_, rfl⟩, h.splitCell_kept_ne s a⟩, Subtype.ext ?_,
      Subtype.ext ?_⟩
    · exact ((splitData hX eS).faceOf_val s.1 a)
    · exact ((splitData hX' eS).faceOf_val (h.keptTet s) a).trans ((h.split_keptTet s).2.2 a)
  point := (stepPoint t P)
  point_injective := by
    intro p q he
    have key : ∀ p q : Fin 5, p ≠ 1 → q ≠ 1 →
        (![0, 0, 1, 2, 3] : Fin 5 → Fin 4) p = (![0, 0, 1, 2, 3] : Fin 5 → Fin 4) q → p = q := by
      decide
    simp only [stepPoint, corner] at he
    by_cases h1 : p = 1 <;> by_cases h2 : q = 1 <;> simp [h1, h2] at he
    · rw [h1, h2]
    · exact key p q h1 h2 (P.injective (K.vertex_injective t he))
  order := oldOrder t P
  sign_order j := by
    obtain ⟨fin2, -, -⟩ := fin_cases_aux
    rcases fin2 j with rfl | rfl <;>
      simp [oldOrder, Equiv.Perm.sign_mul, K.sign_gluing, h.sign_eq]
  order' := newOrder P
  sign_order' j := by
    obtain ⟨-, fin3, -⟩ := fin_cases_aux
    rcases fin3 j with rfl | rfl | rfl <;>
      simp [newOrder, Equiv.Perm.sign_mul, h.sign_eq]
  vertex_old j a := by
    show splitVertex (h.oldTet (.inr j)) (oldOrder t P j a) = (stepPoint t P) (oldPoint j a)
    obtain ⟨fin2, fin3, fin4⟩ := fin_cases_aux
    rcases fin2 j with rfl | rfl <;> rcases fin4 a with rfl | rfl | rfl | rfl <;>
      simp [h.oldTet_inr, oldOrder, oldPoint, stepPoint, corner, Equiv.swap_apply_def,
        h.splitVertex_old]
  vertex_new j a := by
    show splitVertex (h.newTet (.inr j)) (newOrder P j a) = (stepPoint t P) (newPoint j a)
    have hv := h.vertex_eq_iff
    have hrows : newPoint 0 = ![0, 1, 2, 3] ∧ newPoint 1 = ![0, 1, 3, 4] ∧
        newPoint 2 = ![1, 2, 3, 4] := ⟨rfl, rfl, rfl⟩
    obtain ⟨fin2, fin3, fin4⟩ := fin_cases_aux
    rcases fin3 j with rfl | rfl | rfl <;> rcases fin4 a with rfl | rfl | rfl | rfl <;>
      simp [h.newTet_inr, newOrder_apply, hrows, stepPoint, corner, splitVertex,
        newSide, hv]
  span := h.stepSpan hX' eS
  edge_old j a b hab := by
    have hne := (oldOrder t P j).injective.ne hab.ne
    have hname := h.splitEdge_oldTet j a b hab
    have hu := h.used_of_used ⟨_, _, _, hne, hname⟩
    rw [stepSpan, dif_pos hu]
    refine Subtype.ext (Eq.trans ?_ hname)
    show ((splitData hX eS).edge _ _ _).1 = _
    simp only [splitData, dif_neg hne]
    rfl
  edge_new j a b hab := by
    have hne := (newOrder P j).injective.ne hab.ne
    have hname := h.splitEdge_newTet j a b hab
    rw [stepSpan, dif_pos ⟨_, _, _, hne, hname⟩]
    exact Subtype.ext (by simpa [splitData, hne] using hname)
  span_axis := by
    have hname : spanName t P 1 3 = .inl (K.edge t (P 0) (P 2), true) := by
      simp [spanName, corner]
    rw [stepSpan, dif_pos (hname ▸ h.axis_used)]
    exact Subtype.ext hname
  outer := h.outerCell
  face_old j a := Subtype.ext <| by
    refine ((splitData hX eS).faceOf_val (h.oldTet (.inr j)) (oldOrder t P j a)).trans
      ((h.splitCell_oldTet j a).trans ?_)
    cases oldFace h.outerCell j a <;> rfl
  face_new j a := Subtype.ext <| by
    refine ((splitData hX' eS).faceOf_val (h.newTet (.inr j)) (newOrder P j a)).trans
      ((h.splitCell_newTet j a).trans ?_)
    cases newFace h.outerCell j a <;> rfl
  link_kept _ := Iff.rfl
  axis_notMem := by
    show ¬((.inl (K.edge t (P 0) (P 2), true) : K.SplitEdge) ∈ K.splitLink eS)
    simp [splitLink, hS]

/-- Kept edges keep their names. -/
theorem edgeMap_inl_val (hS : K.edge t (P 0) (P 2) ≠ eS) (x : (splitData hX eS).complex.Edge) :
    ((h.twoThree hX hX' eS hS).edgeMap (.inl x)).1 = x.1 := rfl

/-- The colouring after the step extends the one before. -/
theorem extends_twoThree (hS : K.edge t (P 0) (P 2) ≠ eS) {G : Type*} [AddCommGroup G]
    (Φ : K.Colouring G) (x : G) :
    (h.twoThree hX hX' eS hS).Extends (splitColouring hX eS Φ x)
      (splitColouring hX' eS Φ x) := by
  intro e z hz
  obtain ⟨z', hz'⟩ := Sym2.mem_iff_exists.1 hz
  have he : (splitData hX' eS).complex.ends ((h.twoThree hX hX' eS hS).edgeMap (.inl e)) =
      s(z, z') := hz'
  have hne := TetComplex.ends_ne hz'
  show collapseValue v Φ e.1 z + (if (splitData hX' eS).complex.otherEnd _ z = none then x else 0) -
      (if z = none then x else 0) =
    collapseValue v Φ e.1 z + (if (splitData hX eS).complex.otherEnd e z = none then x else 0) -
      (if z = none then x else 0)
  rw [otherEnd_eq he hne, otherEnd_eq hz' hne]

end IsSideStep

universe w₁ w w'

/-- **A step of the sweep keeps the state sum** when it misses the link edge of the split. -/
theorem IsSideStep.rankedSum_split {G : Type w₁} [AddCommGroup G] {Y : Set G} {k : Type w}
    [Field k] {Λ : Type w'} [DecidableEq Λ] {S : SymbolSystem G Y k Λ} (hS : S.IsRankFree)
    {t : K.Tet} {P : Equiv.Perm (Fin 4)} {eS : K.Edge} (h : K.IsSideStep v X t P)
    (hX : K.IsSplitSet v X) (hX' : K.IsSplitSet v (insert t X)) (hne : K.edge t (P 0) (P 2) ≠ eS)
    {Φ : K.Colouring G} {x : G} (hΦ : Φ.IsAdmissible Y)
    (hΦ' : (Φ.shift (Pi.single v x)).IsAdmissible Y) (hx : x ∉ Y) (hx' : -x ∉ Y)
    (rk rk' : Option K.Vertex ↪ ℕ) :
    (splitData hX eS).complex.rankedSum rk S (splitColouring hX eS Φ x) =
      (splitData hX' eS).complex.rankedSum rk' S (splitColouring hX' eS Φ x) :=
  (h.twoThree hX hX' eS hne).rankedSum_eq hS (h.extends_twoThree hX hX' eS hne Φ x)
    (isAdmissible_splitColouring hX' eS hΦ hΦ' hx hx') rk rk'

end TetComplex

end SpineCalculus

end
