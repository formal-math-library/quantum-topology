/-
The visits of a path of a string.
-/
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.FurtherNotions.BoundaryStrings.StringPath
import Mathlib.Data.List.GetD

/-!
# The visits of a path of a string

A path along which a string is laid comes to a vertex across the middle of an edge, follows a curve
of its family through the hexagons of the vertex and leaves across the middle of another edge, where
it may step sideways. It is the concatenation of these visits. As it runs along no edge twice, it
passes each vertex at most once.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath.visitCount`, `entryPoint`: the visits in their order.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.cons_inner_eq_flatMap`: the path is the concatenation of
  its visits.
* `FurtherNotions.BoundaryStrings.StringPath.eq_of_vert_eq`: no vertex is passed twice.
-/

open CombinatorialMapB LatticeConjectures

universe u

variable {D : Type u} {V E F : Type*}

namespace LatticeConjectures.PlaquetteCurves

variable [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} {Q : Type*}
  (K : PlaquetteCurves Γ Q)

/-- A visit that comes at once to the middle of an edge has length one. -/
theorem visitLength_eq_one {x : Γ.SidePoint K.mid K.corner} (h : (K.next x).2.1 = false) :
    K.visitLength x = 1 :=
  le_antisymm (Nat.sInf_le ⟨Nat.one_pos, h⟩)
    (Nat.sInf_mem (s := {r | 0 < r ∧ (K.next^[r] x).2.1 = false}) ⟨1, Nat.one_pos, h⟩).1

/-- The rest of a visit after a point on a corner. -/
theorem visitLength_eq_succ {x : Γ.SidePoint K.mid K.corner} (h : (K.next x).2.1 = true)
    (hr : ∃ r, 0 < r ∧ (K.next^[r] (K.next x)).2.1 = false) :
    K.visitLength x = K.visitLength (K.next x) + 1 := by
  have h₁ := Nat.sInf_mem (s := {r | 0 < r ∧ (K.next^[r] (K.next x)).2.1 = false}) hr
  refine le_antisymm (Nat.sInf_le ⟨Nat.succ_pos _, h₁.2⟩) ?_
  obtain ⟨r, hr₀, hr₁⟩ := hr
  have h₂ := Nat.sInf_mem (s := {r | 0 < r ∧ (K.next^[r] x).2.1 = false})
    ⟨r + 1, Nat.succ_pos _, hr₁⟩
  change 0 < K.visitLength x ∧ _ at h₂
  obtain ⟨k, hk⟩ : ∃ k, K.visitLength x = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h₂.1).symm⟩
  have h₃ : (K.next^[k] (K.next x)).2.1 = false := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, ← hk]
    exact h₂.2
  rw [hk]
  refine Nat.succ_le_succ (Nat.sInf_le ⟨Nat.pos_of_ne_zero ?_, h₃⟩)
  rintro rfl
  simp [h] at h₃

end LatticeConjectures.PlaquetteCurves

namespace FurtherNotions.BoundaryStrings.StringPath

variable [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} {Q : Type*}
  {K : PlaquetteCurves Γ Q}

/-- The points at which the path enters a hexagon, from `x` on, are those of the visit that starts
at `x` and of the visits that start at the later points on middles of edges. Each of these visits
ends opposite to the start of the next one, but for a step sideways. -/
theorem eq_visitPoints_append : ∀ (l : List (Γ.SidePoint K.mid K.corner))
    (x z : Γ.SidePoint K.mid K.corner), z.2.1 = false →
    ((x :: (l ++ [z])).IsChain fun x y =>
      y = K.next x ∨ ∃ d top i j, K.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩) →
    (∃ r, 0 < r ∧ (K.next^[r] x).2.1 = false) ∧
      x :: l = K.visitPoints x ++ (l.filter fun y => y.2.1 = false).flatMap K.visitPoints ∧
      (x :: ((l.filter fun y => y.2.1 = false) ++ [z])).IsChain fun x y =>
        ∃ d top i j, joinPoint (K.exitPoint x) = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩ := by
  have hmid : ∀ {x y : Γ.SidePoint K.mid K.corner}, y.2.1 = false →
      (y = K.next x ∨ ∃ d top i j, K.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩) →
      K.visitPoints x = [x] ∧ (K.next x).2.1 = false ∧
        ∃ d top i j, joinPoint (K.exitPoint x) = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩ := by
    intro x y hy h
    have h₀ : ∃ d top i j, K.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩ := by
      rcases h with h | h
      · obtain ⟨d, c, top, i⟩ := y
        obtain rfl : c = false := hy
        exact ⟨d, top, i, i, h.symm, rfl⟩
      · exact h
    obtain ⟨d, top, i, j, h₁, h₂⟩ := h₀
    have h₃ : (K.next x).2.1 = false := by rw [h₁]
    have h₄ := K.visitLength_eq_one h₃
    exact ⟨by rw [PlaquetteCurves.visitPoints, h₄]; rfl, h₃, d, top, i, j,
      by rw [PlaquetteCurves.exitPoint, h₄]; exact h₁, h₂⟩
  intro l
  induction l with
  | nil =>
    intro x z hz h
    obtain ⟨h₁, h₂, h₃⟩ := hmid hz (List.isChain_cons_cons.1 h).1
    exact ⟨⟨1, Nat.one_pos, h₂⟩, by simp [h₁], List.isChain_pair.2 h₃⟩
  | cons y l ih =>
    intro x z hz h
    obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.1 h
    obtain ⟨⟨r, hr, hr'⟩, h₃, h₄⟩ := ih y z hz h₂
    cases hy : y.2.1
    · obtain ⟨g₁, g₂, g₃⟩ := hmid hy h₁
      refine ⟨⟨1, Nat.one_pos, g₂⟩, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by simp [hy]), g₁, List.flatMap_cons, ← h₃]
        rfl
      · rw [List.filter_cons_of_pos (by simp [hy])]
        exact List.isChain_cons_cons.2 ⟨g₃, h₄⟩
    · obtain rfl : y = K.next x := by
        rcases h₁ with h₁ | ⟨d, top, i, j, -, rfl⟩
        · exact h₁
        · simp at hy
      have h₅ := K.visitLength_eq_succ hy ⟨r, hr, hr'⟩
      obtain ⟨k, hk⟩ : ∃ k, K.visitLength (K.next x) = k + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.sInf_mem
          (s := {r | 0 < r ∧ (K.next^[r] (K.next x)).2.1 = false}) ⟨r, hr, hr'⟩).1).symm⟩
      refine ⟨⟨r + 1, Nat.succ_pos _, hr'⟩, ?_, ?_⟩
      · rw [List.filter_cons_of_neg (by simp [hy]), h₃,
          show K.visitPoints x = x :: K.visitPoints (K.next x) by
            rw [PlaquetteCurves.visitPoints, h₅]
            rfl]
        rfl
      · rw [List.filter_cons_of_neg (by simp [hy])]
        have h₆ : K.exitPoint x = K.exitPoint (K.next x) := by
          rw [PlaquetteCurves.exitPoint, PlaquetteCurves.exitPoint, h₅, hk]
          rfl
        obtain ⟨a, l', hl'⟩ : ∃ a l', (l.filter fun y => y.2.1 = false) ++ [z] = a :: l' :=
          List.exists_cons_of_ne_nil (by simp)
        rw [hl'] at h₄ ⊢
        rw [List.isChain_cons_cons] at h₄ ⊢
        rwa [h₆]

variable (C : StringPath K)

/-- The points at which the visits of the path start, in order. -/
def entries : List (Γ.SidePoint K.mid K.corner) :=
  (C.start :: C.inner).filter fun x => x.2.1 = false

/-- The number of vertices that the path passes. -/
def visitCount : ℕ :=
  C.entries.length

/-- The point at which visit number `i` of the path starts, counted from zero; the end of the path
after the last one. -/
def entryPoint (i : ℕ) : Γ.SidePoint K.mid K.corner :=
  C.entries.getD i C.stop

/-- The first visit starts at the start. -/
theorem entries_eq_cons : C.entries = C.start :: C.inner.filter fun x => x.2.1 = false :=
  List.filter_cons_of_pos (by simp [C.ends_mid.1])

/-- A path has a visit. -/
theorem visitCount_pos : 0 < C.visitCount := by
  rw [visitCount, entries_eq_cons]
  exact Nat.succ_pos _

/-- The first visit starts at the start. -/
theorem entryPoint_zero : C.entryPoint 0 = C.start := by
  rw [entryPoint, entries_eq_cons]
  rfl

/-- After its last visit the path is at its end. -/
theorem entryPoint_visitCount : C.entryPoint C.visitCount = C.stop :=
  List.getD_eq_default _ _ le_rfl

/-- The entries in terms of the list of all of them. -/
theorem entryPoint_of_lt {i : ℕ} (hi : i < C.visitCount) : C.entryPoint i = C.entries[i] :=
  List.getD_eq_getElem _ _ hi

/-- Entry points are points of the path. -/
theorem entryPoint_mem {i : ℕ} (hi : i < C.visitCount) : C.entryPoint i ∈ C.start :: C.inner := by
  rw [C.entryPoint_of_lt hi]
  exact (List.mem_filter.1 (List.getElem_mem hi)).1

/-- Entry points are on middles of edges. -/
theorem entryPoint_side (i : ℕ) : (C.entryPoint i).2.1 = false := by
  by_cases hi : i < C.visitCount
  · rw [C.entryPoint_of_lt hi]
    simpa using (List.mem_filter.1 (List.getElem_mem hi)).2
  · rw [entryPoint, List.getD_eq_default _ _ (not_lt.1 hi)]
    exact C.ends_mid.2

/-- A path is the concatenation of its visits. -/
theorem cons_inner_eq_flatMap : C.start :: C.inner = C.entries.flatMap K.visitPoints := by
  rw [entries_eq_cons]
  exact (eq_visitPoints_append C.inner C.start C.stop C.ends_mid.2 C.isChain).2.1

/-- The next visit starts opposite to the end of a visit, but for a step sideways. -/
theorem exists_joinPoint_exitPoint_eq {i : ℕ} (hi : i < C.visitCount) : ∃ d top j k,
    joinPoint (K.exitPoint (C.entryPoint i)) = ⟨d, false, top, j⟩ ∧
      C.entryPoint (i + 1) = ⟨d, false, top, k⟩ := by
  have h := (eq_visitPoints_append C.inner C.start C.stop C.ends_mid.2 C.isChain).2.2
  rw [← List.cons_append, ← entries_eq_cons] at h
  have hl : i + 1 < (C.entries ++ [C.stop]).length := by
    rw [List.length_append]
    exact Nat.succ_lt_succ hi
  have h₁ := List.isChain_iff_getElem.1 h i hl
  have h₂ : (C.entries ++ [C.stop])[i] = C.entryPoint i := by
    rw [List.getElem_append_left hi, C.entryPoint_of_lt hi]
  have h₃ : (C.entries ++ [C.stop])[i + 1] = C.entryPoint (i + 1) := by
    rcases Nat.lt_or_ge (i + 1) C.visitCount with h' | h'
    · rw [List.getElem_append_left h', C.entryPoint_of_lt h']
    · obtain h'' : i + 1 = C.visitCount := le_antisymm hi h'
      rw [List.getElem_append_right h', List.getElem_singleton, h'', entryPoint_visitCount]
  rw [h₂, h₃] at h₁
  exact h₁

/-- The next visit starts at the other end of the edge at which a visit ends. -/
theorem entryPoint_succ_dart {i : ℕ} (hi : i < C.visitCount) :
    (C.entryPoint (i + 1)).1 = Γ.flip (K.exitPoint (C.entryPoint i)).1 := by
  obtain ⟨d, top, j, k, h₁, h₂⟩ := C.exists_joinPoint_exitPoint_eq hi
  rw [← joinPoint_dart_of_mid (K.exitPoint_side (C.entryPoint_side i)), h₁, h₂]

/-- The edges along which the path runs are distinct, but for the first and the last one of a closed
path. -/
theorem eq_zero_of_edge_eq {i j : ℕ} (hij : i < j) (hj : j ≤ C.visitCount)
    (h : Γ.edge (C.entryPoint i).1 = Γ.edge (C.entryPoint j).1) :
    i = 0 ∧ j = C.visitCount ∧ C.stop = C.start := by
  have key : ∀ k l, k < l → l < C.visitCount →
      Γ.edge (C.entryPoint k).1 ≠ Γ.edge (C.entryPoint l).1 := by
    intro k l hkl hl
    have h₁ := C.entryPoint_side k
    have h₂ := C.entryPoint_side l
    rw [C.entryPoint_of_lt (hkl.trans hl)] at h₁ ⊢
    rw [C.entryPoint_of_lt hl] at h₂ ⊢
    have h₃ : C.entries.Pairwise _ := C.once.filter _
    exact List.pairwise_iff_getElem.1 h₃ k l (hkl.trans hl) hl hkl h₁ h₂
  rcases Nat.lt_or_ge j C.visitCount with h' | h'
  · exact absurd h (key i j hij h')
  · obtain rfl : j = C.visitCount := le_antisymm hj h'
    rw [entryPoint_visitCount] at h
    rcases C.closed_or_open with h₁ | h₁
    · refine ⟨by_contra fun h₀ => ?_, rfl, h₁⟩
      rw [h₁, ← C.entryPoint_zero] at h
      exact key 0 i (Nat.pos_of_ne_zero h₀) hij h.symm
    · exact absurd h ((h₁ _ (C.entryPoint_mem hij)).1 (C.entryPoint_side i))

/-- The darts of the entries are distinct. -/
theorem eq_of_entryPoint_dart_eq {i j : ℕ} (hi : i < C.visitCount) (hj : j < C.visitCount)
    (h : (C.entryPoint i).1 = (C.entryPoint j).1) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd (C.eq_zero_of_edge_eq h' hj.le (congrArg Γ.edge h)).2.1 hj.ne
  · exact h'
  · exact absurd (C.eq_zero_of_edge_eq h' hi.le (congrArg Γ.edge h.symm)).2.1 hi.ne

/-- No visit ends at the dart at which a visit starts. -/
theorem exitPoint_dart_ne {i j : ℕ} (hi : i < C.visitCount) (hj : j < C.visitCount) :
    (K.exitPoint (C.entryPoint i)).1 ≠ (C.entryPoint j).1 := by
  intro h
  have h₁ := C.entryPoint_succ_dart hi
  rw [h] at h₁
  have h₂ : Γ.edge (C.entryPoint (i + 1)).1 = Γ.edge (C.entryPoint j).1 := by
    rw [h₁, Γ.edge_flip_apply]
  rcases lt_trichotomy (i + 1) j with h' | h' | h'
  · exact absurd (C.eq_zero_of_edge_eq h' hj.le h₂).1 (Nat.succ_ne_zero i)
  · rw [h'] at h₁
    exact Γ.flip_ne _ h₁.symm
  · obtain ⟨rfl, h₃, h₄⟩ := C.eq_zero_of_edge_eq h' hi h₂.symm
    rw [h₃, entryPoint_visitCount, h₄, entryPoint_zero] at h₁
    exact Γ.flip_ne _ h₁.symm

/-- The darts at which the visits end are distinct. -/
theorem eq_of_exitPoint_dart_eq {i j : ℕ} (hi : i < C.visitCount) (hj : j < C.visitCount)
    (h : (K.exitPoint (C.entryPoint i)).1 = (K.exitPoint (C.entryPoint j)).1) : i = j := by
  have h₁ := C.entryPoint_succ_dart hi
  rw [h, ← C.entryPoint_succ_dart hj] at h₁
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd (C.eq_zero_of_edge_eq (Nat.succ_lt_succ h') hj (congrArg Γ.edge h₁)).1
      (Nat.succ_ne_zero i)
  · exact h'
  · exact absurd (C.eq_zero_of_edge_eq (Nat.succ_lt_succ h') hi (congrArg Γ.edge h₁.symm)).1
      (Nat.succ_ne_zero j)

/-- The path passes no vertex twice. -/
theorem eq_of_vert_eq {i j : ℕ} (hi : i < C.visitCount) (hj : j < C.visitCount)
    (h : Γ.vert (C.entryPoint i).1 = Γ.vert (C.entryPoint j).1) : i = j := by
  by_contra hij
  have h₁ : (K.exitPoint (C.entryPoint i)).1 ≠ (C.entryPoint i).1 := C.exitPoint_dart_ne hi hi
  have h₂ : (C.entryPoint j).1 ≠ (C.entryPoint i).1 := fun h' =>
    hij (C.eq_of_entryPoint_dart_eq hj hi h').symm
  have h₃ : (K.exitPoint (C.entryPoint j)).1 ≠ (C.entryPoint i).1 := C.exitPoint_dart_ne hj hi
  have h₄ : (C.entryPoint j).1 ≠ (K.exitPoint (C.entryPoint i)).1 :=
    (C.exitPoint_dart_ne hi hj).symm
  have h₅ : (K.exitPoint (C.entryPoint j)).1 ≠ (K.exitPoint (C.entryPoint i)).1 := fun h' =>
    hij (C.eq_of_exitPoint_dart_eq hj hi h').symm
  have h₆ : (K.exitPoint (C.entryPoint j)).1 ≠ (C.entryPoint j).1 := C.exitPoint_dart_ne hj hj
  have v₁ := K.trivalent.eq_or_eq_or_eq_of_vert_eq (K.vert_exitPoint (C.entryPoint_side i))
  have v₂ := K.trivalent.eq_or_eq_or_eq_of_vert_eq h.symm
  have v₃ := K.trivalent.eq_or_eq_or_eq_of_vert_eq
    ((K.vert_exitPoint (C.entryPoint_side j)).trans h.symm)
  rcases v₁ with v₁ | v₁ | v₁ <;> rcases v₂ with v₂ | v₂ | v₂ <;> rcases v₃ with v₃ | v₃ | v₃ <;>
    simp_all

/-- A dart on an edge of the path is one at which a visit starts or ends, or it is behind the start
or ahead of the end of an open path. -/
theorem exists_dart_eq {k : ℕ} (hk : k ≤ C.visitCount) {d : D}
    (h : Γ.edge (C.entryPoint k).1 = Γ.edge d) :
    (∃ i < C.visitCount, d = (C.entryPoint i).1 ∨ d = (K.exitPoint (C.entryPoint i)).1) ∨
      C.stop ≠ C.start ∧ (d = C.stop.1 ∨ d = Γ.flip C.start.1) := by
  rcases (Γ.edge_eq_iff _ _).1 h with h | h
  · rcases hk.lt_or_eq with hk | rfl
    · exact Or.inl ⟨k, hk, Or.inl h⟩
    · rw [entryPoint_visitCount] at h
      by_cases hC : C.stop = C.start
      · exact Or.inl ⟨0, C.visitCount_pos, Or.inl (by rw [h, hC, entryPoint_zero])⟩
      · exact Or.inr ⟨hC, Or.inl h⟩
  · have key : ∀ i < C.visitCount, (C.entryPoint k).1 = (C.entryPoint (i + 1)).1 →
        d = (K.exitPoint (C.entryPoint i)).1 := fun i hi h' => by
      rw [h, h', C.entryPoint_succ_dart hi, Γ.flip_flip]
    cases k with
    | succ k => exact Or.inl ⟨k, hk, Or.inr (key k hk rfl)⟩
    | zero =>
      by_cases hC : C.stop = C.start
      · obtain ⟨i, hi⟩ : ∃ i, C.visitCount = i + 1 :=
          ⟨_, (Nat.succ_pred_eq_of_pos C.visitCount_pos).symm⟩
        exact Or.inl ⟨i, by omega, Or.inr (key i (by omega)
          (by rw [← hi, entryPoint_visitCount, hC, entryPoint_zero]))⟩
      · rw [entryPoint_zero] at h
        exact Or.inr ⟨hC, Or.inr h⟩

/-- The vertices of the path are those of its visits. -/
theorem mem_vertices_iff {D : Type u} [Fintype D] [DecidableEq D] [DecidableEq V]
    {Γ : CombinatorialMapB D V E F} {K : PlaquetteCurves Γ Q} (C : StringPath K) {v : V} :
    v ∈ C.vertices ↔ ∃ i < C.visitCount, Γ.vert (C.entryPoint i).1 = v := by
  rw [vertices, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [cons_inner_eq_flatMap] at hx
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    exact ⟨i, hi, by rw [C.entryPoint_of_lt hi, K.vert_of_mem_visitPoints hxy]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, C.entryPoint_mem hi, rfl⟩

end FurtherNotions.BoundaryStrings.StringPath
