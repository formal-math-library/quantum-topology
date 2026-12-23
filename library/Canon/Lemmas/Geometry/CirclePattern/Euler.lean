/-
Counting triangles on a triangulated sphere.
-/
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# The Euler characteristic of a set of vertices of a triangulated sphere

For a set `M` of vertices of a triangulation, twice the Euler characteristic of the subcomplex
spanned by `M` is `2 * M.card` less the number of triangles with at least two vertices in `M`
(`twoChi`), because twice the number of its edges is three times its triangles plus the triangles
with exactly two vertices in `M`. On a sphere the numbers of a set and of its complement add up to
`4`, and a connected proper set has at most `2`: its triangles collapse from free edges onto a
connected graph.

## Main results

* `CirclePattern.IsSphereTriangulation.twoChi_add_compl`: the sum over a set and its complement.
* `CirclePattern.IsSphereTriangulation.twoChi_le_two`: the bound for connected sets.
* `CirclePattern.IsSphereTriangulation.even_card_one_at`: at a vertex outside `M` an even number
  of triangles has exactly one vertex in `M`.
-/

open Finset

namespace CirclePattern

variable {V : Type*} [DecidableEq V]

/-- The three vertices of a triangle. -/
def vertices (t : V × V × V) : Finset V := {t.1, t.2.1, t.2.2}

/-- The three edges of a triangle. -/
def sides (t : V × V × V) : Finset (Sym2 V) := {s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.1, t.2.2)}

/-- The edges of a family of triangles. -/
def edgeSet (T : Finset (V × V × V)) : Finset (Sym2 V) := T.biUnion sides

/-- The number of vertices of the triangle `t` in `M`. -/
def numIn (M : Finset V) (t : V × V × V) : ℕ := #{v ∈ vertices t | v ∈ M}

/-- The triangles with exactly `k` vertices in `M`. -/
def withNumIn (T : Finset (V × V × V)) (M : Finset V) (k : ℕ) : Finset (V × V × V) :=
  {t ∈ T | numIn M t = k}

/-- Twice the Euler characteristic of the subcomplex spanned by `M`. -/
def twoChi (T : Finset (V × V × V)) (M : Finset V) : ℤ :=
  2 * M.card - #{t ∈ T | 2 ≤ numIn M t}

/-- A combinatorial triangulation of the sphere: the vertices of each triangle are distinct, each
edge lies on two triangles, the triangles are connected across edges, every vertex is used and
there are `2 * card V - 4` triangles, which is Euler's formula. -/
structure IsSphereTriangulation [Fintype V] (T : Finset (V × V × V)) : Prop where
  distinct : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  card_side : ∀ t ∈ T, ∀ e ∈ sides t, #{s ∈ T | e ∈ sides s} = 2
  eq_of_closed : ∀ S ⊆ T, S.Nonempty →
    (∀ t ∈ S, ∀ s ∈ T, ∀ e ∈ sides t, e ∈ sides s → s ∈ S) → S = T
  exists_mem : ∀ v, ∃ t ∈ T, v ∈ vertices t
  euler : T.card + 4 = 2 * Fintype.card V

/-- `M` is connected by the edges `E`: a non-empty part closed under the edges is the whole. -/
def IsConnectedBy (E : Finset (Sym2 V)) (M : Finset V) : Prop :=
  ∀ C ⊆ M, C.Nonempty → (∀ u ∈ C, ∀ v ∈ M, s(u, v) ∈ E → v ∈ C) → C = M

/-- A side of a triangle belongs to two of its vertices. -/
theorem mem_vertices_of_mem_sides {t : V × V × V} {u v : V} (h : s(u, v) ∈ sides t) :
    u ∈ vertices t ∧ v ∈ vertices t := by
  simp only [sides, mem_insert, mem_singleton, Sym2.eq_iff] at h
  simp only [vertices, mem_insert, mem_singleton]
  tauto

/-- Two vertices of a triangle span a side. -/
theorem mem_sides_of_mem_vertices {t : V × V × V} {u v : V} (hu : u ∈ vertices t)
    (hv : v ∈ vertices t) (h : u ≠ v) : s(u, v) ∈ sides t := by
  simp only [vertices, mem_insert, mem_singleton] at hu hv
  simp only [sides, mem_insert, mem_singleton, Sym2.eq_iff]
  grind

/-- A connected set has at most one vertex more than edges. -/
theorem IsConnectedBy.card_le {E : Finset (Sym2 V)} {M : Finset V} (h : IsConnectedBy E M) :
    M.card ≤ E.card + 1 := by
  suffices ∀ n, n < M.card → ∃ C ⊆ M, C.card = n + 1 ∧ n ≤ #(E ∩ C.sym2) by
    rcases Nat.eq_zero_or_pos M.card with h0 | h0
    · omega
    · obtain ⟨C, -, -, hC⟩ := this (M.card - 1) (by omega)
      have := card_le_card (inter_subset_left : E ∩ C.sym2 ⊆ E)
      omega
  intro n hn
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := card_pos.1 hn
    exact ⟨{x}, by simpa using hx, rfl, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨C, hCM, hC, hE⟩ := ih (by omega)
    obtain ⟨u, hu, v, hv, huv, hvC⟩ : ∃ u ∈ C, ∃ v ∈ M, s(u, v) ∈ E ∧ v ∉ C := by
      by_contra hno
      push Not at hno
      have := h C hCM (card_pos.1 (by omega)) fun u hu v hv he => hno u hu v hv he
      rw [this] at hC
      omega
    refine ⟨insert v C, insert_subset hv hCM, by rw [card_insert_of_notMem hvC, hC], ?_⟩
    have hnot : s(u, v) ∉ E ∩ C.sym2 := by simp [hvC]
    refine le_trans ?_ (card_le_card (s := insert (s(u, v)) (E ∩ C.sym2)) ?_)
    · rw [card_insert_of_notMem hnot]
      omega
    · refine insert_subset (by simp [huv, hu]) ?_
      exact inter_subset_inter_left (sym2_mono (subset_insert _ _))

namespace IsSphereTriangulation

variable [Fintype V] {T : Finset (V × V × V)} (h : IsSphereTriangulation T)
include h

/-- Every edge lies on exactly two triangles, so sums over triangles count edges twice. -/
theorem sum_card_sides_inter {X : Finset (Sym2 V)} (hX : X ⊆ edgeSet T) :
    ∑ t ∈ T, #(sides t ∩ X) = 2 * X.card := by
  calc ∑ t ∈ T, #(sides t ∩ X)
      = ∑ t ∈ T, ∑ e ∈ X, if e ∈ sides t then 1 else 0 := sum_congr rfl fun t _ => by
        rw [sum_boole, Nat.cast_id, inter_comm, ← filter_mem_eq_inter]
    _ = ∑ e ∈ X, #{s ∈ T | e ∈ sides s} := by
        rw [sum_comm]; simp only [sum_boole, Nat.cast_id]
    _ = ∑ e ∈ X, 2 := sum_congr rfl fun e he => by
        obtain ⟨t, ht, het⟩ := mem_biUnion.1 (hX he)
        exact h.card_side t ht e het
    _ = 2 * X.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Two triangles on one edge exhaust it. -/
theorem eq_or_eq {t s r : V × V × V} (ht : t ∈ T) (hs : s ∈ T) (hr : r ∈ T) (hts : t ≠ s)
    {e : Sym2 V} (het : e ∈ sides t) (hes : e ∈ sides s) (her : e ∈ sides r) :
    r = t ∨ r = s := by
  by_contra hne
  push Not at hne
  have hsub : ({t, s, r} : Finset _) ⊆ {x ∈ T | e ∈ sides x} := by
    simp [insert_subset_iff, *]
  have h3 : #({t, s, r} : Finset _) = 3 :=
    card_eq_three.2 ⟨t, s, r, hts, hne.1.symm, hne.2.symm, rfl⟩
  have := card_le_card hsub
  rw [h3, h.card_side t ht e het] at this
  omega

/-- The counts in a set and in its complement fill each triangle. -/
theorem numIn_add_compl {M : Finset V} {t : V × V × V} (ht : t ∈ T) :
    numIn M t + numIn Mᶜ t = 3 := by
  obtain ⟨h1, h2, h3⟩ := h.distinct t ht
  simp only [numIn, mem_compl]
  rw [card_filter_add_card_filter_not]
  exact card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩

/-- Euler's formula in the form used: the numbers of a set and of its complement add up to 4. -/
theorem twoChi_add_compl (M : Finset V) : twoChi T M + twoChi T Mᶜ = 4 := by
  have hsplit : #{t ∈ T | 2 ≤ numIn M t} + #{t ∈ T | 2 ≤ numIn Mᶜ t} = T.card := by
    rw [← card_filter_add_card_filter_not (s := T) (fun t => 2 ≤ numIn M t)]
    congr 2
    refine filter_congr fun t ht => ?_
    have := h.numIn_add_compl (M := M) ht
    omega
  have hV := card_add_card_compl M
  have := h.euler
  simp only [twoChi]
  omega

/-- A triangle with two or more vertices in `M` has two or three. -/
theorem card_filter_two_le (M : Finset V) :
    #{t ∈ T | 2 ≤ numIn M t} = #(withNumIn T M 2) + #(withNumIn T M 3) := by
  rw [withNumIn, withNumIn, ← card_union_of_disjoint (by simp only [disjoint_filter]; omega),
    ← filter_or]
  refine congrArg card (filter_congr fun t ht => ?_)
  have := h.numIn_add_compl (M := M) ht
  omega

/-- Twice the edges of `M`: three times its triangles and those with two vertices in it. -/
theorem sum_sides_inter_sym2 (M : Finset V) :
    2 * #(edgeSet T ∩ M.sym2) = 3 * #(withNumIn T M 3) + #(withNumIn T M 2) := by
  rw [← h.sum_card_sides_inter inter_subset_left]
  calc ∑ t ∈ T, #(sides t ∩ (edgeSet T ∩ M.sym2))
      = ∑ t ∈ T, (3 * (if numIn M t = 3 then 1 else 0) + if numIn M t = 2 then 1 else 0) := by
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨h1, h2, h3⟩ := h.distinct t ht
        have hsub : sides t ⊆ edgeSet T := fun e he => mem_biUnion.2 ⟨t, ht, he⟩
        rw [← inter_assoc, inter_eq_left.2 hsub, ← filter_mem_eq_inter]
        simp only [numIn, vertices, sides]
        have e1 : s(t.1, t.2.1) ≠ s(t.2.1, t.2.2) := by rw [Ne, Sym2.eq_iff]; grind
        have e2 : s(t.1, t.2.1) ≠ s(t.1, t.2.2) := by rw [Ne, Sym2.eq_iff]; grind
        have e3 : s(t.2.1, t.2.2) ≠ s(t.1, t.2.2) := by rw [Ne, Sym2.eq_iff]; grind
        by_cases a : t.1 ∈ M <;> by_cases b : t.2.1 ∈ M <;> by_cases c : t.2.2 ∈ M <;>
          simp [filter_insert, filter_singleton, a, b, c, h1, h2, h3, e1, e2, e3]
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum]
        simp only [withNumIn, sum_boole, Nat.cast_id]

/-- Triangles collapse from free edges: a connected graph with the sides of `S` has at least
`M.card + S.card - 1` edges. -/
theorem card_add_card_le {M : Finset V} (S : Finset (V × V × V)) (hST : S ⊆ T) (hS : S ≠ T)
    {E : Finset (Sym2 V)} (hSE : ∀ t ∈ S, sides t ⊆ E) (hSM : ∀ t ∈ S, vertices t ⊆ M)
    (hE : IsConnectedBy E M) : M.card + S.card ≤ E.card + 1 := by
  induction S using Finset.strongInduction generalizing E with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hE.card_le
  obtain ⟨t, ht, s, hs, e, het, hes, hsS⟩ : ∃ t ∈ S, ∃ s ∈ T, ∃ e ∈ sides t,
      e ∈ sides s ∧ s ∉ S := by
    by_contra hno
    push Not at hno
    exact hS (h.eq_of_closed S hST hne fun t ht s hs e he hes => hno t ht s hs e he hes)
  have key := ih (S.erase t) (erase_ssubset ht) ((erase_subset _ _).trans hST)
    (fun heq => notMem_erase t S (heq ▸ hST ht))
    (E := E.erase e) (fun r hr f hf => ?_) (fun r hr => hSM r (mem_of_mem_erase hr)) ?_
  · have := card_erase_add_one ht
    have := card_erase_add_one (hSE t ht het)
    omega
  · obtain ⟨hrt, hrS⟩ := mem_erase.1 hr
    refine mem_erase.2 ⟨?_, hSE r hrS hf⟩
    rintro rfl
    rcases h.eq_or_eq (hST ht) hs (hST hrS) (ne_of_mem_of_not_mem ht hsS) het hes hf with rfl | rfl
    · exact hrt rfl
    · exact hsS hrS
  · intro C hC hCne hclosed
    refine hE C hC hCne fun u hu v hv huv => ?_
    by_cases hne' : s(u, v) = e
    swap; · exact hclosed u hu v hv (mem_erase.2 ⟨hne', huv⟩)
    subst hne'
    obtain ⟨hut, hvt⟩ := mem_vertices_of_mem_sides het
    obtain ⟨h1, h2, h3⟩ := h.distinct t (hST ht)
    rcases eq_or_ne u v with rfl | huv'
    · exact hu
    obtain ⟨w, hwt, hwu, hwv⟩ : ∃ w ∈ vertices t, w ≠ u ∧ w ≠ v := by
      have h3' : #(vertices t) = 3 := card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
      obtain ⟨w, hw, hw'⟩ := exists_mem_notMem_of_card_lt_card
        (s := ({u, v} : Finset V)) (t := vertices t) (by rw [h3', card_pair huv']; omega)
      exact ⟨w, hw, by simpa using hw'⟩
    have hw : w ∈ C := hclosed u hu w (hSM t ht hwt) (mem_erase.2
      ⟨by rw [Ne, Sym2.eq_iff]; grind, hSE t ht (mem_sides_of_mem_vertices hut hwt hwu.symm)⟩)
    exact hclosed w hw v hv (mem_erase.2
      ⟨by rw [Ne, Sym2.eq_iff]; grind, hSE t ht (mem_sides_of_mem_vertices hwt hvt hwv)⟩)

/-- A connected proper set has Euler characteristic at most one. -/
theorem twoChi_le_two {M : Finset V} (hM : M ≠ univ)
    (hconn : IsConnectedBy (edgeSet T) M) : twoChi T M ≤ 2 := by
  have hS : withNumIn T M 3 ≠ T := fun heq => hM <| eq_univ_of_forall fun v => by
    obtain ⟨t, ht, hv⟩ := h.exists_mem v
    have h3 : numIn M t = 3 := (mem_filter.1 (heq.symm ▸ ht : t ∈ withNumIn T M 3)).2
    have := h.numIn_add_compl (M := M) ht
    by_contra hvM
    have : numIn Mᶜ t ≠ 0 := (card_pos.2 ⟨v, by simp [hv, hvM]⟩).ne'
    omega
  have hmem : ∀ t ∈ withNumIn T M 3, vertices t ⊆ M := fun t ht v hv => by
    obtain ⟨htT, h3⟩ := mem_filter.1 ht
    have := h.numIn_add_compl (M := M) htT
    by_contra hvM
    have : numIn Mᶜ t ≠ 0 := (card_pos.2 ⟨v, by simp [hv, hvM]⟩).ne'
    omega
  have key := h.card_add_card_le (M := M) (E := edgeSet T ∩ M.sym2) (withNumIn T M 3)
    (filter_subset _ _) hS ?_ hmem ?_
  · have h2 := h.sum_sides_inter_sym2 M
    simp only [twoChi, h.card_filter_two_le]
    omega
  · intro t ht e he
    refine mem_inter.2 ⟨mem_biUnion.2 ⟨t, (mem_filter.1 ht).1, he⟩, ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv⟩ := mem_vertices_of_mem_sides he
      exact mk_mem_sym2_iff.2 ⟨hmem t ht hu, hmem t ht hv⟩
  · exact fun C hC hne hcl => hconn C hC hne fun u hu v hv he =>
      hcl u hu v hv (mem_inter.2 ⟨he, mk_mem_sym2_iff.2 ⟨hC hu, hv⟩⟩)

/-- At a vertex outside `M` an even number of triangles has exactly one vertex in `M`. -/
theorem even_card_one_at {M : Finset V} {a : V} (ha : a ∉ M) :
    Even #{t ∈ withNumIn T M 1 | a ∈ vertices t} := by
  let X : Finset (Sym2 V) := edgeSet T ∩ M.image fun m => s(a, m)
  have htot := h.sum_card_sides_inter (X := X) inter_subset_left
  have hX : ∀ x y, s(x, y) ∈ M.image (fun m => s(a, m)) ↔ x = a ∧ y ∈ M ∨ y = a ∧ x ∈ M := by
    intro x y
    simp only [mem_image, Sym2.eq_iff]
    grind
  have hstep : ∀ t ∈ T, #(sides t ∩ X) = (if numIn M t = 1 ∧ a ∈ vertices t then 1 else 0) +
      2 * (if numIn M t = 2 ∧ a ∈ vertices t then 1 else 0) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := h.distinct t ht
    have hsub : sides t ⊆ edgeSet T := fun e he => mem_biUnion.2 ⟨t, ht, he⟩
    rw [← inter_assoc, inter_eq_left.2 hsub, ← filter_mem_eq_inter]
    have e1 : s(t.1, t.2.1) ≠ s(t.2.1, t.2.2) := by rw [Ne, Sym2.eq_iff]; grind
    have e2 : s(t.1, t.2.1) ≠ s(t.1, t.2.2) := by rw [Ne, Sym2.eq_iff]; grind
    have e3 : s(t.2.1, t.2.2) ≠ s(t.1, t.2.2) := by rw [Ne, Sym2.eq_iff]; grind
    simp only [sides, numIn, vertices, filter_insert, filter_singleton, hX, mem_insert,
      mem_singleton]
    by_cases x : t.1 = a
    · subst x
      have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm
      by_cases q : t.2.1 ∈ M <;> by_cases r : t.2.2 ∈ M <;> simp [*]
    by_cases y : t.2.1 = a
    · subst y
      have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm
      by_cases q : t.1 ∈ M <;> by_cases r : t.2.2 ∈ M <;> simp [*]
    by_cases z : t.2.2 = a
    · subst z
      have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm
      by_cases q : t.1 ∈ M <;> by_cases r : t.2.1 ∈ M <;> simp [*]
    simp [x, y, z, Ne.symm x, Ne.symm y, Ne.symm z]
  rw [sum_congr rfl hstep, sum_add_distrib, ← mul_sum] at htot
  simp only [sum_boole, Nat.cast_id] at htot
  have he : {t ∈ withNumIn T M 1 | a ∈ vertices t} = {t ∈ T | numIn M t = 1 ∧ a ∈ vertices t} :=
    filter_filter _ _ _
  rw [he, even_iff_two_dvd]
  omega

end IsSphereTriangulation

end CirclePattern
