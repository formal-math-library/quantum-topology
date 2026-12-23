/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Labels
import Canon.SimplicialComplex.SingularManifold

/-!
# The pieces of the faces of a skeleton

A face of the skeleton of a plexus is dual to an edge of the triangulation.  The strips cut it into
pieces, the faces of the plexus, which lie around the edge in a circle.

## Main definitions

* `FurtherTheory.GraphHQFT.StateSumPresentation.edge`: the edge to which a face is dual.

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.eq_of_edge_eq`: a function of the faces that changes
  at no more than one triangle is constant at an edge.
* `FurtherTheory.GraphHQFT.StateSumPresentation.natCard_edge`: the number of pieces.
* `FurtherTheory.GraphHQFT.StateSumPresentation.bijective_edge`: without strips the faces correspond
  to the edges.
-/

open Set

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.StateSumPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : StateSumPresentation P)

/-- The edge to which a face of the plexus is dual. -/
def edge : Q.Face → Q.T.Simplex 1 :=
  Quot.lift (fun p => p.1.1.face p.2) fun _ _ h => h.1

/-- The strips cut the triangle. -/
def IsCut (t : Q.T.Simplex 2) : Prop :=
  t ∈ range Q.near ∪ range Q.far

variable {Q}

/-- The tetrahedron on a side of a triangle. -/
def owner (a : Q.Side) : Q.T.Simplex 3 :=
  (existsUnique_side_eq a).choose.1

theorem owner_side (s : Q.T.Simplex 3) (i : Fin 4) : owner (Q.side s i) = s :=
  congrArg Prod.fst ((existsUnique_side_eq (Q.side s i)).choose_spec.2 (s, i) rfl).symm

theorem exists_side_owner (a : Q.Side) : ∃ i, Q.side (owner a) i = a :=
  ⟨_, (existsUnique_side_eq a).choose_spec.1⟩

theorem subset_owner (a : Q.Side) : a.1.1 ⊆ (owner a).1 := by
  obtain ⟨i, hi⟩ := exists_side_owner a
  rw [← congrArg Prod.fst hi]
  exact Finset.erase_subset _ _

/-- The two sides of a triangle belong to different tetrahedra. -/
theorem owner_ne (t : Q.T.Simplex 2) : owner (t, false) ≠ owner (t, true) := fun h => by
  obtain ⟨i, hi⟩ := exists_side_owner (t, false)
  obtain ⟨j, hj⟩ := exists_side_owner (t, true)
  rw [h] at hi
  obtain rfl := (owner (t, true)).face_injective ((congrArg Prod.fst hi).trans
    (congrArg Prod.fst hj).symm)
  exact Bool.false_ne_true (congrArg Prod.snd (hi.symm.trans hj))

/-- The sense in which one goes around an edge of a triangle, away from one of its sides. -/
def turn (a : Q.Side × Fin 3) : ℤˣ :=
  (-1) ^ (a.2 : ℕ) * if a.1.2 then -1 else 1

theorem turn_not (t : Q.T.Simplex 2) (o : Bool) (j : Fin 3) :
    turn ((t, !o), j) = -turn ((t, o), j) := by
  cases o <;> simp [turn]

/-- Away from two triangles of a tetrahedron one goes around their common edge in opposite
senses. -/
theorem turn_side (s : Q.T.Simplex 3) {i l : Fin 4} {j m : Fin 3} (hne : i ≠ l)
    (h : (s.face i).face j = (s.face l).face m) :
    turn (Q.side s i, j) = -turn (Q.side s l, m) := by
  have hv (n : Fin 2) : i.succAbove (j.succAbove n) = l.succAbove (m.succAbove n) :=
    s.vertex.injective (by
      rw [← TriangulationB.Simplex.face_vertex, ← TriangulationB.Simplex.face_vertex,
        ← TriangulationB.Simplex.face_vertex, ← TriangulationB.Simplex.face_vertex]
      exact congrArg (fun e : Q.T.Simplex 1 => e.vertex n) h)
  have key : ∀ (i l : Fin 4) (j m : Fin 3), i ≠ l →
      (∀ n : Fin 2, i.succAbove (j.succAbove n) = l.succAbove (m.succAbove n)) →
        ((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) : ℤˣ) = -((-1) ^ (l : ℕ) * (-1) ^ (m : ℕ)) := by decide
  have hs (i : Fin 4) (j : Fin 3) :
      turn (Q.side s i, j) = (-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) * Q.sign s := by
    rw [mul_right_comm, turn, side]
    rcases Int.units_eq_one_or ((-1) ^ (i : ℕ) * Q.sign s) with h | h <;> simp [h]
  rw [hs, hs, key i l j m hne hv, neg_mul]

theorem turn_eq_neg {a b : Q.Side × Fin 3} (h : a.1.1.face a.2 = b.1.1.face b.2)
    (h' : owner a.1 = owner b.1) (hne : a.1.1 ≠ b.1.1) : turn a = -turn b := by
  obtain ⟨a, j⟩ := a
  obtain ⟨b, m⟩ := b
  obtain ⟨i, hi⟩ := exists_side_owner a
  obtain ⟨l, hl⟩ := exists_side_owner b
  dsimp only at h h' hne
  rw [h'] at hi
  clear h'
  generalize owner b = s at hi hl
  subst hi hl
  exact turn_side s (fun e => hne (congrArg s.face e)) h

/-- Sides of one tetrahedron at one edge are on one face. -/
theorem mk_eq_mk_of_owner {a b : Q.Side × Fin 3} (h : a.1.1.face a.2 = b.1.1.face b.2)
    (h' : owner a.1 = owner b.1) : (Quot.mk _ a : Q.Face) = Quot.mk _ b := by
  obtain ⟨i, hi⟩ := exists_side_owner a.1
  obtain ⟨j, hj⟩ := exists_side_owner b.1
  exact Quot.sound ⟨h, .inr ⟨owner a.1, ⟨i, hi⟩, ⟨j, h' ▸ hj⟩⟩⟩

variable {e : Q.T.Simplex 1}

/-- On a circle every point is sent back to the last point of a non-empty set. -/
theorem exists_retraction {n : ℕ} [NeZero n] {K : Set (ZMod n)} (hK : K.Nonempty) :
    ∃ f : ZMod n → ZMod n, (∀ i, f i ∈ K) ∧ (∀ i ∈ K, f i = i) ∧ (∀ i ∉ K, f (i - 1) = f i) ∧
      ∀ {β : Type} (h : ZMod n → β), (∀ i ∉ K, h (i - 1) = h i) → ∀ i, h (f i) = h i := by
  classical
  obtain ⟨k, hk⟩ := hK
  have H : ∀ i : ZMod n, ∃ m : ℕ, i - m ∈ K := fun i =>
    ⟨(i - k).val, by rwa [ZMod.natCast_zmod_val, sub_sub_cancel]⟩
  refine ⟨fun i => i - (Nat.find (H i) : ℕ), fun i => Nat.find_spec (H i), fun i hi => ?_,
    fun i hi => ?_, fun {β} h hh i => ?_⟩
  · change i - _ = i
    rw [(Nat.find_eq_zero (H i)).2 (by simpa using hi), Nat.cast_zero, sub_zero]
  · have hs : ∀ m : ℕ, i - ((m + 1 : ℕ) : ZMod n) = i - 1 - m := fun m => by push_cast; ring
    have : Nat.find (H i) = Nat.find (H (i - 1)) + 1 := by
      rw [Nat.find_eq_iff, hs]
      refine ⟨Nat.find_spec (H (i - 1)), fun m hm => ?_⟩
      cases m with
      | zero => simpa using hi
      | succ m =>
        rw [hs]
        exact Nat.find_min (H (i - 1)) (by omega)
    change i - 1 - _ = i - _
    rw [this, hs]
  · have key : ∀ m : ℕ, m ≤ Nat.find (H i) → h (i - m) = h i := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        rw [← ih (by omega), ← hh (i - m) (Nat.find_min (H i) (by omega))]
        push_cast
        rw [sub_sub]
    exact key _ le_rfl

/-- **The triangles and the tetrahedra at an edge** lie around it in a circle. -/
theorem exists_around (hL : (Q.T.complex.toPreAbstractSimplicialComplex.link e.1).IsCircle) :
    ∃ (n : ℕ) (tri : ZMod n → Q.T.Simplex 2) (tet : ZMod n → Q.T.Simplex 3), 2 < n ∧
      Function.Injective tri ∧ Function.Injective tet ∧ (∀ t, t ∈ range tri ↔ e.1 ⊆ t.1) ∧
      (∀ s, s ∈ range tet ↔ e.1 ⊆ s.1) ∧ ∀ i k, (tri i).1 ⊆ (tet k).1 → i = k ∨ i = k + 1 := by
  obtain ⟨n, c, hn, hc, hL⟩ := hL
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hne : ∀ i : ZMod n, i ≠ i + 1 := fun i h => one_ne_zero (α := ZMod n) (by simpa using h.symm)
  have hv : ∀ i, ({c i} : Finset _) ∈
      (Q.T.complex.toPreAbstractSimplicialComplex.link e.1).faces := fun i => hL ▸ ⟨i, .inl rfl⟩
  have he : ∀ i, ({c i, c (i + 1)} : Finset _) ∈
      (Q.T.complex.toPreAbstractSimplicialComplex.link e.1).faces := fun i => hL ▸ ⟨i, .inr rfl⟩
  have hce : ∀ i, c i ∉ e.1 := fun i => Finset.disjoint_singleton_left.1 (hv i).2.1
  let tri (i : ZMod n) : Q.T.Simplex 2 := ⟨{c i} ∪ e.1, (hv i).2.2, by
    rw [Finset.card_union_of_disjoint (hv i).2.1, Finset.card_singleton, e.2.2]⟩
  let tet (i : ZMod n) : Q.T.Simplex 3 := ⟨{c i, c (i + 1)} ∪ e.1, (he i).2.2, by
    rw [Finset.card_union_of_disjoint (he i).2.1, Finset.card_pair (hc.ne (hne i)), e.2.2]⟩
  have htri : ∀ i, c i ∈ (tri i).1 := fun i => by simp [tri]
  have htri' : ∀ {i k}, c i ∈ (tri k).1 → i = k := fun {i k} h => hc (by simpa [tri, hce] using h)
  have htet : ∀ i, c i ∈ (tet i).1 ∧ c (i + 1) ∈ (tet i).1 := fun i => by simp [tet]
  have htet' : ∀ {i k}, c i ∈ (tet k).1 → i = k ∨ i = k + 1 := fun {i k} h => by
    simpa [tet, hce, hc.eq_iff] using h
  refine ⟨n, tri, tet, hn, fun i j h => htri' (h ▸ htri i), fun i j h => ?_, fun t => ?_,
    fun s => ?_, fun i k h => htet' (h (htri i))⟩
  · rcases htet' (h ▸ (htet i).1) with rfl | rfl
    · rfl
    · rcases htet' (h ▸ (htet _).2) with h | h
      · have h2 : ((2 : ℕ) : ZMod n) = 0 := by
          rw [add_assoc, one_add_one_eq_two] at h
          simpa using h
        exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)) (by omega)
      · exact absurd h.symm (hne _)
  · refine ⟨?_, fun h => ?_⟩
    · rintro ⟨i, rfl⟩
      exact Finset.subset_union_right
    · have hd : t.1 \ e.1 ∈ (Q.T.complex.toPreAbstractSimplicialComplex.link e.1).faces :=
        ⟨by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset h, t.2.2, e.2.2]
          norm_num, Finset.sdiff_disjoint, by rw [Finset.sdiff_union_of_subset h]; exact t.2.1⟩
      have hcard : (t.1 \ e.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset h, t.2.2, e.2.2]
      rw [hL] at hd
      obtain ⟨i, hi | hi⟩ := hd
      · exact ⟨i, Subtype.ext ((congrArg (· ∪ e.1) hi.symm).trans
          (Finset.sdiff_union_of_subset h))⟩
      · rw [hi, Finset.card_pair (hc.ne (hne i))] at hcard
        omega
  · refine ⟨?_, fun h => ?_⟩
    · rintro ⟨i, rfl⟩
      exact Finset.subset_union_right
    · have hd : s.1 \ e.1 ∈ (Q.T.complex.toPreAbstractSimplicialComplex.link e.1).faces :=
        ⟨by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset h, s.2.2, e.2.2]
          norm_num, Finset.sdiff_disjoint, by rw [Finset.sdiff_union_of_subset h]; exact s.2.1⟩
      have hcard : (s.1 \ e.1).card = 2 := by
        rw [Finset.card_sdiff_of_subset h, s.2.2, e.2.2]
      rw [hL] at hd
      obtain ⟨i, hi | hi⟩ := hd
      · rw [hi, Finset.card_singleton] at hcard
        omega
      · exact ⟨i, Subtype.ext ((congrArg (· ∪ e.1) hi.symm).trans
          (Finset.sdiff_union_of_subset h))⟩

/-- The sides of the triangles at an edge from which one goes around it in one sense belong to the
next tetrahedra. -/
theorem exists_turn {n : ℕ} [NeZero n] {tri : ZMod n → Q.T.Simplex 2} {tet : ZMod n → Q.T.Simplex 3}
    (hinj : Function.Injective tri) (htri : ∀ t, t ∈ range tri ↔ e.1 ⊆ t.1)
    (htet : ∀ s, s ∈ range tet ↔ e.1 ⊆ s.1) (hn : 1 < n)
    (h : ∀ i k, (tri i).1 ⊆ (tet k).1 → i = k ∨ i = k + 1) :
    ∃ d : ℤˣ, ∀ i j o, (tri i).face j = e → turn ((tri i, o), j) = d →
      owner (tri i, !o) = tet (i - 1) ∧ owner (tri i, o) = tet i := by
  have : Fact (1 < n) := ⟨hn⟩
  have howner : ∀ i, ∃ o, owner (tri i, !o) = tet (i - 1) ∧ owner (tri i, o) = tet i := fun i => by
    have h : ∀ o, owner (tri i, o) = tet i ∨ owner (tri i, o) = tet (i - 1) := fun o => by
      obtain ⟨k, hk⟩ := (htet _).2 (((htri _).1 ⟨i, rfl⟩).trans (subset_owner (tri i, o)))
      rcases h i k (hk ▸ subset_owner (tri i, o)) with rfl | rfl
      · exact .inl hk.symm
      · exact .inr (by rw [add_sub_cancel_right, hk])
    have hne := owner_ne (tri i)
    rcases h false with h₀ | h₀ <;> rcases h true with h₁ | h₁
    · exact absurd (h₀.trans h₁.symm) hne
    · exact ⟨false, h₁, h₀⟩
    · exact ⟨true, h₀, h₁⟩
    · exact absurd (h₀.trans h₁.symm) hne
  choose o ho ho' using howner
  choose J hJ using fun i => TriangulationB.Simplex.exists_face_eq ((htri (tri i)).1 ⟨i, rfl⟩)
  have hs i : turn ((tri (i + 1), o (i + 1)), J (i + 1)) = turn ((tri i, o i), J i) := by
    have h₁ : owner (tri i, o i) = owner (tri (i + 1), !o (i + 1)) := by
      rw [ho', ho, add_sub_cancel_right]
    have h₂ : tri i ≠ tri (i + 1) := fun h =>
      one_ne_zero (α := ZMod n) (by simpa using (hinj h).symm)
    rw [turn_eq_neg (a := ((tri i, o i), J i)) (b := ((tri (i + 1), !o (i + 1)), J (i + 1)))
      ((hJ i).trans (hJ (i + 1)).symm) h₁ h₂, turn_not, neg_neg]
  have key : ∀ m : ℕ, turn ((tri m, o m), J m) = turn ((tri 0, o 0), J 0) := fun m => by
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih => rw [Nat.cast_succ, hs, ih]
  refine ⟨turn ((tri 0, o 0), J 0), fun i j b hj hb => ?_⟩
  obtain rfl : j = J i := (tri i).face_injective (hj.trans (hJ i).symm)
  have hi := key i.val
  rw [ZMod.natCast_zmod_val] at hi
  obtain rfl | rfl : b = o i ∨ b = !o i := by cases b <;> cases o i <;> simp
  · exact ⟨ho i, ho' i⟩
  · rw [turn_not, ← hi] at hb
    exact (units_ne_neg_self _ hb.symm).elim

/-- A triangle at an edge has a side from which one goes around the edge in a given sense. -/
theorem exists_turn_eq (t : Q.T.Simplex 2) (j : Fin 3) (d : ℤˣ) : ∃ o, turn ((t, o), j) = d := by
  rcases Int.units_eq_one_or (turn ((t, true), j)) with h | h <;>
    rcases Int.units_eq_one_or d with h' | h'
  · exact ⟨true, h.trans h'.symm⟩
  · exact ⟨false, by rw [← Bool.not_true, turn_not, h, h']⟩
  · exact ⟨false, by rw [← Bool.not_true, turn_not, h, h', neg_neg]⟩
  · exact ⟨true, h.trans h'.symm⟩

theorem exists_circle (hL : (Q.T.complex.toPreAbstractSimplicialComplex.link e.1).IsCircle) :
    ∃ (n : ℕ) (tri : ZMod n → Q.T.Simplex 2) (piece : ZMod n → Q.Face), n ≠ 0 ∧
      Function.Injective tri ∧ (∀ t, t ∈ range tri ↔ e.1 ⊆ t.1) ∧ range piece = Q.edge ⁻¹' {e} ∧
      (∃ d, ∀ i j o, (tri i).face j = e → turn ((tri i, o), j) = d →
        piece (i - 1) = Quot.mk _ ((tri i, !o), j) ∧ piece i = Quot.mk _ ((tri i, o), j)) ∧
      ∀ (f : ZMod n → ZMod n), (∀ i, ¬Q.IsCut (tri i) → f (i - 1) = f i) →
        ∃ g : Q.Face → ZMod n, ∀ i, g (piece i) = f i := by
  obtain ⟨n, tri, tet, hn, hinj, hinj', hrange, hrange', hsub⟩ := exists_around hL
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d, hd⟩ := exists_turn hinj hrange hrange' (by omega) hsub
  have hpiece : ∀ i, ∃ a : Q.Side × Fin 3, a.1.1.face a.2 = e ∧ owner a.1 = tet i := fun i => by
    obtain ⟨j, hj⟩ := TriangulationB.Simplex.exists_face_eq ((hrange _).1 ⟨i, rfl⟩)
    obtain ⟨o, ho⟩ := exists_turn_eq (tri i) j d
    exact ⟨((tri i, o), j), hj, (hd i j o hj ho).2⟩
  choose a ha ha' using hpiece
  refine ⟨n, tri, fun i => Quot.mk _ (a i), NeZero.ne n, hinj, hrange, ?_,
    ⟨d, fun i j o hj ho => ?_⟩, fun f hf => ?_⟩
  · ext r
    refine ⟨?_, fun hr => ?_⟩
    · rintro ⟨i, rfl⟩
      exact ha i
    · obtain ⟨b, rfl⟩ := Quot.exists_rep r
      obtain ⟨i, hi⟩ := (hrange' (owner b.1)).2 (by
        rw [← show b.1.1.face b.2 = e from hr]
        exact (Finset.erase_subset _ _).trans (subset_owner b.1))
      exact ⟨i, mk_eq_mk_of_owner ((ha i).trans hr.symm) ((ha' i).trans hi)⟩
  · obtain ⟨h₁, h₂⟩ := hd i j o hj ho
    exact ⟨mk_eq_mk_of_owner ((ha _).trans hj.symm) ((ha' _).trans h₁.symm),
      mk_eq_mk_of_owner ((ha _).trans hj.symm) ((ha' _).trans h₂.symm)⟩
  · classical
    let g (b : Q.Side × Fin 3) : ZMod n :=
      if b.1.1.face b.2 = e then f (Function.invFun tet (owner b.1)) else 0
    have hg : ∀ i, Function.invFun tet (tet i) = i := Function.leftInverse_invFun hinj'
    have hf' : ∀ i j, (tri i).face j = e → ¬Q.IsCut (tri i) →
        ∀ o, f (Function.invFun tet (owner (tri i, o))) = f i :=
      fun i j hj hi o => by
        obtain ⟨o', ho⟩ := exists_turn_eq (tri i) j d
        obtain ⟨h, h'⟩ := hd i j o' hj ho
        obtain rfl | rfl : o = o' ∨ o = !o' := by cases o <;> cases o' <;> simp
        · rw [h', hg]
        · rw [h, hg, hf i hi]
    refine ⟨Quot.lift g fun b b' h => ?_, fun i => ?_⟩
    · refine ite_congr (by rw [h.1]) (fun hb => ?_) fun _ => rfl
      obtain ⟨ht, hc⟩ | ⟨s, ⟨k, hk⟩, l, hl⟩ := h.2
      · obtain ⟨⟨t, o⟩, j⟩ := b
        obtain ⟨⟨t', o'⟩, j'⟩ := b'
        obtain rfl : t = t' := ht
        have hb : t.face j' = e := hb
        obtain ⟨i, rfl⟩ := (hrange t).2 (by
          rw [← hb]
          exact Finset.erase_subset _ _)
        exact (hf' i j' hb hc o).trans (hf' i j' hb hc o').symm
      · rw [← hk, ← hl, owner_side, owner_side]
    · change g (a i) = _
      rw [show g (a i) = _ from if_pos (ha i), ha', hg]

variable (hL : (Q.T.complex.toPreAbstractSimplicialComplex.link e.1).IsCircle)

include hL

/-- A function of the faces that changes at no more than one triangle is constant at an edge. -/
theorem eq_of_edge_eq {β : Type*} {f : Q.Face → β}
    (hf : {t : Q.T.Simplex 2 | ∃ j, t.face j = e ∧
      f (Quot.mk _ ((t, true), j)) ≠ f (Quot.mk _ ((t, false), j))}.Subsingleton)
    {r r' : Q.Face} (hr : Q.edge r = e) (hr' : Q.edge r' = e) : f r = f r' := by
  obtain ⟨n, tri, piece, hn, hinj, htri, hpiece, ⟨d, hd⟩, -⟩ := exists_circle hL
  have : NeZero n := ⟨hn⟩
  have h : ∀ i, f (piece (i - 1)) ≠ f (piece i) → tri i ∈ {t : Q.T.Simplex 2 | ∃ j, t.face j = e ∧
      f (Quot.mk _ ((t, true), j)) ≠ f (Quot.mk _ ((t, false), j))} := fun i hi => by
    obtain ⟨j, hj⟩ := TriangulationB.Simplex.exists_face_eq ((htri _).1 ⟨i, rfl⟩)
    obtain ⟨o, ho⟩ := exists_turn_eq (tri i) j d
    obtain ⟨ho, ho'⟩ := hd i j o hj ho
    rw [ho, ho'] at hi
    cases o
    exacts [⟨j, hj, hi⟩, ⟨j, hj, hi.symm⟩]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i ≠ i₀, f (piece (i - 1)) = f (piece i) := by
    by_contra! H
    obtain ⟨i, -, hi⟩ := H 0
    obtain ⟨i', hne, hi'⟩ := H i
    exact hne (hinj (hf (h i' hi') (h i hi)))
  have h' : ∀ m : ℕ, m < n → f (piece (i₀ + m)) = f (piece i₀) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [← ih (by omega), ← hi₀ (i₀ + (m + 1 : ℕ)) fun h => ?_]
      · push_cast
        rw [← add_assoc, add_sub_cancel_right]
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).1
          (add_eq_left.1 h))) (by omega)
  have key : ∀ i, f (piece i) = f (piece i₀) := fun i => by
    rw [← h' _ (ZMod.val_lt (i - i₀)), ZMod.natCast_zmod_val, add_sub_cancel]
  obtain ⟨i, rfl⟩ := hpiece.ge hr
  obtain ⟨i', rfl⟩ := hpiece.ge hr'
  exact (key i).trans (key i').symm

/-- **Between two switches**: if no others are at the edge, the sides from which one goes around it
towards the other one are on one face. -/
theorem mk_eq_mk_of_turn {t t' : Q.T.Simplex 2} {j j' : Fin 3} {o o' : Bool} (hne : t ≠ t')
    (hj : t.face j = e) (hj' : t'.face j' = e) (h : ∀ u, Q.IsCut u → e.1 ⊆ u.1 → u = t ∨ u = t')
    (ho : turn ((t, o), j) = -turn ((t', o'), j')) :
    (Quot.mk _ ((t, o), j) : Q.Face) = Quot.mk _ ((t', o'), j') := by
  obtain ⟨n, tri, piece, hn, hinj, htri, -, ⟨d, hd⟩, -⟩ := exists_circle hL
  have : NeZero n := ⟨hn⟩
  have key : ∀ (i i' : ZMod n) (j j' o o'), tri i ≠ tri i' → (tri i).face j = e →
      (tri i').face j' = e → (∀ u, Q.IsCut u → e.1 ⊆ u.1 → u = tri i ∨ u = tri i') →
      turn ((tri i, o), j) = d → turn ((tri i', o'), j') = -d →
        (Quot.mk _ ((tri i, o), j) : Q.Face) = Quot.mk _ ((tri i', o'), j') := by
    intro i i' j j' o o' hne hj hj' h ho ho'
    have h₁ := (hd i j o hj ho).2
    have h₂ := (hd i' j' (!o') hj' (by rw [turn_not, ho', neg_neg])).1
    rw [Bool.not_not] at h₂
    rw [← h₁, ← h₂]
    have hv : 0 < (i' - i).val := by
      rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]
      exact fun h => hne (congrArg tri h.symm)
    have hs : ∀ m : ℕ, m < (i' - i).val → piece (i + m) = piece i := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        rw [← ih (by omega)]
        have hz : ∀ l : ℕ, 0 < l → l < n → (l : ZMod n) ≠ 0 := fun l hl hl' e =>
          absurd (Nat.le_of_dvd hl ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)
        have hlt := ZMod.val_lt (i' - i)
        have hi : ¬Q.IsCut (tri (i + (m + 1 : ℕ))) := fun hs => by
          rcases h _ hs ((htri _).1 ⟨_, rfl⟩) with h | h
          · exact hz (m + 1) (by omega) (by omega) (add_eq_left.1 (hinj h))
          · refine hz ((i' - i).val - (m + 1)) (by omega) (by omega) ?_
            rw [Nat.cast_sub hm.le, ZMod.natCast_zmod_val, sub_eq_zero, ← hinj h,
              add_sub_cancel_left]
        obtain ⟨l, hl⟩ := TriangulationB.Simplex.exists_face_eq
          ((htri (tri (i + (m + 1 : ℕ)))).1 ⟨_, rfl⟩)
        obtain ⟨p, hp⟩ := exists_turn_eq (tri (i + (m + 1 : ℕ))) l d
        obtain ⟨h₃, h₄⟩ := hd _ l p hl hp
        have h₅ : i + (m + 1 : ℕ) - 1 = i + m := by push_cast; ring
        rw [← h₅, h₃, h₄]
        exact Quot.sound ⟨rfl, .inl ⟨rfl, hi⟩⟩
    have h₃ := hs ((i' - i).val - 1) (by omega)
    rw [Nat.cast_sub hv, ZMod.natCast_zmod_val, Nat.cast_one] at h₃
    rw [← h₃]
    congr 1
    ring
  obtain ⟨i, rfl⟩ := (htri t).2 (hj ▸ Finset.erase_subset _ _)
  obtain ⟨i', rfl⟩ := (htri t').2 (hj' ▸ Finset.erase_subset _ _)
  rcases Int.units_eq_one_or (turn ((tri i, o), j)) with h₁ | h₁ <;>
    rcases Int.units_eq_one_or d with h₂ | h₂
  · exact key i i' j j' o o' hne hj hj' h (h₁.trans h₂.symm) (by rw [h₂, ← h₁, ho, neg_neg])
  · exact (key i' i j' j o' o hne.symm hj' hj (fun u hu he => (h u hu he).symm)
      (by rw [h₂, ← neg_eq_iff_eq_neg, ← ho, h₁]) (by rw [h₁, h₂, neg_neg])).symm
  · exact (key i' i j' j o' o hne.symm hj' hj (fun u hu he => (h u hu he).symm)
      (by rw [h₂, ← neg_eq_iff_eq_neg.2 h₁, ho, neg_neg]) (by rw [h₁, h₂])).symm
  · exact key i i' j j' o o' hne hj hj' h (h₁.trans h₂.symm) (by rw [h₂, ← h₁, ho, neg_neg])

/-- **The number of pieces** into which the strips cut the face dual to an edge. -/
theorem natCard_edge : Nat.card {r : Q.Face // Q.edge r = e} =
    max 1 (Nat.card {t : Q.T.Simplex 2 // Q.IsCut t ∧ e.1 ⊆ t.1}) := by
  obtain ⟨n, tri, piece, hn, hinj, htri, hpiece, ⟨d, hd⟩, hlift⟩ := exists_circle hL
  have : NeZero n := ⟨hn⟩
  let K : Set (ZMod n) := {i | Q.IsCut (tri i)}
  have hK : ∀ i ∉ K, piece (i - 1) = piece i := fun i hi => by
    obtain ⟨j, hj⟩ := TriangulationB.Simplex.exists_face_eq ((htri _).1 ⟨i, rfl⟩)
    obtain ⟨o, ho⟩ := exists_turn_eq (tri i) j d
    obtain ⟨ho, ho'⟩ := hd i j o hj ho
    rw [ho, ho']
    exact Quot.sound ⟨rfl, .inl ⟨rfl, hi⟩⟩
  have hcard : Nat.card K = Nat.card {t : Q.T.Simplex 2 // Q.IsCut t ∧ e.1 ⊆ t.1} :=
    Nat.card_congr (Equiv.ofBijective (fun i => ⟨tri i, i.2, (htri _).1 ⟨i, rfl⟩⟩)
      ⟨fun i i' h => Subtype.ext (hinj (congrArg Subtype.val h)), fun ⟨t, ht, het⟩ => by
        obtain ⟨i, rfl⟩ := (htri t).2 het
        exact ⟨⟨i, ht⟩, rfl⟩⟩)
  have hmem : ∀ i, Q.edge (piece i) = e := fun i => hpiece.le ⟨i, rfl⟩
  rw [← hcard]
  obtain hK' | hK' := K.eq_empty_or_nonempty
  · have h : ∀ (t : Q.T.Simplex 2) j, t.face j = e → ¬Q.IsCut t := fun t j h ht => by
      obtain ⟨i, rfl⟩ := (htri t).2 (h ▸ Finset.erase_subset _ _)
      exact hK'.le (show i ∈ K from ht)
    have : Subsingleton {r : Q.Face // Q.edge r = e} := ⟨fun r r' => Subtype.ext <|
      eq_of_edge_eq hL (f := id) (fun t ⟨j, hj, ht⟩ =>
        absurd (Quot.sound ⟨rfl, .inl ⟨rfl, h t j hj⟩⟩) ht) r.2 r'.2⟩
    have : Nonempty {r : Q.Face // Q.edge r = e} := ⟨⟨piece 0, hmem 0⟩⟩
    rw [Nat.card_unique, hK', Nat.card_eq_zero.2 (.inl inferInstance)]
    rfl
  · obtain ⟨f, hf, hf', hf'', hh⟩ := exists_retraction hK'
    obtain ⟨g, hg⟩ := hlift f hf''
    have : Nonempty K := hK'.to_subtype
    rw [max_eq_right Nat.card_pos]
    refine (Nat.card_congr (Equiv.ofBijective (fun i : K => ⟨piece i, hmem i⟩)
      ⟨fun i i' h => Subtype.ext ?_, fun r => ?_⟩)).symm
    · rw [← hf' i i.2, ← hf' i' i'.2, ← hg, ← hg]
      exact congrArg (fun r => g r.1) h
    · obtain ⟨i, hi⟩ := hpiece.ge r.2
      exact ⟨⟨f i, hf i⟩, Subtype.ext ((hh piece hK i).trans hi)⟩

/-- Every edge is dual to a face. -/
theorem exists_edge_eq : ∃ r, Q.edge r = e := by
  have h : 0 < Nat.card {r : Q.Face // Q.edge r = e} := by
    rw [natCard_edge hL]
    exact Nat.one_pos.trans_le (le_max_left ..)
  exact (Nat.card_pos_iff.1 h).1.elim fun r => ⟨r, r.2⟩

omit hL

/-- **The faces without strips** correspond to the edges of the triangulation. -/
theorem bijective_edge [IsEmpty P.graph.Leg]
    (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) :
    Function.Bijective Q.edge := by
  refine ⟨fun r r' h => ?_, fun e => exists_edge_eq (hK.2.2.1 e.1 e.2.1 e.2.2)⟩
  refine eq_of_edge_eq (f := id) (hK.2.2.1 (Q.edge r').1 (Q.edge r').2.1 (Q.edge r').2.2)
    (fun t ⟨j, _, ht⟩ => absurd (Quot.sound ⟨rfl, .inl ⟨rfl, ?_⟩⟩) ht) h rfl
  rintro (⟨l, -⟩ | ⟨l, -⟩) <;> exact isEmptyElim l

end FurtherTheory.GraphHQFT.StateSumPresentation
