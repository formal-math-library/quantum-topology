/-
The sheets of the dual spine around the edges of a triangulation.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The sheets of the dual spine

In a tetrahedron the dual spine has a sheet between any two sides.  The sheets around an edge of the
triangulation form a disc: from a sheet, directed from one side to another, one passes through the
second side to the next sheet.  This is a permutation of the directed sheets, conjugated to its
inverse by the reversal of directions, and no sheet is carried to its reverse.

* `Published2.TwistedSpine.Sheet`: the directed sheets.
* `Published2.TwistedSpine.nextSheet`: the permutation of passing to the next sheet.
* `Published2.TwistedSpine.Sheet.not_sameCycle_reverse`: no sheet is carried to its reverse.
* `Published2.TwistedSpine.Sheet.sameCycle_of_edge_eq`: two sheets at one edge are in one cycle,
  after reversal of one of them if necessary.
-/

open Equiv TuraevViro

namespace Published2.TwistedSpine

/-- A permutation that is conjugated to its inverse by an involution without fixed points, and
agrees with this involution nowhere, carries no element to its image under the involution. -/
theorem not_sameCycle_of_conj {α : Type*} {p r : Perm α} (hr : r * r = 1) (hp : r * p * r = p⁻¹)
    (h1 : ∀ x, r x ≠ x) (h2 : ∀ x, p x ≠ r x) (x : α) : ¬p.SameCycle x (r x) := by
  have hi : r⁻¹ = r := inv_eq_of_mul_eq_one_right hr
  have key (n : ℤ) (y : α) : r ((p ^ n) y) = (p ^ (-n)) (r y) := by
    have h := conj_zpow (a := r) (b := p) (i := n)
    rw [hi, hp, inv_zpow, ← zpow_neg] at h
    have : r * p ^ n = p ^ (-n) * r := by rw [h, mul_assoc _ r r, hr, mul_one]
    exact congrArg (fun q : Perm α => q y) this
  rintro ⟨n, hn⟩
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine h1 ((p ^ m) x) ?_
    rw [key, ← hn, ← Perm.mul_apply, ← zpow_add, neg_add_cancel_left]
  · refine h2 ((p ^ m) x) ?_
    rw [key, ← hn]
    show (p * p ^ m) x = (p ^ (-m) * p ^ (2 * m + 1)) x
    rw [← zpow_one_add, ← zpow_add]
    congr 2
    ring

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The directed sheets of the dual spine: a tetrahedron and two different sides of it. -/
abbrev Sheet : Type :=
  {x : T.Tet × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2}

variable {T}

namespace Sheet

/-- The common edge of the two sides of a sheet. -/
def tetEdge (s : Sheet T) : TetEdge :=
  ⟨{s.1.2.1, s.1.2.2}ᶜ, by rw [Finset.card_compl, Finset.card_pair s.2]; rfl⟩

/-- The edge of the triangulation at a sheet. -/
def edge (s : Sheet T) : T.Edge :=
  T.edge s.1.1 s.tetEdge

/-- The sheet beyond the second side of a sheet. -/
def next (s : Sheet T) : Sheet T :=
  ⟨((T.neighbourSide s.1.1 s.1.2.2).1, (T.neighbourSide s.1.1 s.1.2.2).2,
    T.gluingPerm s.1.1 s.1.2.2 s.1.2.1), fun h => s.2 <| by
      rw [← T.gluingPerm_apply_self] at h
      exact ((T.gluingPerm _ _).injective h).symm⟩

end Sheet

variable (T) in
/-- The reversal of the directions of the sheets. -/
def reverseSheet : Perm (Sheet T) :=
  Function.Involutive.toPerm (fun s => ⟨(s.1.1, s.1.2.2, s.1.2.1), s.2.symm⟩) fun _ => rfl

/-- Backwards from the next sheet one returns to the sheet. -/
theorem Sheet.next_reverse_next (s : Sheet T) :
    (reverseSheet T s.next).next = reverseSheet T s := by
  refine Subtype.ext ?_
  show ((T.neighbourSide (T.neighbourSide s.1.1 s.1.2.2).1 (T.neighbourSide s.1.1 s.1.2.2).2).1,
    (T.neighbourSide (T.neighbourSide s.1.1 s.1.2.2).1 (T.neighbourSide s.1.1 s.1.2.2).2).2,
    T.gluingPerm (T.neighbourSide s.1.1 s.1.2.2).1 (T.neighbourSide s.1.1 s.1.2.2).2
      (T.gluingPerm s.1.1 s.1.2.2 s.1.2.1)) = (s.1.1, s.1.2.2, s.1.2.1)
  rw [T.neighbourSide_neighbourSide, T.gluingPerm_neighbourSide, Equiv.symm_apply_apply]

variable (T) in
/-- The permutation of passing to the next sheet around the edge. -/
def nextSheet : Perm (Sheet T) where
  toFun := Sheet.next
  invFun s := reverseSheet T (reverseSheet T s).next
  left_inv s := congrArg (reverseSheet T) s.next_reverse_next
  right_inv s := (reverseSheet T s).next_reverse_next

theorem reverseSheet_mul_self : reverseSheet T * reverseSheet T = 1 :=
  Equiv.ext fun _ => rfl

/-- Reversal conjugates the passage to the next sheet to its inverse. -/
theorem reverseSheet_conj :
    reverseSheet T * nextSheet T * reverseSheet T = (nextSheet T)⁻¹ :=
  eq_inv_of_mul_eq_one_right (Equiv.ext fun x => (nextSheet T).apply_symm_apply x)

namespace Sheet

/-- No directed sheet is carried to its reverse. -/
theorem not_sameCycle_reverse (s : Sheet T) : ¬(nextSheet T).SameCycle s (reverseSheet T s) := by
  refine not_sameCycle_of_conj reverseSheet_mul_self reverseSheet_conj (fun x hx => ?_)
    (fun x hx => ?_) s
  · exact x.2 (congrArg (fun y : Sheet T => y.1.2.2) hx)
  · exact T.neighbourSide_ne x.1.1 x.1.2.2 (congrArg (fun y : Sheet T => (y.1.1, y.1.2.1)) hx)

/-- The reverses of two sheets are in one cycle exactly if the sheets are. -/
theorem sameCycle_reverse_iff {s u : Sheet T} :
    (nextSheet T).SameCycle (reverseSheet T s) (reverseSheet T u) ↔
      (nextSheet T).SameCycle s u := by
  have key (s u : Sheet T) (h : (nextSheet T).SameCycle s u) :
      (nextSheet T).SameCycle (reverseSheet T s) (reverseSheet T u) := by
    have h := h.conj (g := reverseSheet T)
    rwa [inv_eq_of_mul_eq_one_right reverseSheet_mul_self, reverseSheet_conj,
      Perm.sameCycle_inv] at h
  exact ⟨key _ _, key s u⟩

/-- A sheet and its reverse have the same edge. -/
theorem tetEdge_reverse (s : Sheet T) : (reverseSheet T s).tetEdge = s.tetEdge :=
  Subtype.ext (congrArg compl (Finset.pair_comm _ _))

/-- Two sheets with the same edge of one tetrahedron are equal or reverse to each other. -/
theorem eq_or_eq_reverse {s u : Sheet T} (ht : s.1.1 = u.1.1) (he : s.tetEdge = u.tetEdge) :
    u = s ∨ u = reverseSheet T s := by
  have hset : ∀ b d b' d' : Fin 4, ({b, d}ᶜ : Finset (Fin 4)) = {b', d'}ᶜ → b ≠ d →
      b' = b ∧ d' = d ∨ b' = d ∧ d' = b := by decide +kernel
  rcases hset _ _ _ _ (congrArg Subtype.val he) s.2 with h | h
  · exact .inl (Subtype.ext (Prod.ext ht.symm (Prod.ext h.1 h.2)))
  · exact .inr (Subtype.ext (Prod.ext ht.symm (Prod.ext h.1 h.2)))

/-- The sheet on the second side of a face, for one that leaves through the first side. -/
theorem next_of_side {s : Sheet T} {f : T.Face} (h : (s.1.1, s.1.2.2) = T.side (f, false)) :
    s.next.1 = ((T.side (f, true)).1, (T.side (f, true)).2, T.perm f s.1.2.1) := by
  obtain ⟨⟨t, b, d⟩, hbd⟩ := s
  obtain ⟨rfl, rfl⟩ : (T.side (f, false)).1 = t ∧ (T.side (f, false)).2 = d := by simp [← h]
  show ((T.neighbourSide _ _).1, (T.neighbourSide _ _).2, T.gluingPerm _ _ b) = _
  rw [T.neighbourSide_side_false, T.gluingPerm_side_false]

/-- The edge of the next sheet, for a sheet that leaves through the first side of a face. -/
theorem tetEdge_next_of_side {s : Sheet T} {f : T.Face}
    (h : (s.1.1, s.1.2.2) = T.side (f, false)) :
    s.next.tetEdge.1 = s.tetEdge.1.image (T.perm f) := by
  have h1 := next_of_side h
  have h2 : (T.side (f, true)).2 = T.perm f s.1.2.2 := by rw [← T.perm_apex, ← h]
  show ({s.next.1.2.1, s.next.1.2.2}ᶜ : Finset (Fin 4)) = Finset.image (T.perm f) {_, _}ᶜ
  rw [h1, h2]
  ext x
  obtain ⟨y, rfl⟩ := (T.perm f).surjective x
  simp [and_comm]

/-- The next sheet is at the same edge, for a sheet that leaves through the first side of a face. -/
theorem edge_next_of_side {s : Sheet T} {f : T.Face} (h : (s.1.1, s.1.2.2) = T.side (f, false)) :
    s.next.edge = s.edge := by
  refine (Quot.sound ⟨f, congrArg Prod.fst h, ?_, by rw [next_of_side h],
    tetEdge_next_of_side h⟩).symm
  rw [← h]
  simp [tetEdge]

/-- Two sheets at one edge are in one cycle, after reversal of one of them if necessary. -/
theorem sameCycle_of_edge_eq {s u : Sheet T} (h : s.edge = u.edge) :
    (nextSheet T).SameCycle s u ∨ (nextSheet T).SameCycle s (reverseSheet T u) := by
  have hex (x : T.Tet × TetEdge) : ∃ s : Sheet T, (s.1.1, s.tetEdge) = x := by
    obtain ⟨t, e, he⟩ := x
    obtain ⟨b, d, hbd, h⟩ := Finset.card_eq_two.1 (by rw [Finset.card_compl, he]; rfl : eᶜ.card = 2)
    exact ⟨⟨(t, b, d), hbd⟩, Prod.ext rfl (Subtype.ext (by simp [tetEdge, ← h]))⟩
  have hrefl (s u : Sheet T) (ht : s.1.1 = u.1.1) (he : s.tetEdge = u.tetEdge) :
      (nextSheet T).SameCycle s u ∨ (nextSheet T).SameCycle s (reverseSheet T u) := by
    rcases eq_or_eq_reverse ht he with rfl | rfl
    · exact .inl (.refl _ _)
    · exact .inr (.refl _ _)
  have key : ∀ x y, Relation.EqvGen T.EdgeStep x y → ∀ s u : Sheet T,
      (s.1.1, s.tetEdge) = x → (u.1.1, u.tetEdge) = y →
      (nextSheet T).SameCycle s u ∨ (nextSheet T).SameCycle s (reverseSheet T u) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rintro s u rfl rfl
      obtain ⟨f, ht, hd, ht', hu⟩ := hxy
      have hstep (v : Sheet T) (hv : (v.1.1, v.1.2.2) = T.side (f, false))
          (he : v.tetEdge = s.tetEdge) :
          (nextSheet T).SameCycle v u ∨ (nextSheet T).SameCycle v (reverseSheet T u) := by
        have h1 : (nextSheet T).SameCycle v v.next := ⟨1, rfl⟩
        rcases hrefl v.next u (by rw [next_of_side hv]; exact ht'.symm)
          (Subtype.ext (by rw [tetEdge_next_of_side hv, he]; exact hu.symm)) with h | h
        · exact .inl (h1.trans h)
        · exact .inr (h1.trans h)
      have hd : (T.side (f, false)).2 = s.1.2.1 ∨ (T.side (f, false)).2 = s.1.2.2 := by
        simpa [tetEdge, or_comm, not_or, imp_iff_not_or] using hd
      rcases hd with hd | hd
      · rcases hstep (reverseSheet T s) (Prod.ext ht hd.symm) (tetEdge_reverse s) with h | h
        · exact .inr (sameCycle_reverse_iff.2 h)
        · exact .inl (sameCycle_reverse_iff.1 h)
      · exact hstep s (Prod.ext ht hd.symm) rfl
    | refl x =>
      rintro s u rfl hu
      exact hrefl s u (congrArg Prod.fst hu).symm (congrArg Prod.snd hu).symm
    | symm x y _ ih =>
      intro s u hs hu
      rcases ih u s hu hs with h | h
      · exact .inl h.symm
      · exact .inr (sameCycle_reverse_iff.2 h).symm
    | trans x y z _ _ ih ih' =>
      intro s u hs hu
      obtain ⟨v, hv⟩ := hex y
      rcases ih s v hs hv with h | h <;> rcases ih' v u hv hu with h' | h'
      · exact .inl (h.trans h')
      · exact .inr (h.trans h')
      · exact .inr (h.trans (sameCycle_reverse_iff.2 h'))
      · exact .inl (h.trans (sameCycle_reverse_iff.2 h'))
  exact key _ _ (Quot.eqvGen_exact h) s u rfl rfl

end Sheet

end Published2.TwistedSpine
