/-
Lemmas only: flipping a corner of a lattice link across a square keeps the class of the link.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.SquareMove

/-!
# Flipping a corner of a lattice link

If a lattice link turns at `c` from `a` to `b` and the fourth vertex `d` of the square is off the
link, the corner can be *flipped*: the link runs from `a` through `d` to `b`.  The square meets
the link in the two sides at `c` only, so both links lead to the polygon through `a, d, c, b` by a
triangle move and have one class of nearby smooth links.

## Main definitions and results

* `Grid.Cubical.IsCornerFlip`: one flip.
* `Grid.Cubical.IsCornerFlip.isRoundedBy`: flips keep the class.
-/

open PolyLink

open scoped Manifold

namespace Grid.Cubical

variable {n : ℕ} {P P' : Fin n → List Vertex} {a b c d : Vertex}

/-- The other two vertices of a square lie in its box. -/
theorem IsSquareCycle.inSpan_sides (hs : IsSquareCycle a b c d) :
    InSpan a d (latticePoint b) ∧ InSpan a d (latticePoint c) := by
  obtain ⟨⟨e₁, e₂, e₃⟩, o₁, o₂, o₃⟩ := hs.coords
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, (latticePoint_apply _).1,
      (latticePoint_apply _).2.1, (latticePoint_apply _).2.2, Set.mem_uIcc] <;>
    norm_cast <;> omega

/-- If the vertex `d` of the square `a c d b` is off a lattice link, the link meets the triangle
`a b d` in the side `a b` at most. -/
theorem IsSquareCycle.mem_segment_of_triangle (hs : IsSquareCycle a b c d) (h : IsLatticeLink P)
    (hd : ∀ j, d ∉ P j) {x : R3} (hx : x ∈ (latticeLink P).carrier) {p q r : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hsum : p + q + r = 1)
    (hxe : x = p • latticePoint a + q • latticePoint b + r • latticePoint d) :
    x ∈ segment ℝ (latticePoint a) (latticePoint b) := by
  have hspan : InSpan a d x := fun k => by
    have := convex_uIcc (𝕜 := ℝ) (latticePoint a k : ℝ) (latticePoint d k)
    rw [hxe]
    simpa [Fin.sum_univ_three] using this.sum_mem (t := Finset.univ) (w := ![p, q, r])
      (z := ![latticePoint a k, latticePoint b k, latticePoint d k])
      (fun j _ => by fin_cases j <;> simpa) (by simp [Fin.sum_univ_three, hsum])
      (fun j _ => by fin_cases j <;> simp [hs.inSpan_sides.1 k])
  obtain ⟨e, he, hxs⟩ := hx
  obtain ⟨j, f, hf, rfl⟩ := exists_of_mem_edges_latticeLink he
  have hend : ∀ v ∈ P j, InSpan a d (latticePoint v) → v = a ∨ v = b ∨ v = c := fun v hv hv' => by
    rcases hs.eq_of_inSpan hv' with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl), absurd hv (hd j)]
  have hside : x ∈ segment ℝ (latticePoint a) (latticePoint b) ∨
      x ∈ segment ℝ (latticePoint a) (latticePoint c) := by
    have hvert : ∀ v ∈ P j, InSpan a d (latticePoint v) → x = latticePoint v →
        x ∈ segment ℝ (latticePoint a) (latticePoint b) ∨
          x ∈ segment ℝ (latticePoint a) (latticePoint c) := by
      rintro v hv hv' rfl
      rcases hend v hv hv' with rfl | rfl | rfl
      exacts [.inl (left_mem_segment ℝ _ _), .inl (right_mem_segment ℝ _ _),
        .inr (right_mem_segment ℝ _ _)]
    obtain ⟨h₁, h₂⟩ := mem_of_mem_zip_rotate hf
    rcases eq_or_inSpan_of_mem_segment (h.adjacent j f hf) hxs hspan with e | e | ⟨k₁, k₂⟩
    · exact hvert _ h₁ (e ▸ hspan) e
    · exact hvert _ h₂ (e ▸ hspan) e
    have hadj := h.adjacent j f hf
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨⟨e₁, e₂, e₃⟩, o₁, o₂, o₃⟩ := hs.coords
    have hbc : ¬ Adjacent b c := fun h' => by
      have := hs.ab
      have := hs.ac
      unfold Adjacent at *
      omega
    have hirr : ∀ v : Vertex, ¬ Adjacent v v := fun v h' => by simp [Adjacent] at h'
    dsimp only at h₁ h₂ k₁ k₂ hadj hxs
    rcases hend _ h₁ k₁ with rfl | rfl | rfl <;> rcases hend _ h₂ k₂ with rfl | rfl | rfl
    exacts [absurd hadj (hirr _), .inl hxs, .inr hxs, .inl (by rwa [segment_symm]),
      absurd hadj (hirr _), absurd hadj hbc, .inr (by rwa [segment_symm]),
      absurd hadj.symm hbc, absurd hadj (hirr _)]
  refine hside.elim id fun hxc => ?_
  obtain ⟨u, t, -, -, hut, hxt⟩ := hxc
  obtain rfl : u = 1 - t := by linarith
  obtain rfl : p = 1 - q - r := by linarith
  rw [hs.latticePoint_eq] at hxe
  have hsub := hxt.trans hxe
  rw [← sub_eq_zero] at hsub
  obtain ⟨hq₀, -⟩ := hs.coeff_eq (s := q + r) (t := r) (s' := 0) (t' := t)
    (by rw [← sub_eq_zero, ← neg_eq_zero, ← hsub]; module)
  obtain rfl : q = 0 := by linarith
  obtain rfl : r = 0 := by linarith
  simpa [hxe] using left_mem_segment ℝ (latticePoint a) (latticePoint b)

/-- The corner at `c` is flipped across a square whose fourth vertex is off the link. -/
def IsCornerFlip (P P' : Fin n → List Vertex) : Prop :=
  ∃ (i : Fin n) (a c b d : Vertex) (l : List Vertex), P i ~r (a :: c :: b :: l) ∧
    IsSquareCycle c a b d ∧ (∀ j, d ∉ P j) ∧ P' = Function.update P i (a :: d :: b :: l)

/-- A flip gives a lattice link again. -/
theorem IsCornerFlip.isLatticeLink (hp : IsCornerFlip P P') (h : IsLatticeLink P) :
    IsLatticeLink P' := by
  obtain ⟨i, a, c, b, d, l, hrot, hs, hd, rfl⟩ := hp
  have hmem : ∀ {v}, v ∈ a :: d :: b :: l → v = d ∨ v ∈ P i := fun {v} hv => by
    rw [hrot.mem_iff]
    simp only [List.mem_cons] at hv ⊢
    tauto
  have hd' : d ∉ a :: c :: b :: l := fun e => hd i (hrot.mem_iff.2 e)
  have hnd := hrot.nodup_iff.1 (h.nodup i)
  refine ⟨fun j => ?_, fun j => ?_, fun j k hjk v hj hk => ?_, fun j => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simp
    · simpa [hj] using h.three_le j
  · rcases eq_or_ne j i with rfl | hj
    · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hd'
      simp only [Function.update_self, List.nodup_cons, List.mem_cons, not_or]
      obtain ⟨⟨-, hab, hal⟩, -, hbl, hl⟩ := hnd
      obtain ⟨hda, -, hdb, hdl⟩ := hd'
      exact ⟨⟨Ne.symm hda, hab, hal⟩, ⟨hdb, hdl⟩, hbl, hl⟩
    · simpa [hj] using h.nodup j
  · rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self, Function.update_of_ne hjk.symm] at hj hk
      rcases hmem hj with rfl | hv
      exacts [hd k hk, h.disjoint j k hjk v hv hk]
    rcases eq_or_ne k i with rfl | hki
    · simp only [Function.update_self, Function.update_of_ne hji] at hj hk
      rcases hmem hk with rfl | hv
      exacts [hd j hj, h.disjoint j k hjk v hj hv]
    simp only [Function.update_of_ne hji, Function.update_of_ne hki] at hj hk
    exact h.disjoint j k hjk v hj hk
  · rcases eq_or_ne j i with rfl | hj
    · have hold := fun e he => h.adjacent j e ((mem_zip_rotate_of_isRotated hrot).2 he)
      simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.zip_cons_cons,
        List.mem_cons] at hold
      simp only [Function.update_self, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
        List.zip_cons_cons, List.mem_cons]
      rintro e (rfl | rfl | he)
      exacts [hs.db.symm, hs.cd.symm, hold e (.inr (.inr he))]
    · simpa [hj] using h.adjacent j

/-- **A flip keeps the class.** -/
theorem IsCornerFlip.isRoundedBy (hp : IsCornerFlip P P') (h : IsLatticeLink P)
    {L : Knot.Link 𝓘(ℝ, R3) R3 n} (hL : Knot.IsRoundedBy (latticeLink P) L) :
    Knot.IsRoundedBy (latticeLink P') L := by
  have h' := hp.isLatticeLink h
  obtain ⟨i, a, c, b, d, l, hrot, hs, hd, rfl⟩ := hp
  -- the square seen from the new corner
  have hs' : IsSquareCycle d b a c :=
    ⟨hs.cd.symm, hs.db, hs.ab.symm, hs.ac, hs.ad.symm, hs.cb.symm⟩
  have hc : ∀ j, c ∉ Function.update P i (a :: d :: b :: l) j := fun j hj => by
    have hnd := hrot.nodup_iff.1 (h.nodup i)
    rcases eq_or_ne j i with rfl | hji
    · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      simp only [Function.update_self, List.mem_cons] at hj
      obtain ⟨⟨hac, -, -⟩, ⟨hcb, hcl⟩, -, -⟩ := hnd
      rcases hj with e | e | e | e
      exacts [hac e.symm, hs.ad e, hcb e, hcl e]
    · simp only [Function.update_of_ne hji] at hj
      exact h.disjoint j i hji c hj (hrot.mem_iff.2 (by simp))
  set A := latticePoint a with hA
  set B := latticePoint b with hB
  set C := latticePoint c with hC
  set D := latticePoint d with hD
  set Q := latticeLink (Function.update P i (a :: d :: b :: l)) with hQ
  have hDeq : D = C + ((1 : ℝ) • (A - C) + (1 : ℝ) • (B - C)) := hs.latticePoint_eq
  have hCeq : C = D + ((1 : ℝ) • (B - D) + (1 : ℝ) • (A - D)) := hs'.latticePoint_eq
  have hm₁ : Move (latticeLink P)
      (Function.update (latticeLink P) i (A :: D :: C :: B :: l.map latticePoint)) := by
    refine ⟨i, A, C, D, B :: l.map latticePoint, hrot.map latticePoint, rfl,
      .inr ⟨fun t e => ?_, fun x hx hx' => ?_⟩⟩
    · rw [hDeq] at e
      have := (hs.coeff_eq (s' := 1 - t) (t' := 0)
        (add_left_cancel (a := C) (e.trans (by module)))).2
      norm_num at this
    · obtain ⟨p, q, r, hp, hq, hr, hsum, hxe⟩ := hx
      rw [segment_symm]
      exact hs.mem_segment_of_triangle h hd hx' hq hp hr (by linarith) (by rw [hxe]; abel)
  have hrot' : Q i ~r (D :: B :: (l.map latticePoint ++ [A])) := by
    have : Q i = A :: D :: B :: l.map latticePoint := by simp [hQ, latticeLink, hA, hB, hD]
    rw [this]
    exact List.isRotated_append (l := [A]) (l' := D :: B :: l.map latticePoint)
  have hm₂ : Move Q (Function.update Q i (D :: C :: B :: (l.map latticePoint ++ [A]))) := by
    refine ⟨i, D, B, C, l.map latticePoint ++ [A], hrot', rfl,
      .inr ⟨fun t e => ?_, fun x hx hx' => ?_⟩⟩
    · rw [hCeq] at e
      have := (hs'.coeff_eq (s' := t) (t' := 0)
        (add_left_cancel (a := D) (e.trans (by module)))).2
      norm_num at this
    · obtain ⟨p, q, r, hp, hq, hr, hsum, hxe⟩ := hx
      exact hs'.mem_segment_of_triangle h' hc hx' hp hq hr hsum hxe
  have h₁ := (hL.move h.embedded hm₁).of_isRotated
    (P' := Function.update Q i (D :: C :: B :: (l.map latticePoint ++ [A]))) fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]
        exact List.isRotated_append (l := [A]) (l' := D :: C :: B :: l.map latticePoint)
      · simp only [hQ, latticeLink, Function.update_of_ne hj]
        exact .refl _
  obtain ⟨L₀, hL₀⟩ := Knot.exists_isRoundedBy h'.embedded
  exact h₁.of_move h'.embedded hm₂ hL₀

end Grid.Cubical
