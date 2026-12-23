import Canon.Lemmas.Links3.Proofs.Virtual.GaussDiagrams
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MoveSound

/-!
# The triangles of a signed Gauss word

The tabulation of the small knots works on signed Gauss words, which say in what order the strands
of a knot diagram are met. A valid word is the official Gauss diagram with one circle and the same
arrows, and the test `VolumeConjecture.Expansion.SignedWord.isTriangleAt` finds exactly the arrows
of a third Reidemeister move, `LinkGaussDiagram.IsTriangle`.

## Main results

* `Published3.Links.SignedWord.isTriangleAt_iff_isTriangle`
-/

open Function VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord
open Published3.Links.GaussDiagrams

namespace Published3.Links.SignedWord

variable {W : VolumeConjecture.Expansion.SignedWord}

/-- The official Gauss diagram of a signed Gauss word: one circle, which carries the ends of the
arrows in the order of the word. -/
@[reducible] def linkGauss (W : VolumeConjecture.Expansion.SignedWord) : LinkGaussDiagram where
  m := W.size
  next := (GaussDiagramB.endFlip W.size).symm.permCongr W.gauss.next
  sign a := if W.signs[a] then 1 else -1
  free := if W.size = 0 then 1 else 0

/-- The official Gauss diagram of a word is that of its Gauss diagram. -/
theorem linkGauss_eq (W : VolumeConjecture.Expansion.SignedWord) :
    linkGauss W = linkGaussEquiv.symm W.gauss :=
  rfl

/-- The end that follows on the circle is given by the next visit in the word. -/
theorem next_linkGauss_iff (h : W.Valid) {a b : Fin W.size} {s t : Bool} :
    (linkGauss W).next (a, s) = (b, t) ↔
      W.nextVisit (visitCode (a, !s)) = visitCode (b, !t) := by
  rw [h.next_eq_iff]
  change ((W.gauss.next (a, !s)).1, !(W.gauss.next (a, !s)).2) = (b, t) ↔ _
  rw [Prod.ext_iff, Prod.ext_iff, Bool.not_eq_eq_eq_not]

/-- On a circle with more than two ends no two ends follow each other in both orders. -/
theorem not_nextVisit_eq_and (h : W.Valid) (h1 : 1 < W.size) (v w : Fin W.size × Bool) :
    ¬ (W.nextVisit (visitCode v) = visitCode w ∧ W.nextVisit (visitCode w) = visitCode v) := by
  rw [h.next_eq_iff, h.next_eq_iff]
  rintro ⟨rfl, e⟩
  have := congrArg W.position e
  rw [h.position_next, h.position_next, Nat.mod_add_mod] at this
  have hlt := h.position_lt v
  rcases Nat.lt_or_ge (W.position v + 1 + 1) (2 * W.size) with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at this
    omega
  · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- The conditions on the three arcs and on the signs of a triangle, one by one. -/
theorem isTriangle_iff {A : LinkGaussDiagram} {x : Fin 3 → Fin A.m} {f : Fin 3 → ℤˣ} :
    A.IsTriangle x f ↔
      (((f 0 = 1 → A.next (x 2, false) = (x 1, false)) ∧
          (f 0 = -1 → A.next (x 1, false) = (x 2, false))) ∧
        ((f 1 = 1 → A.next (x 0, false) = (x 2, true)) ∧
          (f 1 = -1 → A.next (x 2, true) = (x 0, false))) ∧
        ((f 2 = 1 → A.next (x 1, true) = (x 0, true)) ∧
          (f 2 = -1 → A.next (x 0, true) = (x 1, true)))) ∧
      Injective x ∧
        A.sign (x 2) * 1 * f 0 * -f 1 = A.sign (x 0) * 1 * f 1 * -f 2 ∧
          A.sign (x 0) * 1 * f 1 * -f 2 = A.sign (x 1) * -1 * f 2 * -f 0 :=
  and_congr_left' ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i; exacts [h.1, h.2.1, h.2.2]⟩

/-- A sign that tells which of two exclusive cases holds. -/
theorem units_imp_iff {P Q : Prop} [Decidable P] (h : ¬ (P ∧ Q)) (u e : ℤˣ) :
    (u = e → P) ∧ (u = -e → Q) ↔ (P ∨ Q) ∧ u = if P then e else -e := by
  have he : e ≠ -e := by rcases Int.units_eq_one_or e with rfl | rfl <;> decide
  obtain rfl | rfl : u = e ∨ u = -e := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or u with rfl | rfl <;>
      decide
  all_goals by_cases hP : P <;> by_cases hQ : Q <;> simp_all [eq_comm]

/-- The sign rule of the official triangles is that of the test. -/
theorem sign_rule (T M B a b c : Bool) :
    ((if a then (1 : ℤˣ) else -1) * 1 * (if T then 1 else -1) * -(if M then -1 else 1) =
        (if c then 1 else -1) * 1 * (if M then -1 else 1) * -(if B then 1 else -1) ∧
      (if c then (1 : ℤˣ) else -1) * 1 * (if M then -1 else 1) * -(if B then 1 else -1) =
        (if b then 1 else -1) * -1 * (if B then 1 else -1) * -(if T then 1 else -1)) ↔
      ((M == B) == (a == b)) = true ∧ ((T == M) == (b == c)) = true := by
  revert T M B a b c
  decide

/-- The test for a triangle at three crossings holds exactly when they are the arrows of an official
triangle. -/
theorem isTriangleAt_iff_exists (h : W.Valid) (x : Fin 3 → Fin W.size) :
    W.isTriangleAt (x 2) (x 1) (x 0) = true ↔ ∃ f, (linkGauss W).IsTriangle x f := by
  have hinj : Injective x ↔ (x 2 : ℕ) ≠ x 1 ∧ (x 1 : ℕ) ≠ x 0 ∧ (x 2 : ℕ) ≠ x 0 := by
    refine ⟨fun hx => ?_, fun hx i j e => ?_⟩
    · simp [Fin.val_inj, hx.eq_iff]
    · have e' := congrArg Fin.val e
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  by_cases hx : Injective x
  · have hs : 1 < W.size := by
      have := Fintype.card_le_of_injective x hx
      simp only [Fintype.card_fin] at this
      omega
    have e0 u := units_imp_iff (not_nextVisit_eq_and h hs (x 2, true) (x 1, true)) u 1
    have e1 u := units_imp_iff (not_nextVisit_eq_and h hs (x 2, false) (x 0, true)) u (-1)
    have e2 u := units_imp_iff (not_nextVisit_eq_and h hs (x 1, false) (x 0, false)) u 1
    simp only [neg_neg] at e1
    simp only [isTriangle_iff, next_linkGauss_iff h, Bool.not_false, Bool.not_true, e0, e2,
      fun u => and_comm.trans (e1 u), hx, true_and]
    have hne := hinj.1 hx
    have ht : W.isTriangleAt (x 2) (x 1) (x 0) = true ↔
        ((W.nextVisit (visitCode (x 2, true)) = visitCode (x 1, true) ∨
            W.nextVisit (visitCode (x 1, true)) = visitCode (x 2, true)) ∧
          (W.nextVisit (visitCode (x 2, false)) = visitCode (x 0, true) ∨
            W.nextVisit (visitCode (x 0, true)) = visitCode (x 2, false)) ∧
          (W.nextVisit (visitCode (x 1, false)) = visitCode (x 0, false) ∨
            W.nextVisit (visitCode (x 0, false)) = visitCode (x 1, false))) ∧
        ((decide (W.nextVisit (visitCode (x 2, false)) = visitCode (x 0, true)) ==
            decide (W.nextVisit (visitCode (x 1, false)) = visitCode (x 0, false))) ==
          (W.signs[x 2] == W.signs[x 1])) = true ∧
        ((decide (W.nextVisit (visitCode (x 2, true)) = visitCode (x 1, true)) ==
            decide (W.nextVisit (visitCode (x 2, false)) = visitCode (x 0, true))) ==
          (W.signs[x 1] == W.signs[x 0])) = true := by
      have hb (m n : ℕ) : (m == n) = decide (m = n) := beq_eq_decide ..
      simp only [isTriangleAt, hb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, visitCode,
        if_true, Bool.false_eq_true, if_false, add_zero, Fin.isLt, hne, ne_eq, not_false_eq_true,
        true_and, and_assoc, List.getD_eq_getElem _ _ (Fin.isLt _), Fin.getElem_fin]
    rw [ht, ← sign_rule]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, hs⟩
      exact ⟨![_, _, _], ⟨⟨h0, rfl⟩, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩, hs⟩
    · rintro ⟨f, ⟨⟨h0, f0⟩, ⟨h1, f1⟩, ⟨h2, f2⟩⟩, hs⟩
      rw [f0, f1, f2] at hs
      exact ⟨⟨h0, h1, h2⟩, hs⟩
  · refine iff_of_false (fun ht => hx ?_) fun ⟨f, hf⟩ => hx hf.2.1
    simp only [isTriangleAt, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact hinj.2 ht.1.1.1.1.1.2.2.2

/-- **Triangles of a signed Gauss word.** Three numbers pass the test for a triangle of a valid word
exactly when they are the three arrows of an official triangle of the Gauss diagram of the word: the
first is the arrow from the top to the middle strand, the second that from the top to the bottom
strand, and the third that from the middle to the bottom strand. -/
theorem isTriangleAt_iff_isTriangle (h : W.Valid) {tm tb mb : ℕ} :
    W.isTriangleAt tm tb mb = true ↔ ∃ (x : Fin 3 → Fin W.size) (f : Fin 3 → ℤˣ),
      (linkGauss W).IsTriangle x f ∧ (x 2 : ℕ) = tm ∧ (x 1 : ℕ) = tb ∧ (x 0 : ℕ) = mb := by
  constructor
  · intro ht
    have hlt := ht
    simp only [isTriangleAt, Bool.and_eq_true, decide_eq_true_eq] at hlt
    obtain ⟨h₁, h₂, h₃, -⟩ := hlt.1.1.1.1.1
    obtain ⟨f, hf⟩ := (isTriangleAt_iff_exists h ![⟨mb, h₃⟩, ⟨tb, h₂⟩, ⟨tm, h₁⟩]).1 ht
    exact ⟨_, f, hf, rfl, rfl, rfl⟩
  · rintro ⟨x, f, hf, rfl, rfl, rfl⟩
    exact (isTriangleAt_iff_exists h x).2 ⟨f, hf⟩

end Published3.Links.SignedWord
