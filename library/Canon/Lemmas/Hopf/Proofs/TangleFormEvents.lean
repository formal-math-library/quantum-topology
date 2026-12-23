import Canon.Bridge.Proofs.Diagram.DiagramWord
import Canon.Lemmas.Hopf.TangleFormValues
import Canon.Lyubashenko.Proofs.Contraction.Events
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The tangle form of a diagram through its events

A sliced tangle diagram is read from its bottom line as a word of events, crossings, minima and
maxima.  The state sum `Hopf.tangleForm` of the diagram is the state sum of this word.  It runs over
all directions of the strands; where no component is closed only the directions given by those of
the bottom line contribute.

## Main definitions

* `Hopf.eventForm`: the state sum of a word of events.

## Main results

* `Hopf.tangleForm_eq_eventForm`: the tangle form is the state sum of the events.
* `Hopf.eventForm_cross`, `Hopf.eventForm_cap`, `Hopf.eventForm_cup_of_mate_ne`: the lowest event of
  a state sum.
-/

open TensorProduct Diagram Diagram.Sliced Lyubashenko.Contraction

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ}
  (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)

/-- The action of a piece, whose lower ends are at the places from `i` on, on the functions of the
states of the line above it. -/
noncomputable def pieceAct (e : Elementary) (i : ℕ) (G : List (Bool × Fin n) → k)
    (l : List (Bool × Fin n)) : k :=
  ∑ u : Fin (e.ends true) → Bool × Fin n,
    pieceWeight ρ R κ e ((l.drop i).take (e.ends false)) (List.ofFn u) *
      G (l.take i ++ (List.ofFn u ++ l.drop (i + e.ends false)))

/-- A piece between two lists of states. -/
theorem pieceAct_append (e : Elementary) (G : List (Bool × Fin n) → k)
    {p m : List (Bool × Fin n)} (r : List (Bool × Fin n)) {i : ℕ} (hp : p.length = i)
    (hm : m.length = e.ends false) :
    pieceAct ρ R κ e i G (p ++ (m ++ r)) = ∑ u : Fin (e.ends true) → Bool × Fin n,
      pieceWeight ρ R κ e m (List.ofFn u) * G (p ++ (List.ofFn u ++ r)) := by
  subst hp
  have h : (p ++ (m ++ r)).drop (p.length + e.ends false) = r := by
    rw [← hm, ← List.length_append, ← List.append_assoc, List.drop_left]
  rw [pieceAct, h, List.drop_left, List.take_left, List.take_left' hm]

/-- The weight of a row, summed over the states of its upper ends, is the action of its pieces, the
first of them at the top. -/
theorem sum_rowWeight_eq_foldr (j : ℕ) (s : List Elementary) :
    ∀ (s₁ : List Elementary) (G : List (Bool × Fin n) → k) (p l : List (Bool × Fin n)),
      p.length = simpleEnds s₁ false → l.length = simpleEnds s false →
      ∑ u : Fin (simpleEnds s true) → Bool × Fin n,
          rowWeight ρ R κ s l (List.ofFn u) * G (p ++ List.ofFn u) =
        (rowPieces j s₁ s).foldr (fun P => pieceAct ρ R κ P.kind (simpleEnds P.left false)) G
          (p ++ l) := by
  induction s with
  | nil =>
    intro s₁ G p l _ hl
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl
    exact (Fintype.sum_unique (ι := Fin 0 → Bool × Fin n) _).trans
      ((congrArg (· * G (p ++ [])) (if_pos ⟨rfl, rfl⟩)).trans (one_mul _))
  | cons e s ih =>
    intro s₁ G p l hp hl
    have hl' : l.length = e.ends false + simpleEnds s false := hl
    obtain ⟨m, r, rfl, hm⟩ : ∃ m r, l = m ++ r ∧ m.length = e.ends false :=
      ⟨l.take (e.ends false), l.drop (e.ends false), (List.take_append_drop _ _).symm,
        List.length_take_of_le (by omega)⟩
    have hr : r.length = simpleEnds s false := by rw [List.length_append] at hl'; omega
    rw [rowPieces, List.foldr_append, ← List.append_assoc,
      ← ih (s₁ ++ [e]) _ (p ++ m) r (by simp [hp, hm, simpleEnds]) hr]
    simp only [List.foldr_cons, List.foldr_nil, List.append_assoc,
      pieceAct_append ρ R κ e G _ hp hm, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv ((Equiv.prodComm _ _).trans
      (Fin.appendEquiv (e.ends true) (simpleEnds s true))) _ _ fun u => ?_).symm
    change _ = rowWeight ρ R κ (e :: s) (m ++ r) (List.ofFn (Fin.append u.2 u.1)) *
      G (p ++ List.ofFn (Fin.append u.2 u.1))
    rw [rowWeight, List.ofFn_fin_append, List.take_left' hm, List.drop_left' hm,
      List.take_left' (List.length_ofFn), List.drop_left' (List.length_ofFn)]
    ring

/-- The piece of an event and the place of its lower ends. -/
def eventPiece : Ev → Elementary × ℕ
  | .cross i o => (if o then .crossPos else .crossNeg, i)
  | .cap i => (.max, i)
  | .cup i _ => (.min, i)

/-- The state sum of a word of events that closes up its bottom line, the lowest event first. -/
noncomputable def eventForm : List Ev → List (Bool × Fin n) → k
  | [], l => if l = [] then 1 else 0
  | x :: w, l => pieceAct ρ R κ (eventPiece x).1 (eventPiece x).2 (eventForm w) l

/-- A vertical strand acts as the identity. -/
theorem pieceAct_id (G : List (Bool × Fin n) → k) (p r : List (Bool × Fin n)) (x : Bool × Fin n)
    {i : ℕ} (hp : p.length = i) :
    pieceAct ρ R κ .id i G (p ++ ([x] ++ r)) = G (p ++ ([x] ++ r)) := by
  rw [pieceAct_append ρ R κ .id G r hp rfl]
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Bool × Fin n)) _
    (fun y => strandWeight ρ x y 1 * G (p ++ ([y] ++ r))) fun u => rfl).trans ?_
  simp [strandWeight_one]

/-- The pieces of a chain act as the events of their slices. -/
theorem foldr_pieceAct_eq_eventForm (dir : ℕ × ℕ → Canon.TangleEnd Unit) : ∀ {ps : List Piece}
    {L : List (ℕ × ℕ)} {l : List (Bool × Fin n)}, IsPieceChain L ps [] → l.length = L.length →
      ps.foldr (fun P => pieceAct ρ R κ P.kind (simpleEnds P.left false))
        (fun u => if u = [] then 1 else 0) l = eventForm ρ R κ (evs (toSlices dir ps)) l
  | [], _, _, _, _ => rfl
  | P :: ps, _, l, ⟨rfl, h⟩, hl => by
    obtain ⟨j, s₁, e, s₂⟩ := P
    obtain ⟨p, m, r, rfl, hp, hm, hr⟩ : ∃ p m r, l = p ++ (m ++ r) ∧
        p.length = simpleEnds s₁ false ∧ m.length = e.ends false ∧
          r.length = simpleEnds s₂ true := by
      have hl' : l.length = simpleEnds s₁ false + (e.ends false + simpleEnds s₂ true) := by
        simpa [Piece.below, Piece.leftPoints, Piece.rightPoints] using hl
      refine ⟨l.take (simpleEnds s₁ false), (l.drop (simpleEnds s₁ false)).take (e.ends false),
        (l.drop (simpleEnds s₁ false)).drop (e.ends false), ?_, ?_, ?_, ?_⟩
      · rw [List.take_append_drop, List.take_append_drop]
      · exact List.length_take_of_le (by omega)
      · exact List.length_take_of_le (by rw [List.length_drop]; omega)
      · rw [List.length_drop, List.length_drop]; omega
    have ih : ∀ u : Fin (e.ends true) → Bool × Fin n, ps.foldr
        (fun P => pieceAct ρ R κ P.kind (simpleEnds P.left false))
        (fun u => if u = [] then 1 else 0) (p ++ (List.ofFn u ++ r)) =
          eventForm ρ R κ (evs (toSlices dir ps)) (p ++ (List.ofFn u ++ r)) := fun u =>
      foldr_pieceAct_eq_eventForm dir h (by
        simp [Piece.above, Piece.leftPoints, Piece.rightPoints, hp, hr])
    rw [List.foldr_cons, pieceAct_append ρ R κ e _ r hp hm]
    simp only [ih]
    rw [← pieceAct_append ρ R κ e _ r hp hm]
    cases e with
    | id =>
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hm
      exact pieceAct_id ρ R κ _ p r x hp
    | _ =>
      simp [toSlices, Piece.slices, Piece.gen, evs, evOf, eventForm, eventPiece, Piece.leftPoints]

/-- The tangle form of a sliced word is the state sum of the events of its slices. -/
theorem tangleForm_eq_eventForm (dir : ℕ × ℕ → Canon.TangleEnd Unit) (T : List (List Elementary))
    {N : ℕ} (hT : IsSliced T N 0) {l : List (Bool × Fin n)} (hl : l.length = N) :
    tangleForm ρ R κ T l = eventForm ρ R κ (evs (toSlices dir (wordPieces 0 T))) l := by
  have h := isPieceChain_wordPieces T 0 N 0 hT
  rw [← foldr_pieceAct_eq_eventForm ρ R κ dir h (by simpa [linePoints] using hl)]
  clear h
  induction T using List.reverseRecOn generalizing N l with
  | nil => rfl
  | append_singleton T s ih =>
    obtain ⟨b, hT', rfl, rfl⟩ : ∃ b, IsSliced T b 0 ∧ IsSliced [s] N b := by
      clear ih
      revert hT
      generalize 0 = t
      induction T generalizing t with
      | nil => exact fun h => ⟨t, rfl, h⟩
      | cons r T ih => exact fun ⟨h, h'⟩ => let ⟨b, hb, hb'⟩ := ih _ h'; ⟨b, ⟨h, hb⟩, hb'⟩
    rw [wordPieces_append_singleton, List.foldr_append, tangleForm_concat ρ R κ T s _ rfl]
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_)
      (sum_rowWeight_eq_foldr ρ R κ (0 + T.length) s [] _ [] l rfl hl)
    exact congrArg (_ * ·) (ih hT' (List.length_ofFn))

variable {ρ R κ}

/-- A sum over the states of two strands whose terms vanish but for two given directions. -/
theorem sum_fin_two_eq {f : (Fin 2 → Bool × Fin n) → k} {d d' : Bool}
    (h : ∀ y y', f ![y, y'] ≠ 0 → y.1 = d ∧ y'.1 = d') :
    ∑ u, f u = ∑ q : Fin n × Fin n, f ![(d, q.1), (d', q.2)] := by
  have e : ∑ u, f u = ∑ y : (Bool × Fin n) × Bool × Fin n, f ![y.1, y.2] :=
    Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun u => congrArg f (by
      funext i; fin_cases i <;> rfl)
  rw [e, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map
    ⟨fun q : Fin n × Fin n => ((d, q.1), (d', q.2)), fun q q' h => by
      simpa [Prod.ext_iff] using h⟩)), Finset.sum_map]
  · rfl
  · rintro ⟨⟨c, i⟩, ⟨c', j⟩⟩ - hn
    by_contra h'
    obtain ⟨rfl, rfl⟩ := h _ _ h'
    exact hn (Finset.mem_map.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)

/-- The entry of a crossing vanishes unless the two strands keep their directions. -/
theorem fst_eq_of_pieceWeight_cross_ne_zero {i : ℕ} {o : Bool} {x₀ x₁ y₀ y₁ : Bool × Fin n}
    (h : pieceWeight ρ R κ (eventPiece (.cross i o)).1 [x₀, x₁] [y₀, y₁] ≠ 0) :
    y₀.1 = x₁.1 ∧ y₁.1 = x₀.1 := by
  have key : ∀ {x y : Bool × Fin n}, y.1 ≠ x.1 → strandWeight ρ x y = 0 := by
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ h <;> simp_all [strandWeight]
  constructor <;> by_contra hd <;>
    cases o <;> exact h (by simp [eventPiece, pieceWeight, legPair, key hd])

/-- A crossing in a state sum. -/
theorem eventForm_cross {i : ℕ} (o : Bool) (w : List Ev) {p : List (Bool × Fin n)}
    (hp : p.length = i) (x₀ x₁ : Bool × Fin n) (r : List (Bool × Fin n)) :
    eventForm ρ R κ (.cross i o :: w) (p ++ x₀ :: x₁ :: r) = ∑ q : Fin n × Fin n,
      pieceWeight ρ R κ (eventPiece (.cross i o)).1 [x₀, x₁] [(x₁.1, q.1), (x₀.1, q.2)] *
        eventForm ρ R κ w (p ++ (x₁.1, q.1) :: (x₀.1, q.2) :: r) := by
  have key : ∑ u : Fin 2 → Bool × Fin n,
      pieceWeight ρ R κ (eventPiece (.cross i o)).1 [x₀, x₁] (List.ofFn u) *
        eventForm ρ R κ w (p ++ (List.ofFn u ++ r)) = _ :=
    sum_fin_two_eq fun y y' h =>
      fst_eq_of_pieceWeight_cross_ne_zero (i := i) (o := o) (left_ne_zero_of_mul h)
  refine Eq.trans ?_ key
  cases o
  · exact pieceAct_append ρ R κ .crossNeg (eventForm ρ R κ w) (m := [x₀, x₁]) r hp rfl
  · exact pieceAct_append ρ R κ .crossPos (eventForm ρ R κ w) (m := [x₀, x₁]) r hp rfl

/-- A maximum in a state sum. -/
theorem eventForm_cap {i : ℕ} (w : List Ev) {p : List (Bool × Fin n)} (hp : p.length = i)
    (x₀ x₁ : Bool × Fin n) (r : List (Bool × Fin n)) :
    eventForm ρ R κ (.cap i :: w) (p ++ x₀ :: x₁ :: r) =
      pieceWeight ρ R κ .max [x₀, x₁] [] * eventForm ρ R κ w (p ++ r) :=
  (pieceAct_append ρ R κ .max (eventForm ρ R κ w) (m := [x₀, x₁]) r hp rfl).trans
    (Fintype.sum_unique (ι := Fin 0 → Bool × Fin n) _)

/-- A minimum in a state sum. -/
theorem eventForm_cup {i : ℕ} (d : Bool) (w : List Ev) {p : List (Bool × Fin n)}
    (hp : p.length = i) (r : List (Bool × Fin n)) :
    eventForm ρ R κ (.cup i d :: w) (p ++ r) = ∑ u : Fin 2 → Bool × Fin n,
      pieceWeight ρ R κ .min [] [u 0, u 1] * eventForm ρ R κ w (p ++ u 0 :: u 1 :: r) :=
  pieceAct_append ρ R κ .min _ r hp (m := []) rfl

/-- The two ends of an extremum have opposite directions where its entry does not vanish. -/
theorem snd_fst_eq_not {x₀ x₁ : Bool × Fin n} :
    (pieceWeight ρ R κ .max [x₀, x₁] [] ≠ 0 → x₁.1 = !x₀.1) ∧
      (pieceWeight ρ R κ .min [] [x₀, x₁] ≠ 0 → x₁.1 = !x₀.1) := by
  obtain ⟨_ | _, i⟩ := x₀ <;> obtain ⟨_ | _, j⟩ := x₁ <;> simp [pieceWeight]

/-- States at which a state sum does not vanish have the directions of a word that joins the same
ends. -/
theorem exists_valid_of_eventForm_ne_zero : ∀ {w : List Ev} {D : List Bool}
    {l : List (Bool × Fin n)}, Valid w D → l.length = D.length → eventForm ρ R κ w l ≠ 0 →
      ∃ w', mate w' = mate w ∧ Valid w' (l.map Prod.fst)
  | [], _, l, h, hl, _ => ⟨[], rfl, by
    obtain rfl := h
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    rfl⟩
  | .cross i o :: w, D, l, ⟨hi, h⟩, hl, h0 => by
    obtain ⟨p, x₀, x₁, r, rfl, hp⟩ := exists_split_two (hl ▸ hi)
    rw [eventForm_cross o w hp] at h0
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨w', hm, hw⟩ := exists_valid_of_eventForm_ne_zero h
      (by rw [Canon.SlicedTangle.length_swapAt, ← hl]; simp) (right_ne_zero_of_mul hq)
    refine ⟨.cross i o :: w', by simp [mate, hm], by simp [← hp], ?_⟩
    have hp' : i = (p.map Prod.fst).length := by rw [List.length_map, hp]
    simp only [List.map_append, List.map_cons] at hw ⊢
    rwa [hp', swapAt_append]
  | .cap i :: w, D, l, ⟨hi, _, h⟩, hl, h0 => by
    obtain ⟨p, x₀, x₁, r, rfl, hp⟩ := exists_split_two (hl ▸ hi)
    rw [eventForm_cap w hp] at h0
    obtain ⟨w', hm, hw⟩ := exists_valid_of_eventForm_ne_zero h
      (by rw [length_erase2 hi, ← hl]; simp; omega) (right_ne_zero_of_mul h0)
    refine ⟨.cap i :: w', by simp [mate, hm], by simp [← hp], ?_, ?_⟩
    · simp [← hp, snd_fst_eq_not.1 (left_ne_zero_of_mul h0)]
    · have hp' : i = (p.map Prod.fst).length := by rw [List.length_map, hp]
      simp only [List.map_append, List.map_cons] at hw ⊢
      rwa [hp', erase2_append]
  | .cup i d :: w, D, l, ⟨hi, h⟩, hl, h0 => by
    obtain ⟨p, r, rfl, hp⟩ : ∃ p r, l = p ++ r ∧ p.length = i :=
      ⟨l.take i, l.drop i, (List.take_append_drop _ _).symm, List.length_take_of_le (hl ▸ hi)⟩
    rw [eventForm_cup d w hp] at h0
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    obtain ⟨w', hm, hw⟩ := exists_valid_of_eventForm_ne_zero h
      (by rw [length_insert2 hi, ← hl]; simp; omega) (right_ne_zero_of_mul hu)
    refine ⟨.cup i (u 0).1 :: w', by simp [mate, hm], by simp [← hp], ?_⟩
    have hp' : i = (p.map Prod.fst).length := by rw [List.length_map, hp]
    simp only [List.map_append, List.map_cons] at hw ⊢
    rwa [hp', insert2_append, ← snd_fst_eq_not.2 (left_ne_zero_of_mul hu)]

/-- A minimum that does not close an arc on itself has, in a state sum, only the direction that fits
the directions of the line. -/
theorem eventForm_cup_of_mate_ne {i : ℕ} {d : Bool} {w : List Ev} {p r : List (Bool × Fin n)}
    (hp : p.length = i) (h : Valid (.cup i d :: w) ((p ++ r).map Prod.fst))
    (hm : mate w i ≠ i + 1) :
    eventForm ρ R κ (.cup i d :: w) (p ++ r) = ∑ q : Fin n × Fin n,
      pieceWeight ρ R κ .min [] [(d, q.1), (!d, q.2)] *
        eventForm ρ R κ w (p ++ (d, q.1) :: (!d, q.2) :: r) := by
  rw [eventForm_cup d w hp]
  refine sum_fin_two_eq (f := fun u => pieceWeight ρ R κ .min [] [u 0, u 1] *
    eventForm ρ R κ w (p ++ u 0 :: u 1 :: r)) fun y y' hy => ?_
  have hy' := snd_fst_eq_not.2 (left_ne_zero_of_mul hy)
  suffices y.1 = d from ⟨this, this ▸ hy'⟩
  obtain ⟨hi, h⟩ := h
  obtain ⟨w', e, hw⟩ := exists_valid_of_eventForm_ne_zero h
    (by rw [length_insert2 hi]; simp; omega) (right_ne_zero_of_mul hy)
  have hD : (p ++ y :: y' :: r).map Prod.fst = insert2 ((p ++ r).map Prod.fst) i y.1 y'.1 := by
    simp only [List.map_append, List.map_cons]
    rw [← hp, ← List.length_map (f := Prod.fst), insert2_append]
  have key : ∀ (v : List Ev) (a b : Bool), mate v = mate w →
      Valid v (insert2 ((p ++ r).map Prod.fst) i a b) →
      ((p ++ r).map Prod.fst)[del2 i (mate w i)]? = some !a := fun v a b hv hV => by
    have hi' : i < (insert2 ((p ++ r).map Prod.fst) i a b).length := by
      rw [length_insert2 hi]; omega
    have hd := hV.mate.dir i hi'
    have hne := hV.mate.ne hi'
    rw [hv] at hd hne
    rw [← ins2_del2 hne hm, getElem?_insert2 hi, getElem?_insert2_left hi] at hd
    exact hd
  simpa using (key w' _ _ e (hD ▸ hw)).symm.trans (key w _ _ rfl h)

end Hopf
