/-
Move I on the dart wiring of a tangle diagram.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.LocalErased
import Canon.Lemmas.KhovanovRozansky.Moves.LocalInner
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract
import Canon.Lemmas.KhovanovRozansky.Moves.Shift
import Canon.Lemmas.KhovanovRozansky.WiringPotential

/-!
# Move I on the dart wiring of a tangle diagram

At a curl of an oriented tangle diagram, an edge from a dart of a crossing `c` to the next dart
of `c`, the complex of the dart wiring is equivalent to the complex of the wiring in which `c`
is replaced by the two arcs through it, with the parity shifted once
(`KhovanovRozansky.WiringCalculus.complexEquiv_dartComplex_curl`).

The four darts of `c` are the variables of a local wiring made of the crossing and the arc along
the curl, which meets the rest of the diagram in the two other darts of `c`.  By locality the
statement comes down to the same statement for this local wiring: move I for a crossing with a
curl over its two free ends, `KhovanovRozansky.WiringCurl n`, together with the fact that three
arcs in a row have the complex of one arc
(`KhovanovRozansky.WiringCalculus.complexEquiv_wiringComplex_curlArcs`).

The calculus of wirings, locality and move I for the local wiring are taken as hypotheses, so
that this file depends on their statements only.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ} {n : ℕ}

/-- Move I on wirings for `sl(n)`.  One crossing of sign `s` has the four variables `ZMod 4`, the
strands leaving at `0` and `1` and arriving at `2` and `3`; the curl is an arc from `1` to `2`
(left curl, the strand enters at `3` and leaves at `0`) or from `0` to `3` (right curl, the
strand enters at `2` and leaves at `1`).  Over the two free ends the complex is equivalent to the
complex of an arc with the `ℤ/2`-grading shifted once. -/
def WiringCurl (n : ℕ) : Prop :=
  ∀ s left : Bool, ComplexEquiv
    (wiringComplex n
      [PieceCode.crossing s (1 : ZMod 4) 0 3 2, if left then .arc 1 2 else .arc 0 3]
      (if left then ![(3 : ZMod 4), 0] else ![2, 1])
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1)))
    (shiftIter 1 (wiringComplex n [PieceCode.arc (0 : Fin 2) 1] id
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))))

namespace WiringCalculus

/-- The two arcs through a crossing with a curl and the arc along the curl make one arc from the
free end at which the strand arrives to the free end at which it leaves. -/
theorem complexEquiv_wiringComplex_curlArcs (C : WiringCalculus n) (left : Bool) :
    ComplexEquiv
      (wiringComplex n
        [PieceCode.arc (2 : ZMod 4) 0, .arc 3 1, if left then .arc 1 2 else .arc 0 3]
        (if left then ![(3 : ZMod 4), 0] else ![2, 1])
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1)))
      (wiringComplex n [PieceCode.arc (0 : Fin 2) 1] id
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))) := by
  cases left
  · -- the right curl: the strand runs along `2`, `0`, `3`, `1`
    have e₁ : (![2, 1] : Fin 2 → ZMod 4) = (![0, 1, 2] : Fin 3 → ZMod 4) ∘ ![2, 1] := by
      funext x; fin_cases x <;> rfl
    have h₀ : ([PieceCode.arc (2 : ZMod 4) 0, .arc 3 1, .arc 0 3]).Perm
        [.arc 0 3, .arc 2 0, .arc 3 1] := by decide
    have h₁ := C.contract (![0, 1, 2] : Fin 3 → ZMod 4)
      (by decide) (i := 3) (j := 0) (by decide) (by decide) (![0, 1, 2, 0] : Fin 4 → Fin 3)
      (by decide) (by decide) (![2, 1] : Fin 2 → Fin 3) (by decide)
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))
      [.arc 2 0, .arc 3 1] (by
        simp [wiringPiece_fst, PieceCode.potential]
        ring)
    have h₂ := C.contract (![2, 1] : Fin 2 → Fin 3)
      (by decide) (i := 0) (j := 2) (by decide) (by decide) (![0, 1, 0] : Fin 3 → Fin 2)
      (by decide) (by decide) (id : Fin 2 → Fin 2) Function.injective_id
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))
      [.arc 0 1] (by
        simp [wiringPiece_fst, PieceCode.potential])
    rw [← e₁] at h₁
    exact ((C.perm h₀ _ _).trans h₁).trans h₂
  · -- the left curl: the strand runs along `3`, `1`, `2`, `0`
    have e₁ : (![3, 0] : Fin 2 → ZMod 4) = (![0, 1, 3] : Fin 3 → ZMod 4) ∘ ![2, 0] := by
      funext x; fin_cases x <;> rfl
    have h₀ : ([PieceCode.arc (2 : ZMod 4) 0, .arc 3 1, .arc 1 2]).Perm
        [.arc 1 2, .arc 2 0, .arc 3 1] := by decide
    have h₁ := C.contract (![0, 1, 3] : Fin 3 → ZMod 4)
      (by decide) (i := 2) (j := 1) (by decide) (by decide) (![0, 1, 1, 2] : Fin 4 → Fin 3)
      (by decide) (by decide) (![2, 0] : Fin 2 → Fin 3) (by decide)
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))
      [.arc 2 0, .arc 3 1] (by
        simp [wiringPiece_fst, PieceCode.potential]
        ring)
    have h₀' : ([PieceCode.arc (1 : Fin 3) 0, .arc 2 1]).Perm [.arc 2 1, .arc 1 0] := by decide
    have h₂ := C.contract (![2, 0] : Fin 2 → Fin 3)
      (by decide) (i := 1) (j := 2) (by decide) (by decide) (![1, 0, 0] : Fin 3 → Fin 2)
      (by decide) (by decide) (id : Fin 2 → Fin 2) Function.injective_id
      ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))
      [.arc 1 0] (by
        simp [wiringPiece_fst, PieceCode.potential])
    rw [← e₁] at h₁
    exact (((C.perm h₀ _ _).trans h₁).trans (C.perm h₀' _ _)).trans h₂

/-- Move I at a curl in normal position: the edge runs from the dart `Raw.outIndex o c + 1` to the
dart `Raw.outIndex o c + 2` (left curl) or from `Raw.outIndex o c` to `Raw.outIndex o c + 3` (right
curl). -/
private theorem complexEquiv_dartComplex_curl_aux (C : WiringCalculus n) (H : WiringLocality n)
    (hI : WiringCurl n) (D : TangleB.RawPD a b) (o : D.Orientation) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) (c : D.Crossing) (left : Bool)
    (h : D.edge (Sum.inl (c, Raw.outIndex o c + if left then 1 else 0)) =
      Sum.inl (c, Raw.outIndex o c + if left then 2 else 3)) :
    ComplexEquiv (Raw.dartComplex n D o ε)
      (shiftIter 1 (wiringComplex n (Raw.dartCodesErased D o [c])
        (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε))) := by
  -- the four darts of `c` as the variables of the local wiring
  let iν : ZMod 4 → D.Dart := fun r => Sum.inl (c, Raw.outIndex o c + r)
  have hiν : Function.Injective iν := fun r r' hrr' => by
    have := Sum.inl_injective hrr'
    exact add_left_cancel (Prod.ext_iff.1 this).2
  have hedge : D.edge (iν (if left then 1 else 0)) = iν (if left then 2 else 3) := h
  have hout₁ : o.out (iν (if left then 1 else 0)) = true := by
    rw [out_outIndex_add]
    cases left <;> decide
  have hout₂ : o.out (iν (if left then 2 else 3)) = false := by
    rw [out_outIndex_add]
    cases left <;> decide
  -- the crossing `c` with the two ends of the curl as inner darts
  let cs : Fin 1 → D.Crossing := fun _ => c
  have hcs : Function.Injective cs := fun i i' _ => Subsingleton.elim i i'
  let P : Fin 1 × ZMod 4 → Prop := fun x =>
    x.2 = Raw.outIndex o c + (if left then 1 else 0) ∨
      x.2 = Raw.outIndex o c + (if left then 2 else 3)
  have : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ∨ _))
  have hP : ∀ x, P x → ∃ y, P y ∧ D.edge (localDart D cs x) = localDart D cs y := by
    rintro ⟨i, t⟩ (rfl | rfl)
    · exact ⟨(0, _), Or.inr rfl, hedge⟩
    · exact ⟨(0, _), Or.inl rfl, (congrArg D.edge hedge).symm.trans (D.edge_edge _)⟩
  have hstart : (allLocalDarts 1).filter (fun x => P x ∧ o.out (localDart D cs x) = true) =
      [(0, Raw.outIndex o c + if left then 1 else 0)] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
      ((nodup_allLocalDarts 1).filter _) (List.nodup_singleton _)).2 ?_)
    rintro ⟨i, t⟩
    simp only [List.mem_filter, mem_allLocalDarts, true_and, decide_eq_true_eq,
      List.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · exact Prod.ext (Subsingleton.elim _ _) rfl
      · exact absurd (hx.symm.trans hout₂) (by decide)
    · intro hx
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 hx
      exact ⟨Or.inl rfl, hout₁⟩
  -- the two wirings split into the local part and the rest
  have hperm : (Raw.dartCodes D o).Perm
      ([Raw.crossingCode D o c, .arc (iν (if left then 1 else 0)) (iν (if left then 2 else 3))] ++
        restCodes D o cs P) := by
    have := perm_dartCodesErased D o hcs P (es := []) (by simp)
    rw [hstart] at this
    rw [← hedge]
    unfold Raw.dartCodes
    simpa [cs, localDart, iν] using this
  have hperm' : (Raw.dartCodesErased D o [c]).Perm
      (Raw.throughCodes D o c ++
        [.arc (iν (if left then 1 else 0)) (iν (if left then 2 else 3))] ++
        restCodes D o cs P) := by
    have := perm_dartCodesErased D o hcs P (es := [c]) (by simp [cs])
    rw [hstart] at this
    rw [← hedge]
    simpa [cs, localDart, iν] using this
  -- the interface: the two free darts of `c`
  have hjinj : Function.Injective (if left then ![(3 : ZMod 4), 0] else ![2, 1]) := by
    cases left <;> decide
  have hrange : ∀ r : ZMod 4, r ≠ (if left then 1 else 0) → r ≠ (if left then 2 else 3) →
      ∃ x : Fin 2, (if left then ![(3 : ZMod 4), 0] else ![2, 1]) x = r := by
    cases left <;> decide
  have hrest : ∀ p ∈ restCodes D o cs P, ∀ d ∈ p.vars, ∀ v, d = iν v →
      v ∈ Set.range (if left then ![(3 : ZMod 4), 0] else ![2, 1]) := by
    intro p hp d hd v hv
    have hd' := forall_vars_restCodes D o hP p hp d hd
    exact hrange v (fun hv' => hd' (0, _) (Or.inl rfl) (hv.trans (congrArg iν hv')).symm)
      fun hv' => hd' (0, _) (Or.inr rfl) (hv.trans (congrArg iν hv')).symm
  -- the local parts
  have hl₁ : [PieceCode.crossing (Raw.isPositive D o c) (1 : ZMod 4) 0 3 2,
      if left then .arc 1 2 else .arc 0 3].map (PieceCode.map iν) =
      [Raw.crossingCode D o c, .arc (iν (if left then 1 else 0)) (iν (if left then 2 else 3))] := by
    cases left <;> simp [PieceCode.map, Raw.crossingCode, iν]
  have hl₁' : [PieceCode.arc (2 : ZMod 4) 0, .arc 3 1,
      if left then .arc 1 2 else .arc 0 3].map (PieceCode.map iν) =
      Raw.throughCodes D o c ++
        [.arc (iν (if left then 1 else 0)) (iν (if left then 2 else 3))] := by
    cases left <;> simp [PieceCode.map, Raw.throughCodes, iν]
  have hw₁ : (wiringPiece n [PieceCode.crossing (Raw.isPositive D o c) (1 : ZMod 4) 0 3 2,
      if left then .arc 1 2 else .arc 0 3]).1 =
      MvPolynomial.rename (if left then ![(3 : ZMod 4), 0] else ![2, 1])
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1)) := by
    cases left <;> simp [wiringPiece_fst, PieceCode.potential, crossingPotential] <;> ring
  have hw₁' : (wiringPiece n [PieceCode.arc (2 : ZMod 4) 0, .arc 3 1,
      if left then .arc 1 2 else .arc 0 3]).1 =
      MvPolynomial.rename (if left then ![(3 : ZMod 4), 0] else ![2, 1])
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1)) := by
    cases left <;> simp [wiringPiece_fst, PieceCode.potential]
  have hw : (wiringPiece n
      ([PieceCode.crossing (Raw.isPositive D o c) (1 : ZMod 4) 0 3 2,
        if left then .arc 1 2 else .arc 0 3].map (PieceCode.map iν) ++ restCodes D o cs P)).1 =
      MvPolynomial.rename (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε) := by
    rw [hl₁, ← wiringPiece_fst_of_perm hperm]
    exact wiringPiece_dartCodes_fst D o ε hε
  -- locality
  have hloc := H.inner iν hiν (if left then ![(3 : ZMod 4), 0] else ![2, 1]) hjinj
    [PieceCode.crossing (Raw.isPositive D o c) (1 : ZMod 4) 0 3 2,
      if left then .arc 1 2 else .arc 0 3]
    [PieceCode.arc (2 : ZMod 4) 0, .arc 3 1, if left then .arc 1 2 else .arc 0 3]
    (restCodes D o cs P) (Sum.inr : Fin a ⊕ Fin b → D.Dart) Sum.inr_injective hrest
    (fun x v hxv => absurd hxv Sum.inr_ne_inl)
    ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ (n + 1) - MvPolynomial.X 0 ^ (n + 1))
    (boundaryPotential n ε) 1 hw₁ hw₁' hw
    ((hI (Raw.isPositive D o c) left).trans
      ((C.complexEquiv_wiringComplex_curlArcs left).symm.shiftIter 1))
  rw [hl₁, hl₁'] at hloc
  exact ((C.perm hperm _ _).trans hloc).trans ((C.perm hperm' _ _).symm.shiftIter 1)

/-- **Move I.**  At a curl (an edge from a dart of the crossing `c` to the next dart) the
crossing may be replaced by the two arcs through it, at the cost of one shift of the parity. -/
theorem complexEquiv_dartComplex_curl (C : WiringCalculus n) (H : WiringLocality n)
    (hI : WiringCurl n) (D : TangleB.RawPD a b) (o : D.Orientation) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) (c : D.Crossing) (j : ZMod 4)
    (h : D.edge (Sum.inl (c, j)) = Sum.inl (c, j + 1)) :
    ComplexEquiv (Raw.dartComplex n D o ε)
      (shiftIter 1 (wiringComplex n (Raw.dartCodesErased D o [c])
        (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε))) := by
  -- the position of the curl relative to the directions at `c`
  obtain ⟨t, rfl⟩ : ∃ t, j = Raw.outIndex o c + t := ⟨j - Raw.outIndex o c, by ring⟩
  have hout := o.out_edge (Sum.inl (c, Raw.outIndex o c + t))
  rw [h, add_assoc, out_outIndex_add, out_outIndex_add] at hout
  have key : ∀ t : ZMod 4,
      decide (t + 1 = 0 ∨ t + 1 = 1) = !decide (t = 0 ∨ t = 1) → t = 1 ∨ t = 3 := by decide
  rcases key t hout with rfl | rfl
  · refine C.complexEquiv_dartComplex_curl_aux H hI D o ε hε c true ?_
    rw [add_assoc] at h
    exact h
  · refine C.complexEquiv_dartComplex_curl_aux H hI D o ε hε c false ?_
    have h' := congrArg D.edge h
    rw [D.edge_edge, add_assoc, show (3 : ZMod 4) + 1 = 0 from by decide] at h'
    exact h'.symm

end WiringCalculus

end KhovanovRozansky
