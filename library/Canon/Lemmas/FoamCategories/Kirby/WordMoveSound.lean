/-
Moves of planar words keep the bracket up to homotopy and a shift by half the lost crossings.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.LetterMoves
import Canon.Lemmas.BarNatan.JonesWenzl.FarCommutation
import Canon.Lemmas.FoamCategories.Kirby.PlanarExchange
import Canon.Lemmas.FoamCategories.Kirby.ShiftLaws
import Canon.Lemmas.FoamCategories.Kirby.WordMoves

/-!
# Moves of planar words keep the bracket

The bracket of a word put on top of another is the stack of their brackets.  Words related by a
move have brackets that are homotopy equivalent once both degrees are moved by half the
difference of their numbers of crossings.

## Main results

* `FoamCat.isShiftEquiv_wordComplex_append`: the bracket of two words.
* `FoamCat.nonempty_stackComplex_farCup`: a crossing passes a cup on other strands.
* `FoamCat.WordMove.exists_isShiftEquiv`: **moves keep the bracket**.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram skipTwo skipTwo_val)
open PlanarPiece (place ins outs)

variable {k : Type} [CommRing k] {n : ℕ}

/-- A cup elsewhere leaves two neighbouring strands straight. -/
theorem isStraightAt_cupAt {i j j' : ℕ} (hi : i ≤ n) (hj : j + 1 < n)
    (h : (j + 1 < i ∧ j' = j) ∨ (i ≤ j ∧ j' = j + 2)) :
    IsStraightAt (Smoothing.ofDiagram (Diagram.cupAt i hi)).aroundHole j j' where
  lt_bottom := hj
  lt_top := by omega
  left := by
    refine congrArg Sum.inl (congrArg (boundaryEquiv n (n + 2)) ?_)
    rw [Equiv.symm_apply_apply]
    refine congrArg Sum.inr (Fin.ext ?_)
    change (skipTwo i (⟨j, by omega⟩ : Fin n) : ℕ) = j'
    rw [skipTwo_val]
    dsimp only
    split_ifs <;> omega
  right := by
    refine congrArg Sum.inl (congrArg (boundaryEquiv n (n + 2)) ?_)
    rw [Equiv.symm_apply_apply]
    refine congrArg Sum.inr (Fin.ext ?_)
    change (skipTwo i (⟨j + 1, hj⟩ : Fin n) : ℕ) = j' + 1
    rw [skipTwo_val]
    dsimp only
    split_ifs <;> omega

/-- **A crossing passes a cup on other strands.** -/
theorem nonempty_stackComplex_farCup {i j j' : ℕ} (hi : i ≤ n) (hj : j + 1 < n)
    (hj' : j' + 1 < n + 2) (h : (j + 1 < i ∧ j' = j) ∨ (i ≤ j ∧ j' = j + 2)) (o : Bool) (s : ℤ)
    {p q : ℤ} (hpq : (ComplexShape.up ℤ).Rel p q) (r t : ℤ) :
    Nonempty ((TangleKom.stack (⟨signedCrossing k j' hj' o s hpq, boundedAbove_twoTermOf _ hpq⟩ :
          TangleKom k (n + 2 + (n + 2)))
          (TangleKom.single (Smoothing.ofDiagram (Diagram.cupAt i hi)) r t)).1 ≅
        ((TangleKom.single (k := k) (Smoothing.ofDiagram (Diagram.cupAt i hi)) r t).stack
          ⟨signedCrossing k j hj o s hpq, boundedAbove_twoTermOf _ hpq⟩).1) := by
  let O := Smoothing.ofDiagram (Diagram.cupAt i hi)
  have : IsEmpty O.Loop := inferInstanceAs (IsEmpty (Fin 0))
  have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  obtain ⟨e⟩ := nonempty_stackComplex_slide hc (isStraightAt_cupAt hi hj h)
    O.aroundHole_isDrawable (twoTermOf (holeEdge k o s 0) hpq) (boundedAbove_twoTermOf _ hpq)
    (oneSummand _ r (ShiftedDotted.of k (Smoothing.circles 0) t)) (boundedAbove_oneSummand r _)
  obtain ⟨ej⟩ := nonempty_mapped_holeEdge_iso (R := k) hc j hj o s hpq
  obtain ⟨ej'⟩ := nonempty_mapped_holeEdge_iso (R := k) hc j' hj' o s hpq
  let eC := mapOneSummandIso (sh := ComplexShape.up ℤ)
      (oneHoleOp O.aroundHole O.aroundHole_isDrawable) r
      (ShiftedDotted.of k (Smoothing.circles 0) t) ≪≫
    oneSummandMapIso r (intoHoleEmptyIso (R := k) O t)
  exact ⟨(stackComplexMapIso hc _ _ (boundedAbove_twoTermOf _ hpq) (boundedAbove_oneSummand r _)
      ej' eC).symm ≪≫ e ≪≫
    stackComplexMapIso hc _ _ (boundedAbove_oneSummand r _) (boundedAbove_twoTermOf _ hpq) eC ej⟩

/-- The stack of two smoothings of diagrams is the smoothing of their composite. -/
theorem nonempty_stack_single {a b c : ℕ} {D : Diagram b c} {E : Diagram a b} {P : Diagram a c}
    (h : E.comp D = P) (hl : E.loops D = 0) :
    Nonempty (((TangleKom.single (k := k) (Smoothing.ofDiagram D) 0 0).stack
        (TangleKom.single (Smoothing.ofDiagram E) 0 0)).1 ≅
      (TangleKom.single (k := k) (Smoothing.ofDiagram P) 0 0).1) := by
  obtain ⟨e⟩ := nonempty_stack_oneSummand (sh := ComplexShape.up ℤ) (Or.inl rfl) 0 0
    (ShiftedDotted.of k (Smoothing.ofDiagram D) 0) (ShiftedDotted.of k (Smoothing.ofDiagram E) 0)
  have hd := stackObj_of_diagrams (R := k)
    (X := ShiftedDotted.of k (Smoothing.ofDiagram D) 0)
    (Y := ShiftedDotted.of k (Smoothing.ofDiagram E) 0)
    ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩
    ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩ ⟨h, hl⟩
  exact ⟨e ≪≫ oneSummandMapIso _ (ShiftedDotted.isoOfDiagram _ _
    (hd.1.trans (Smoothing.toDiagram_ofDiagram _).symm)
    (hd.2.trans (Smoothing.loopCount_ofDiagram _).symm)
    (by simp [shift_stackObj, ShiftedDotted.shift_of]))⟩

/-- **The bracket of two words**, one on top of the other. -/
theorem isShiftEquiv_wordComplex_append : ∀ (n : ℕ) (v w : List PlanarPiece),
    IsShiftEquiv k 0 (wordComplex k n (v ++ w))
      ((wordComplex k (wordAfter n v) w).stack (wordComplex k n v))
  | _, [], w => .of_iso (stackUnitBelowIso _).symm
  | n, p :: v, w => by
    have h₁ := IsShiftEquiv.stack (d := 0) (d' := 0) (Y := pieceComplex k n p)
      (Y' := pieceComplex k n p) rfl (isShiftEquiv_wordComplex_append (p.after n) v w)
      (.of_iso (Iso.refl _))
    have e : (((wordComplex k (wordAfter (p.after n) v) w).stack
          (wordComplex k (p.after n) v)).stack (pieceComplex k n p)).1 ≅
        ((wordComplex k (wordAfter (p.after n) v) w).stack
          ((wordComplex k (p.after n) v).stack (pieceComplex k n p))).1 :=
      (stackComplexAssocIso (Or.inl rfl) (wordComplex k (wordAfter (p.after n) v) w).2
        (wordComplex k (p.after n) v).2 (pieceComplex k n p).2).symm
    exact h₁.trans (.of_iso e)

/-- The bracket of two pieces. -/
theorem isShiftEquiv_pair (n : ℕ) (p q : PlanarPiece) :
    IsShiftEquiv k 0 (wordComplex k n [p, q])
      ((pieceComplex k (p.after n) q).stack (pieceComplex k n p)) :=
  .of_iso (stackMapIso (stackUnitAboveIso _) (Iso.refl _))

/-- The bracket of three pieces, the two upper ones first. -/
theorem isShiftEquiv_triple (n : ℕ) (p q s : PlanarPiece) :
    IsShiftEquiv k 0 (wordComplex k n [p, q, s])
      (((pieceComplex k (q.after (p.after n)) s).stack (pieceComplex k (p.after n) q)).stack
        (pieceComplex k n p)) :=
  .of_iso (stackMapIso (stackMapIso (stackUnitAboveIso _) (Iso.refl _)) (Iso.refl _))

/-- Two pairs of pieces with isomorphic stacks. -/
theorem isShiftEquiv_of_pair_iso {n : ℕ} {p q p' q' : PlanarPiece}
    (hb : q'.after (p'.after n) = q.after (p.after n))
    (e : Nonempty (((pieceComplex k (p.after n) q).stack (pieceComplex k n p)).1 ≅
      (castTop hb ((pieceComplex k (p'.after n) q').stack (pieceComplex k n p'))).1)) :
    IsShiftEquiv k 0 (wordComplex k n [p, q]) (wordComplex k n [p', q']) := by
  have h₁ : IsShiftEquiv k 0 ((pieceComplex k (p.after n) q).stack (pieceComplex k n p))
      (castTop hb ((pieceComplex k (p'.after n) q').stack (pieceComplex k n p'))) :=
    e.elim fun e => .of_iso e
  have h₂ : ∀ {b b' : ℕ} (h : b' = b) (X : TangleKom k (n + b')),
      IsShiftEquiv k 0 (castTop h X) X := by
    rintro b b' rfl X
    exact .of_iso (Iso.refl _)
  simpa using (isShiftEquiv_pair n p q).trans (h₁.trans ((h₂ hb _).trans
    (isShiftEquiv_pair n p' q').symm))

/-- The bracket of a cap. -/
theorem pieceComplex_cap {i : ℕ} (h : i ≤ n) :
    pieceComplex k (n + 2) (.cap i) =
      TangleKom.single (Smoothing.ofDiagram (Diagram.capAt i h)) 0 0 :=
  dif_pos (show i + 1 < n + 2 by omega)

/-- The bracket of a cup. -/
theorem pieceComplex_cup {i : ℕ} (h : i ≤ n) :
    pieceComplex k n (.cup i) = TangleKom.single (Smoothing.ofDiagram (Diagram.cupAt i h)) 0 0 :=
  dif_pos h

/-- The bracket of a crossing. -/
theorem pieceComplex_cross {i : ℕ} (o : Bool) (h : i + 1 < n) :
    pieceComplex k n (.cross i o) =
      ⟨signedCrossing k i h (!o) 0 (show (ComplexShape.up ℤ).Rel 0 1 by simp),
        boundedAbove_twoTermOf _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)⟩ :=
  dif_pos h

/-- **Pieces on disjoint strands exchange.** -/
theorem isShiftEquiv_exchange (p q : PlanarPiece) (h : p.place + p.ins + (q.place + q.ins) ≤ n) :
    IsShiftEquiv k 0 (wordComplex k n [p, q.move (p.place + p.outs)])
      (wordComplex k n [q.move (p.place + p.ins), p]) := by
  have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  rcases p with a | a | ⟨a, o⟩ <;> rcases q with b | b | ⟨b, o'⟩ <;>
    simp only [PlanarPiece.move, place, ins, outs, Nat.add_zero] at h ⊢
  · -- two cups
    refine isShiftEquiv_of_pair_iso rfl ?_
    show Nonempty (((pieceComplex k (n + 2) (.cup (a + 2 + b))).stack
      (pieceComplex k (n) (.cup a))).1 ≅ ((pieceComplex k (n + 2) (.cup a)).stack
      (pieceComplex k (n) (.cup (a + b)))).1)
    rw [pieceComplex_cup (show a ≤ n by omega), pieceComplex_cup (show a + 2 + b ≤ n + 2 by omega),
      pieceComplex_cup (show a + b ≤ n by omega), pieceComplex_cup (show a ≤ n + 2 by omega)]
    obtain ⟨h₁, h₂, h₃⟩ := cupAt_comp_cupAt (n := n) (Nat.le_add_right a b) (by omega)
    simp only [Nat.add_right_comm a b 2] at h₁ h₂ h₃
    obtain ⟨e⟩ := nonempty_stack_single (k := k) rfl h₃
    obtain ⟨f⟩ := nonempty_stack_single (k := k) h₁ h₂
    exact ⟨e ≪≫ f.symm⟩
  · -- a cup and a cap
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine isShiftEquiv_of_pair_iso rfl ?_
    show Nonempty (((pieceComplex k (m + 4) (.cap (a + 2 + b))).stack
      (pieceComplex k (m + 2) (.cup a))).1 ≅ ((pieceComplex k (m) (.cup a)).stack
      (pieceComplex k (m + 2) (.cap (a + b)))).1)
    rw [pieceComplex_cup (show a ≤ m + 2 by omega),
      pieceComplex_cap (show a + 2 + b ≤ m + 2 by omega),
      pieceComplex_cap (show a + b ≤ m by omega), pieceComplex_cup (show a ≤ m by omega)]
    obtain ⟨h₁, h₂, h₃⟩ := cupAt_comp_capAt_of_le (n := m) (Nat.le_add_right a b) (by omega)
    simp only [Nat.add_right_comm a b 2] at h₁ h₂ h₃
    obtain ⟨e⟩ := nonempty_stack_single (k := k) h₁.symm h₃
    obtain ⟨f⟩ := nonempty_stack_single (k := k) rfl h₂
    exact ⟨e ≪≫ f.symm⟩
  · -- a cup and a crossing
    refine isShiftEquiv_of_pair_iso rfl ?_
    show Nonempty (((pieceComplex k (n + 2) (.cross (a + 2 + b) o')).stack
      (pieceComplex k (n) (.cup a))).1 ≅ ((pieceComplex k (n) (.cup a)).stack
      (pieceComplex k (n) (.cross (a + b) o'))).1)
    rw [pieceComplex_cup (show a ≤ n by omega),
      pieceComplex_cross o' (show a + 2 + b + 1 < n + 2 by omega),
      pieceComplex_cross o' (show a + b + 1 < n by omega)]
    exact nonempty_stackComplex_farCup (by omega) (by omega) (by omega) (by omega) _ _ _ 0 0
  · -- a cap and a cup
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine isShiftEquiv_of_pair_iso rfl ?_
    show Nonempty (((pieceComplex k (m) (.cup (a + b))).stack
      (pieceComplex k (m + 2) (.cap a))).1 ≅ ((pieceComplex k (m + 4) (.cap a)).stack
      (pieceComplex k (m + 2) (.cup (a + 2 + b)))).1)
    rw [pieceComplex_cap (show a ≤ m by omega), pieceComplex_cup (show a + b ≤ m by omega),
      pieceComplex_cup (show a + 2 + b ≤ m + 2 by omega),
      pieceComplex_cap (show a ≤ m + 2 by omega)]
    obtain ⟨h₁, h₂, h₃⟩ := capAt_comp_cupAt_of_le (n := m) (Nat.le_add_right a b) (by omega)
    simp only [Nat.add_right_comm a b 2] at h₁ h₂ h₃
    obtain ⟨e⟩ := nonempty_stack_single (k := k) h₁ h₂
    obtain ⟨f⟩ := nonempty_stack_single (k := k) rfl h₃
    exact ⟨e ≪≫ f.symm⟩
  · -- two caps
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    refine isShiftEquiv_of_pair_iso rfl ?_
    show Nonempty (((pieceComplex k (m + 2) (.cap (a + b))).stack
      (pieceComplex k (m + 4) (.cap a))).1 ≅ ((pieceComplex k (m + 2) (.cap a)).stack
      (pieceComplex k (m + 4) (.cap (a + 2 + b)))).1)
    rw [pieceComplex_cap (show a ≤ m + 2 by omega), pieceComplex_cap (show a + b ≤ m by omega),

      pieceComplex_cap (show a + 2 + b ≤ m + 2 by omega), pieceComplex_cap (show a ≤ m by omega)]
    obtain ⟨h₁, h₂, h₃⟩ := capAt_comp_capAt (n := m) (Nat.le_add_right a b) (by omega)
    simp only [Nat.add_right_comm a b 2] at h₁ h₂ h₃
    obtain ⟨e⟩ := nonempty_stack_single (k := k) h₁ h₂
    obtain ⟨f⟩ := nonempty_stack_single (k := k) rfl h₃
    exact ⟨e ≪≫ f.symm⟩
  · -- a cap and a crossing
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine isShiftEquiv_of_pair_iso rfl ?_
    show Nonempty (((pieceComplex k (m) (.cross (a + b) o')).stack
      (pieceComplex k (m + 2) (.cap a))).1 ≅ ((pieceComplex k (m + 2) (.cap a)).stack
      (pieceComplex k (m + 2) (.cross (a + 2 + b) o'))).1)
    rw [pieceComplex_cap (show a ≤ m by omega), pieceComplex_cross o' (show a + b + 1 < m by omega),
      pieceComplex_cross o' (show a + 2 + b + 1 < m + 2 by omega)]
    obtain ⟨e⟩ := nonempty_stackComplex_farCap (R := k) (n := m + 2) hc (i := a) (j := a + 2 + b)
      (j' := a + b) (by omega) (by omega) (by omega) (by omega) (!o') 0
      (show (ComplexShape.up ℤ).Rel 0 1 by simp) 0 0 (boundedAbove_twoTermOf _ h01)
      (boundedAbove_twoTermOf _ h01)
    exact ⟨e.symm⟩
  · -- a crossing and a cup
    refine isShiftEquiv_of_pair_iso rfl ?_
    show Nonempty (((pieceComplex k (n) (.cup (a + 2 + b))).stack
      (pieceComplex k (n) (.cross a o))).1 ≅ ((pieceComplex k (n + 2) (.cross a o)).stack
      (pieceComplex k (n) (.cup (a + 2 + b)))).1)
    rw [pieceComplex_cross o (show a + 1 < n by omega),
      pieceComplex_cup (show a + 2 + b ≤ n by omega),
      pieceComplex_cross o (show a + 1 < n + 2 by omega)]
    obtain ⟨e⟩ := nonempty_stackComplex_farCup (k := k) (n := n) (i := a + 2 + b) (j := a) (j' := a)
      (by omega) (by omega) (by omega) (by omega) (!o) 0
      (show (ComplexShape.up ℤ).Rel 0 1 by simp) 0 0
    exact ⟨e.symm⟩
  · -- a crossing and a cap
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine isShiftEquiv_of_pair_iso rfl ?_
    show Nonempty (((pieceComplex k (m + 2) (.cap (a + 2 + b))).stack
      (pieceComplex k (m + 2) (.cross a o))).1 ≅ ((pieceComplex k (m) (.cross a o)).stack
      (pieceComplex k (m + 2) (.cap (a + 2 + b)))).1)
    rw [pieceComplex_cross o (show a + 1 < m + 2 by omega),
      pieceComplex_cap (show a + 2 + b ≤ m by omega),
      pieceComplex_cross o (show a + 1 < m by omega)]
    exact nonempty_stackComplex_farCap (R := k) (n := m + 2) hc (by omega) (by omega) (by omega)
      (by omega) (!o) 0 (show (ComplexShape.up ℤ).Rel 0 1 by simp) 0 0
      (boundedAbove_twoTermOf _ h01) (boundedAbove_twoTermOf _ h01)
  · -- two crossings
    refine isShiftEquiv_of_pair_iso rfl ?_
    show Nonempty (((pieceComplex k (n) (.cross (a + 2 + b) o')).stack
      (pieceComplex k (n) (.cross a o))).1 ≅ ((pieceComplex k (n) (.cross a o)).stack
      (pieceComplex k (n) (.cross (a + 2 + b) o'))).1)
    rw [pieceComplex_cross o (show a + 1 < n by omega),
      pieceComplex_cross o' (show a + 2 + b + 1 < n by omega)]
    exact nonempty_stackComplex_far (R := k) hc (by omega) (by omega) (by omega) _ _ 0 0 h01 h01
      (boundedAbove_twoTermOf _ h01) (boundedAbove_twoTermOf _ h01)

/-- **A cap passes two crossings.** -/
theorem isShiftEquiv_pairCap {i j : ℕ} (o : Bool) (hij : j + 1 = i ∨ i + 1 = j) (hi : i + 1 < n)
    (hj : j + 1 < n) :
    IsShiftEquiv k 1 (wordComplex k n [.cross i o, .cross j o, .cap i])
      (wordComplex k n [.cap j]) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have hb := fun (i : ℕ) (hi : i + 1 < m + 2) =>
    boundedAbove_twoTermOf (crossingEdge k i hi (!o) 0) h01
  obtain ⟨E⟩ := nonempty_pairMove_oneSummand (R := k) (n := m + 2) hc (!o) 0 h01 hi hj hij
    (hb i hi) (hb j hj) (d := 1) (v := 1) (by norm_num) (by norm_num)
  refine (zero_add (1 : ℤ)) ▸ (isShiftEquiv_triple (m + 2) _ _ _).trans ?_
  show IsShiftEquiv k 1 (((pieceComplex k (m + 2) (.cap i)).stack
    (pieceComplex k (m + 2) (.cross j o))).stack (pieceComplex k (m + 2) (.cross i o)))
      (wordComplex k (m + 2) [.cap j])
  have α := (stackComplexAssocIso hc (boundedAbove_oneSummand 0 (capObj k i hi 0)) (hb j hj)
    (hb i hi)).symm
  have β : oneSummand (ComplexShape.up ℤ) 1 (capObj k j hj 1) ≅
      ((pieceComplex k (m + 2) (.cap j)).shift 1 1).1 :=
    eqToIso (by rw [add_zero]; rfl) ≪≫ (shiftSingleIso (k := k) _ 1 1 0 0).symm ≪≫
      shiftMapIso (eqToIso (congrArg Subtype.val (pieceComplex_cap (k := k)
        (show j ≤ m by omega)).symm)) 1 1
  have γ := shiftMapIso (stackUnitAboveIso (pieceComplex k (m + 2) (.cap j))).symm 1 1
  rw [pieceComplex_cap (show i ≤ m by omega), pieceComplex_cross o hi, pieceComplex_cross o hj]
  exact ⟨rfl, ⟨(HomotopyEquiv.ofIso α).trans (E.trans (HomotopyEquiv.ofIso (β ≪≫ γ)))⟩⟩

/-- **A cup passes two crossings.** -/
theorem isShiftEquiv_pairCup {i j : ℕ} (o : Bool) (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ n)
    (hj : j ≤ n) :
    IsShiftEquiv k 1 (wordComplex k n [.cup i, .cross j o, .cross i o])
      (wordComplex k n [.cup j]) := by
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  obtain ⟨E⟩ := nonempty_cup_pairMove (R := k) (N := n + 2) (show i + 1 < n + 2 by omega)
    (show j + 1 < n + 2 by omega) hij (!o) 0 h01 (d := 1) (v := 1) (by norm_num) (by norm_num)
  refine (zero_add (1 : ℤ)) ▸ (isShiftEquiv_triple n _ _ _).trans ?_
  show IsShiftEquiv k 1 (((pieceComplex k (n + 2) (.cross i o)).stack
    (pieceComplex k (n + 2) (.cross j o))).stack (pieceComplex k n (.cup i)))
      (wordComplex k n [.cup j])
  have β : oneSummand (ComplexShape.up ℤ) 1 (cupObj k j (show j + 1 < n + 2 by omega) 1) ≅
      ((pieceComplex k n (.cup j)).shift 1 1).1 :=
    eqToIso (by rw [add_zero]; rfl) ≪≫ (shiftSingleIso (k := k) _ 1 1 0 0).symm ≪≫
      shiftMapIso (eqToIso (congrArg Subtype.val (pieceComplex_cup (k := k) hj).symm)) 1 1
  have γ := shiftMapIso (stackUnitAboveIso (pieceComplex k n (.cup j))).symm 1 1
  rw [pieceComplex_cup hi, pieceComplex_cross o (show i + 1 < n + 2 by omega),
    pieceComplex_cross o (show j + 1 < n + 2 by omega)]
  exact ⟨rfl, ⟨E.trans (HomotopyEquiv.ofIso (β ≪≫ γ))⟩⟩

/-- **A zigzag straightens.** -/
theorem isShiftEquiv_zigzag {i j : ℕ} (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ n) (hj : j ≤ n) :
    IsShiftEquiv k 0 (wordComplex k n [.cup j, .cap i]) (wordComplex k n []) := by
  obtain ⟨h₁, h₂⟩ := cupAt_comp_capAt hi hj hij
  obtain ⟨e⟩ := nonempty_stack_single (k := k) h₁ h₂
  refine (zero_add (0 : ℤ)) ▸ (isShiftEquiv_pair n _ _).trans ?_
  show IsShiftEquiv k 0 ((pieceComplex k (n + 2) (.cap i)).stack (pieceComplex k n (.cup j)))
      (wordComplex k n [])
  rw [pieceComplex_cup hj, pieceComplex_cap hi]
  exact .of_iso e

/-- A word put on top of equivalent words. -/
theorem IsShiftEquiv.stack_word {d : ℤ} (v : List PlanarPiece) : ∀ {b b' : ℕ}
    {Y : TangleKom k (n + b)} {Y' : TangleKom k (n + b')}, IsShiftEquiv k d Y Y' →
      IsShiftEquiv k d ((wordComplex k b v).stack Y) ((wordComplex k b' v).stack Y') := by
  intro b b' Y Y' h
  obtain ⟨rfl, -⟩ := id h
  simpa using IsShiftEquiv.stack rfl (.of_iso (Iso.refl (wordComplex k b' v).1)) h

/-- **Moves keep the bracket**, moved in both degrees by half the crossings lost. -/
theorem WordMove.exists_isShiftEquiv {n : ℕ} {w w' : List PlanarPiece} (h : WordMove n w w') :
    ∃ d : ℤ, (wordCrossings w : ℤ) = wordCrossings w' + 2 * d ∧
      IsShiftEquiv k d (wordComplex k n w) (wordComplex k n w') := by
  induction h with
  | exchange p q h =>
    exact ⟨0, by simp [add_comm], isShiftEquiv_exchange p q h⟩
  | pairCap o hij hi hj => exact ⟨1, rfl, isShiftEquiv_pairCap o hij hi hj⟩
  | pairCup o hij hi hj => exact ⟨1, rfl, isShiftEquiv_pairCup o hij hi hj⟩
  | zigzag hij hi hj => exact ⟨0, rfl, isShiftEquiv_zigzag hij hi hj⟩
  | refl => exact ⟨0, by simp, .of_iso (Iso.refl _)⟩
  | symm _ ih =>
    obtain ⟨d, hd, e⟩ := ih
    exact ⟨-d, by omega, e.symm⟩
  | trans _ _ ih ih' =>
    obtain ⟨d, hd, e⟩ := ih
    obtain ⟨d', hd', e'⟩ := ih'
    exact ⟨d + d', by omega, e.trans e'⟩
  | @cons n p w w' _ _ ih =>
    obtain ⟨d, hd, e⟩ := ih
    refine ⟨d, by simp only [wordCrossings_cons]; omega, ?_⟩
    exact (add_zero d) ▸ IsShiftEquiv.stack (Y := pieceComplex k n p)
      (Y' := pieceComplex k n p) rfl e (.of_iso (Iso.refl _))
  | @append n w w' v _ ih =>
    obtain ⟨d, hd, e⟩ := ih
    refine ⟨d, by simp only [wordCrossings_append]; omega, ?_⟩
    simpa using ((isShiftEquiv_wordComplex_append n w v).trans (e.stack_word v)).trans
      (isShiftEquiv_wordComplex_append n w' v).symm

end FoamCat

end
