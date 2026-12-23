/-
The coloured gl_N invariant and the bracket of Murakami, Ohtsuki and Yamada.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CrossingParity
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant

/-!
# The bracket of Murakami, Ohtsuki and Yamada

The crossing formula of Murakami, Ohtsuki and Yamada replaces a positive crossing of strands of
colours `i ≤ j` by `Σ (-1) ^ (k + (j + 1) i) q ^ (i - k) Γ_k`, the sum over the ladders, and a
negative one by the same sum with `q⁻¹` for `q`.  This gives a bracket of framed links, and the
invariant of links is obtained by taking out the factor `q ^ (i (N - i + 1))` of a positive kink of
colour `i`.

The library's coloured `gl_N` invariant of a diagram is this invariant of the mirror image.  The
signs `(-1) ^ ((j + 1) i)` at the crossings of different colours, which the library leaves out,
cancel, as two colours cross an even number of times.

## Main definitions and results

* `GlFoam.DrawnDiagram.mirror`: the mirror image of a diagram, with
  `GlFoam.DrawnDiagram.resolution_mirror`: it has the same resolutions.
* `GlFoam.DrawnDiagram.moyBracket`, `GlFoam.DrawnDiagram.moyInvariant`: the bracket and the
  invariant by the crossing formula of Murakami, Ohtsuki and Yamada.
* `GlFoam.DrawnDiagram.colouredMOYInvariant_eq_moyInvariant`: the comparison.
-/

namespace GlFoam

/-- Webs with the same segments, in the same order, are equal. -/
theorem PlaneWeb.eq_of_cast {Γ Γ' : PlaneWeb} (h : Γ.numEdges = Γ'.numEdges)
    (ht : ∀ e, Γ.tail e = Γ'.tail (Fin.cast h e)) (hh : ∀ e, Γ.head e = Γ'.head (Fin.cast h e))
    (hk : ∀ e, Γ.thickness e = Γ'.thickness (Fin.cast h e)) : Γ = Γ' := by
  obtain ⟨n, t, s, k, _, _, _, _, _⟩ := Γ
  obtain ⟨n', t', s', k', _, _, _, _, _⟩ := Γ'
  obtain rfl : n = n' := h
  obtain rfl : t = t' := funext ht
  obtain rfl : s = s' := funext hh
  obtain rfl : k = k' := funext hk
  rfl

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The ends of two segments are a set in either order. -/
theorem quad_comm {α : Type*} (a b c d : α) : ({c, d, a, b} : Set α) = {a, b, c, d} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The mirror image of a diagram: at each crossing the segment that passed over passes under. -/
def mirror : DrawnDiagram :=
  { D with
    overEdge := D.underEdge
    underEdge := D.overEdge
    crossing_injective := by
      have h := D.crossing_injective.comp (Equiv.sumComm _ _).injective
      convert h using 1
      ext (c | c) <;> rfl
    crosses := fun c => by
      obtain ⟨h, x, hx, hy⟩ := D.crosses c
      refine ⟨fun h' => h ?_, x, hy, hx⟩
      unfold det2 at h' ⊢
      linarith
    meet := fun e e' h h' => D.meet e e' h fun c =>
      ⟨fun x => (h' c).2 x.symm, fun x => (h' c).1 x.symm⟩
    quad_edge := fun c e h h' => by
      rw [quad_comm]
      exact D.quad_edge c e h' h
    quad_quad := fun c c' h => by
      rw [quad_comm, quad_comm (D.tail (D.overEdge c'))]
      exact D.quad_quad c c' h }

/-- The crossings of the mirror image have the other sign. -/
theorem isPositive_mirror (c : Fin D.numCrossings) :
    D.mirror.IsPositive c ↔ ¬ D.IsPositive c := by
  have h := (D.crosses c).1
  simp only [IsPositive, mirror, det2] at h ⊢
  rcases lt_or_gt_of_ne h with h | h
  · exact iff_of_true (by linarith) (by linarith)
  · exact iff_of_false (by linarith) (not_not.2 h)

theorem crossingSign_mirror (c : Fin D.numCrossings) :
    D.mirror.crossingSign c = -D.crossingSign c := by
  unfold crossingSign
  by_cases h : D.IsPositive c
  · rw [if_pos h, if_neg fun h' => (D.isPositive_mirror c).1 h' h]
  · rw [if_neg h, if_pos ((D.isPositive_mirror c).2 h), neg_neg]

/-- The strands that cross are the same, seen from the lower left and right. -/
theorem leftStrand_mirror (c : Fin D.numCrossings) : D.mirror.leftStrand c = D.leftStrand c := by
  by_cases h : D.IsPositive c
  · exact (if_neg fun h' => (D.isPositive_mirror c).1 h' h).trans (if_pos h).symm
  · exact (if_pos ((D.isPositive_mirror c).2 h)).trans (if_neg h).symm

theorem rightStrand_mirror (c : Fin D.numCrossings) :
    D.mirror.rightStrand c = D.rightStrand c := by
  by_cases h : D.IsPositive c
  · exact (if_neg fun h' => (D.isPositive_mirror c).1 h' h).trans (if_pos h).symm
  · exact (if_pos ((D.isPositive_mirror c).2 h)).trans (if_neg h).symm

theorem leftColour_mirror (c : Fin D.numCrossings) : D.mirror.leftColour c = D.leftColour c :=
  congrArg D.colour (D.leftStrand_mirror c)

theorem rightColour_mirror (c : Fin D.numCrossings) : D.mirror.rightColour c = D.rightColour c :=
  congrArg D.colour (D.rightStrand_mirror c)

/-- A choice of ladders for a diagram is one for its mirror image. -/
noncomputable def mirrorState : D.State ≃ D.mirror.State :=
  Equiv.piCongrRight fun c => finCongr (by rw [leftColour_mirror, rightColour_mirror])

theorem mirrorState_apply (r : D.State) (c : Fin D.numCrossings) :
    (D.mirrorState r c : ℕ) = r c :=
  rfl

theorem node_mirror (c : Fin D.numCrossings) : D.mirror.node c = D.node c := by
  unfold node
  rw [leftStrand_mirror, rightStrand_mirror]
  rfl

theorem pieceTail_mirror (x : D.Piece) : D.mirror.pieceTail x = D.pieceTail x := by
  rcases x with e | ⟨c, i⟩
  · exact Eq.trans (b := D.tail e) rfl rfl
  · exact congrFun (D.node_mirror c) (ladderSource i)

theorem pieceHead_mirror (x : D.Piece) : D.mirror.pieceHead x = D.pieceHead x := by
  rcases x with e | ⟨c, i⟩
  · exact Eq.trans (b := D.head e) rfl rfl
  · exact congrFun (D.node_mirror c) (ladderTarget i)

theorem isPlain_mirror (e : Fin D.numEdges) : D.mirror.IsPlain e ↔ D.IsPlain e :=
  forall_congr' fun _ => and_comm

theorem rung_mirror (r : D.State) (c : Fin D.numCrossings) :
    D.mirror.rung (D.mirrorState r) c = D.rung r c :=
  congrArg₂ (· + ·) (congrArg₂ (· - ·) (D.rightColour_mirror c) (D.leftColour_mirror c))
    (D.mirrorState_apply r c)

theorem pieceThickness_mirror (r : D.State) (x : D.Piece) :
    D.mirror.pieceThickness (D.mirrorState r) x = D.pieceThickness r x := by
  classical
  rcases x with e | ⟨c, i⟩
  · have h (E : DrawnDiagram) (s : E.State) (e : Fin E.numEdges) :
        E.pieceThickness s (.inl e) = if E.IsPlain e then E.colour e else 0 := rfl
    exact (h _ _ _).trans ((if_congr (D.isPlain_mirror e) rfl rfl).trans (h _ _ _).symm)
  · have h (E : DrawnDiagram) (s : E.State) (c : Fin E.numCrossings) :
        E.pieceThickness s (.inr (c, i)) =
          ladderLabel (E.leftColour c) (E.rightColour c) (E.rung s c) i := rfl
    refine (h _ _ _).trans (Eq.trans ?_ (h _ _ _).symm)
    rw [← D.rung_mirror r c, ← D.leftColour_mirror c, ← D.rightColour_mirror c]

theorem present_mirror (r : D.State) : D.mirror.present (D.mirrorState r) = D.present r :=
  Finset.filter_congr fun k _ => not_congr (by
    rw [← D.pieceThickness_mirror r (D.pieceNumber.symm k)]
    rfl)

theorem pieceAt_mirror (r : D.State) (i : Fin (D.mirror.present (D.mirrorState r)).card) :
    D.mirror.pieceAt (D.mirrorState r) i =
      D.pieceAt r (Fin.cast (congrArg Finset.card (D.present_mirror r)) i) := by
  have key : ∀ {m : ℕ} {s t : Finset (Fin m)} (h : s = t) (i : Fin s.card),
      s.orderEmbOfFin rfl i = t.orderEmbOfFin rfl (Fin.cast (congrArg Finset.card h) i) := by
    rintro m s _ rfl i
    rfl
  exact congrArg D.pieceNumber.symm (key (D.present_mirror r) i)

/-- A diagram and its mirror image have the same resolutions. -/
theorem resolution_mirror (r : D.State) :
    D.mirror.resolution (D.mirrorState r) = D.resolution r := by
  refine PlaneWeb.eq_of_cast (congrArg Finset.card (D.present_mirror r)) (fun i => ?_)
    (fun i => ?_) (fun i => ?_)
  · exact (D.pieceTail_mirror _).trans (congrArg D.pieceTail (D.pieceAt_mirror r i))
  · exact (D.pieceHead_mirror _).trans (congrArg D.pieceHead (D.pieceAt_mirror r i))
  · exact (D.pieceThickness_mirror r _).trans
      (congrArg (D.pieceThickness r) (D.pieceAt_mirror r i))

open LaurentPolynomial

/-- The coefficient of the ladder `k` at a crossing of the colours `a` and `b` in the formula of
Murakami, Ohtsuki and Yamada, `ε` being the sign of the crossing: with `i ≤ j` for the two colours
it is `(-1) ^ (k + (j + 1) i) q ^ (ε (i - k))`. -/
noncomputable def moyCoefficient (ε : ℤ) (a b k : ℕ) : LaurentPolynomial ℤ :=
  C ((-1) ^ (k + (max a b + 1) * min a b)) * T (ε * ((min a b : ℕ) - k))

/-- The bracket of Murakami, Ohtsuki and Yamada of a coloured diagram: every crossing is replaced
by the combination of its ladders with their coefficients, and the webs are evaluated. -/
noncomputable def moyBracket (N : ℕ) : LaurentPolynomial ℤ :=
  ∑ r : D.State, (∏ c, moyCoefficient (D.crossingSign c) (D.leftColour c) (D.rightColour c) (r c)) *
    (D.resolution r).moyEvaluation N

/-- What takes the factor `q ^ (ε i (N - i + 1))` of a kink out of a crossing with the sign `ε` of
two strands of one colour `i`.  Crossings of different colours are left alone. -/
noncomputable def kinkCorrection (N : ℕ) (ε : ℤ) (a b : ℕ) : LaurentPolynomial ℤ :=
  if a = b then T (-(ε * (a * (N - a + 1)))) else 1

/-- The invariant of Murakami, Ohtsuki and Yamada of a coloured link: their bracket, with the
factor of a kink taken out at each crossing of two strands of one colour. -/
noncomputable def moyInvariant (N : ℕ) : LaurentPolynomial ℤ :=
  (∏ c, kinkCorrection N (D.crossingSign c) (D.leftColour c) (D.rightColour c)) * D.moyBracket N

/-- The sign that a crossing of different colours has in the formula of Murakami, Ohtsuki and
Yamada, whatever the ladder. -/
def mixedSign (a b : ℕ) : ℤˣ :=
  if a = b then 1 else (-1) ^ ((max a b + 1) * min a b)

/-- These signs cancel, as two colours cross an even number of times. -/
theorem prod_mixedSign : ∏ c, mixedSign (D.leftColour c) (D.rightColour c) = 1 :=
  D.prod_crossings_eq_one (fun a b => (-1) ^ ((max a b + 1) * min a b)) fun a b => by
    rw [max_comm, min_comm]

theorem crossingSign_eq_or (c : Fin D.numCrossings) :
    D.crossingSign c = 1 ∨ D.crossingSign c = -1 := by
  unfold crossingSign
  split_ifs <;> simp

/-- The sign and the power of `q` of a choice of ladders, crossing by crossing. -/
theorem state_coefficient (N : ℕ) (r : D.State) :
    C (((D.stateDegree r).negOnePow : ℤˣ) : ℤ) * T (D.stateShift N r) =
      ∏ c, C ((-1) ^ (r c : ℕ)) * T (D.crossingSign c * (D.baseShift N c + (r c : ℕ))) := by
  rw [stateDegree, stateShift, Int.negOnePow_neg]
  refine Finset.cons_induction (by simp) (fun c s hc ih => ?_) Finset.univ
  rw [Finset.sum_cons, Finset.sum_cons, Finset.prod_cons, ← ih, T_add, Int.negOnePow_add,
    Units.val_mul, C.map_mul]
  have h : (((D.crossingSign c * (r c : ℕ)).negOnePow : ℤˣ) : ℤ) = (-1) ^ (r c : ℕ) := by
    rcases D.crossingSign_eq_or c with h | h <;> simp [h, Int.negOnePow_def]
  rw [h]
  ring

/-- The formula of Murakami, Ohtsuki and Yamada at a crossing of the sign `-ε`, with the factor of
a kink taken out. -/
theorem crossing_coefficient (N : ℕ) (ε : ℤ) (a b k : ℕ) :
    kinkCorrection N (-ε) a b * moyCoefficient (-ε) a b k =
      C (mixedSign a b : ℤ) * (C ((-1) ^ k) * T (ε * ((if a = b then (a : ℤ) * ((N : ℤ) - a)
        else -((min a b : ℕ) : ℤ)) + k))) := by
  unfold kinkCorrection moyCoefficient mixedSign
  split_ifs with h
  · subst h
    have h2 : Even ((a + 1) * a) := by
      rw [mul_comm]
      exact Nat.even_mul_succ_self a
    rw [max_self, min_self, pow_add, h2.neg_one_pow, mul_left_comm, ← T_add]
    simp only [mul_one, Units.val_one, map_one, one_mul]
    congr 2
    ring
  · rw [pow_add, C.map_mul, one_mul]
    push_cast
    rw [show -ε * (min (a : ℤ) b - k) = ε * (-min (a : ℤ) b + k) by ring]
    ring

theorem mirror_coefficient (N : ℕ) (r : D.State) (c : Fin D.numCrossings) :
    kinkCorrection N (D.mirror.crossingSign c) (D.mirror.leftColour c) (D.mirror.rightColour c) *
        moyCoefficient (D.mirror.crossingSign c) (D.mirror.leftColour c)
          (D.mirror.rightColour c) (D.mirrorState r c) =
      C (mixedSign (D.leftColour c) (D.rightColour c) : ℤ) *
      (C ((-1) ^ (r c : ℕ)) * T (D.crossingSign c * (D.baseShift N c + (r c : ℕ)))) := by
  have key : ∀ {ε : ℤ} {a b k : ℕ}, ε = -D.crossingSign c → a = D.leftColour c →
      b = D.rightColour c → k = r c → kinkCorrection N ε a b * moyCoefficient ε a b k =
        C (mixedSign (D.leftColour c) (D.rightColour c) : ℤ) *
        (C ((-1) ^ (r c : ℕ)) * T (D.crossingSign c * (D.baseShift N c + (r c : ℕ)))) := by
    rintro _ _ _ _ rfl rfl rfl rfl
    exact crossing_coefficient _ _ _ _ _
  exact key (D.crossingSign_mirror c) (D.leftColour_mirror c) (D.rightColour_mirror c)
    (D.mirrorState_apply r c)

/-- The coloured `gl_N` invariant of a diagram is the invariant of Murakami, Ohtsuki and Yamada of
its mirror image. -/
theorem colouredMOYInvariant_eq_moyInvariant (N : ℕ) :
    D.colouredMOYInvariant N = D.mirror.moyInvariant N := by
  rw [colouredMOYInvariant, moyInvariant, moyBracket, Finset.mul_sum, ← D.mirrorState.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [resolution_mirror, ← mul_assoc, ← Finset.prod_mul_distrib, D.state_coefficient N r]
  congr 1
  refine Eq.trans ?_ (Finset.prod_congr rfl fun c _ => D.mirror_coefficient N r c).symm
  have h := congrArg (fun u : ℤˣ => C (u : ℤ)) D.prod_mixedSign
  simp only [Units.coe_prod, map_prod, Units.val_one, map_one] at h
  have e (f g : Fin D.numCrossings → LaurentPolynomial ℤ) (hf : ∏ c, f c = 1) :
      ∏ c, g c = ∏ c, f c * g c := by
    rw [Finset.prod_mul_distrib, hf, one_mul]
  exact e _ _ h

end DrawnDiagram

end GlFoam
