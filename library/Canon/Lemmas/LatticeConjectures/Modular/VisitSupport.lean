import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.FusionTheory.WalkerWang.VisitMatrix

/-!
# The support of the matrix of a visit

The steps of a visit take the end from the left of its edge at the entry, seen along the
branching, to the left of the edge at the exit. A non-zero entry of their matrix keeps the labels
outside the end, and its junctions fit the state as soon as the visit slides round a corner. A
turn slides round none: it changes neither the state nor the junction.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.IsEndWalk`: the positions of the end along a list of steps.

## Main results

* `LatticeConjectures.PlaquetteCurves.visitSteps_isEndWalk`.
* `LatticeConjectures.PlaquetteCurves.fits_of_visitMatrix_ne_zero`.
* `LatticeConjectures.PlaquetteCurves.stateLabel_eq_of_visitMatrix_ne_zero`.
-/

open CombinatorialMapB FusionTheory

namespace LatticeConjectures.PlaquetteCurves

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P}
  {T : FusionTheory M} {B : T.Braiding} {b : {dir : E → D // Γ.IsBranching dir}}

omit [DecidableEq D] in
/-- The steps take the end from the first position to the second, a position being a dart and
whether the end is to its left, seen from the vertex: a slide leads from the left of a dart to the
right of the next one, a swing from the right to the left, a turn stays. -/
def IsEndWalk (Γ : CombinatorialMapB D V E F) : D × Bool → D × Bool → List (LoopStep D) → Prop
  | P, Q, [] => P = Q
  | P, Q, Sum.inl (Sum.inl d) :: l => P = (d, true) ∧ IsEndWalk Γ (Γ.rot d, false) Q l
  | P, Q, Sum.inl (Sum.inr (d, _, _)) :: l => P = (d, false) ∧ IsEndWalk Γ (d, true) Q l
  | P, Q, Sum.inr (Sum.inl _) :: l => IsEndWalk Γ P Q l
  | _, _, Sum.inr (Sum.inr _) :: _ => False

omit [DecidableEq D] in
/-- Walks of the end that follow each other make one. -/
theorem IsEndWalk.append : ∀ {l l' : List (LoopStep D)} {P Q R : D × Bool},
    IsEndWalk Γ P Q l → IsEndWalk Γ Q R l' → IsEndWalk Γ P R (l ++ l')
  | [], _, P, Q, _, h, h' => by rwa [show P = Q from h]
  | Sum.inl (Sum.inl _) :: _, _, _, _, _, h, h' => ⟨h.1, IsEndWalk.append h.2 h'⟩
  | Sum.inl (Sum.inr (_, _, _)) :: _, _, _, _, _, h, h' => ⟨h.1, IsEndWalk.append h.2 h'⟩
  | Sum.inr (Sum.inl _) :: l, _, P, Q, _, h, h' => IsEndWalk.append (l := l) h h'
  | Sum.inr (Sum.inr _) :: _, _, _, _, _, h, _ => h.elim

variable (L b) in
/-- Whether the end, at a point on the middle of an edge or on a corner, is to the left of the
dart of the point, seen from its vertex. -/
def sideOfEnd (x : Γ.SidePoint L.mid L.corner) : Bool :=
  x.2.1 || decide (b.1 (Γ.edge x.1) = x.1)

variable (hΓ : Γ.IsTrivalent)
include hΓ

/-- The steps along a chord, from its end before to its end after. -/
theorem chordSteps_isEndWalk (x y : Γ.SidePoint L.mid L.corner) (hv : Γ.vert y.1 = Γ.vert x.1) :
    IsEndWalk Γ (x.1, L.sideOfEnd b x) (y.1, L.sideOfEnd b y) (L.chordSteps b x y) := by
  have hk : (Γ.rot ^ legsPassed x y) x.1 = y.1 := hΓ.rot_pow_legsPassed hv
  have hle : legsPassed x y ≤ 3 := by
    unfold legsPassed
    split_ifs <;> omega
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  have h0 : legsPassed (⟨dx, cx, tx, ix⟩ : Γ.SidePoint L.mid L.corner) ⟨dy, cy, ty, iy⟩ = 0 →
      ¬(cx = true ∧ cy = false) := by
    rintro h ⟨rfl, rfl⟩
    unfold legsPassed at h
    split_ifs at h with h1 h2
    exact h2 (Prod.Lex.toLex_lt_toLex.2 (Or.inl Bool.false_lt_true))
  unfold chordSteps sideOfEnd
  obtain ⟨k, hkdef⟩ : ∃ k, k = legsPassed (⟨dx, cx, tx, ix⟩ : Γ.SidePoint L.mid L.corner)
      ⟨dy, cy, ty, iy⟩ := ⟨_, rfl⟩
  rw [← hkdef] at hk hle h0 ⊢
  dsimp only at hk ⊢
  interval_cases k
  · rw [pow_zero, Equiv.Perm.one_apply] at hk
    subst hk
    cases cx <;> cases cy
    · by_cases ho : b.1 (Γ.edge dx) = dx <;> simp [IsEndWalk, ho]
    · by_cases ho : b.1 (Γ.edge dx) = dx <;> simp [IsEndWalk, ho]
    · exact absurd ⟨rfl, rfl⟩ (h0 rfl)
    · simp [IsEndWalk]
  all_goals
    clear hkdef h0
    cases cx <;> cases cy <;>
      by_cases ho : b.1 (Γ.edge dx) = dx <;> by_cases ho' : b.1 (Γ.edge dy) = dy <;>
      simp_all [IsEndWalk, List.range_succ, pow_succ', Equiv.Perm.mul_apply]

/-- The steps of a visit take the end from the left of the edge of the entry to the left of the
edge of the exit, both seen along the branching. -/
theorem visitSteps_isEndWalk {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    IsEndWalk Γ (x.1, decide (b.1 (Γ.edge x.1) = x.1))
      ((L.exitPoint x).1, decide (b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1))
      (L.visitSteps b x) := by
  have key : ∀ n, n + 1 ≤ L.visitLength x →
      IsEndWalk Γ (x.1, L.sideOfEnd b x)
        ((L.chord (L.next^[n] x)).1, L.sideOfEnd b (L.chord (L.next^[n] x)))
        ((List.iterate L.next x (n + 1)).flatMap fun y => L.chordSteps b y (L.chord y)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [List.iterate, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Function.iterate_zero, id_eq]
      exact chordSteps_isEndWalk hΓ x (L.chord x) (L.chord_vert x)
    | succ n ih =>
      intro hn
      have hside := L.side_iterate_of_lt (x := x) n.succ_pos (by omega)
      have hc : (L.chord (L.next^[n] x)).2.1 = true := by
        rw [Function.iterate_succ_apply', PlaquetteCurves.next, joinPoint_side] at hside
        exact hside
      rw [List.iterate_add, List.flatMap_append]
      refine (ih (by omega)).append ?_
      simp only [List.iterate, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hd : (L.next^[n + 1] x).1 = (L.chord (L.next^[n] x)).1 := by
        rw [Function.iterate_succ_apply']
        exact joinPoint_dart_of_corner hc
      rw [show L.sideOfEnd b (L.chord (L.next^[n] x)) = L.sideOfEnd b (L.next^[n + 1] x) from
        (show L.sideOfEnd b (L.chord (L.next^[n] x)) = true by simp [sideOfEnd, hc]).trans
          (show L.sideOfEnd b (L.next^[n + 1] x) = true by
            unfold sideOfEnd
            rw [hside, Bool.true_or]).symm, ← hd]
      exact chordSteps_isEndWalk hΓ _ _ (L.chord_vert _)
  obtain ⟨h0, -⟩ := L.visitLength_spec hx
  have h := key (L.visitLength x - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at h
  simp only [sideOfEnd, hx, Bool.false_or,
    show (L.chord (L.next^[L.visitLength x - 1] x)).2.1 = false from L.exitPoint_side hx] at h
  unfold visitSteps visitPoints exitPoint
  convert h

/-- A non-zero entry along a walk of the end keeps the labels outside the end. It fits at one end
when it fits at the other, and at both when the walk slides. -/
theorem fits_of_localStep_prod_ne_zero {s : M} : ∀ {l : List (LoopStep D)} {P Q : D × Bool},
    IsEndWalk Γ P Q l → ∀ {X' X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)},
      (((l.map (localStep (Γ := Γ) T B b s)).reverse).prod) X' X ≠ 0 →
      (T.Fits Γ b s P X ↔ T.Fits Γ b s Q X') ∧
        ((∃ d, Sum.inl (Sum.inl d) ∈ l) → T.Fits Γ b s P X) ∧
        ∀ d', Γ.vert d' = Γ.vert P.1 →
          T.frameLabel Γ b Q X' d' = T.frameLabel Γ b P X d'
  | [], P, Q, hw, X', X, h => by
    obtain rfl : P = Q := hw
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    exact h ▸ ⟨Iff.rfl, fun ⟨d, hd⟩ => by simp at hd, fun _ _ => rfl⟩
  | Sum.inl (Sum.inl d) :: l, P, Q, hw, X', X, h => by
    obtain ⟨rfl, hw⟩ := hw
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mul_apply] at h
    obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨f1, f2, f3⟩ := fits_of_slideMatrix_ne_zero hΓ (right_ne_zero_of_mul hY)
    obtain ⟨g1, -, g3⟩ := fits_of_localStep_prod_ne_zero hw (left_ne_zero_of_mul hY)
    exact ⟨iff_of_true f1 (g1.1 f2), fun _ => f1, fun d' hd' =>
      (g3 d' (hd'.trans (Γ.vert_rot_apply d).symm)).trans (f3 d' hd')⟩
  | Sum.inl (Sum.inr (d, top, back)) :: l, P, Q, hw, X', X, h => by
    obtain ⟨rfl, hw⟩ := hw
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mul_apply] at h
    obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨f1, f3⟩ := fits_iff_of_localStep_inr_ne_zero (Γ := Γ) (b := b) (B := B)
      (show T.localStep B Γ b s (Sum.inr (d, top, back)) Y X ≠ 0 from right_ne_zero_of_mul hY)
    obtain ⟨g1, g2, g3⟩ := fits_of_localStep_prod_ne_zero hw (left_ne_zero_of_mul hY)
    refine ⟨f1.trans g1, fun ⟨d', hd'⟩ => f1.2 (g2 ⟨d', ?_⟩),
      fun d' hd' => (g3 d' hd').trans (f3 d')⟩
    simpa using hd'
  | Sum.inr (Sum.inl top) :: l, P, Q, hw, X', X, h => by
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      localStep, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul] at h
    obtain ⟨g1, g2, g3⟩ := fits_of_localStep_prod_ne_zero (l := l) hw (right_ne_zero_of_mul h)
    exact ⟨g1, fun ⟨d', hd'⟩ => g2 ⟨d', by simpa using hd'⟩, g3⟩
  | Sum.inr (Sum.inr _) :: _, _, _, hw, _, _, _ => hw.elim

/-- What a non-zero entry of the matrix of a visit forces: the labels outside the end are kept,
the junction fits the state after if it does before, and both fit when the visit slides. -/
theorem fits_of_visitMatrix_ne_zero {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) {s : M}
    {X' X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (h : L.visitMatrix T B b s x X' X ≠ 0) :
    (T.Fits Γ b s (x.1, decide (b.1 (Γ.edge x.1) = x.1)) X ↔
        T.Fits Γ b s
          ((L.exitPoint x).1, decide (b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1)) X') ∧
      ((∃ d, Sum.inl (Sum.inl d) ∈ L.visitSteps b x) →
        T.Fits Γ b s (x.1, decide (b.1 (Γ.edge x.1) = x.1)) X) ∧
      ∀ d', Γ.vert d' = Γ.vert x.1 →
        T.frameLabel Γ b
            ((L.exitPoint x).1, decide (b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1)) X' d' =
          T.frameLabel Γ b (x.1, decide (b.1 (Γ.edge x.1) = x.1)) X d' :=
  fits_of_localStep_prod_ne_zero hΓ (visitSteps_isEndWalk hΓ hx) h

/-- A visit keeps the label of every dart of its vertex but those of its entry and its exit. -/
theorem stateLabel_eq_of_visitMatrix_ne_zero {x : Γ.SidePoint L.mid L.corner}
    (hx : x.2.1 = false) {s : M} {X' X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (h : L.visitMatrix T B b s x X' X ≠ 0) {d : D} (hd : Γ.vert d = Γ.vert x.1)
    (ha : d ≠ x.1) (hz : d ≠ (L.exitPoint x).1) :
    stateLabel Γ b.1 X'.1 d = stateLabel Γ b.1 X.1 d := by
  simpa [frameLabel, ha, hz] using (fits_of_visitMatrix_ne_zero hΓ hx h).2.2 d hd

end LatticeConjectures.PlaquetteCurves
