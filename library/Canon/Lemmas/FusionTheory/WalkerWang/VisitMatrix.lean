import Canon.FusionTheory.WalkerWang
import Canon.Lemmas.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig

/-!
# The matrix of a visit and its support

A visit acts on the state of its vertex and the junction. Its matrix can only be non-zero between
a state and junction and a new state and junction whose labels fit: the end of the string stands
at a dart of the vertex on one side, the junction there has the string on that side and shows the
label of the dart on the inner segment, and the labels outside the end, on all three darts, never
change.

## Main results

* `FusionTheory.visitSteps_isWalk`: the steps of a visit move the end from the entry dart to the
  exit dart.
* `FusionTheory.stateLabel_of_visitMatrix_ne_zero`: the labels that a non-zero entry of the matrix
  of a visit forces.
-/

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  (T : FusionTheory M) (B : T.Braiding) (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The matrix of one step on the state of its vertex and the junction. -/
noncomputable def localStep (s : M) :
    D ⊕ (D × Bool × Bool) →
      Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ
  | Sum.inl d => T.slideMatrix Γ b s d
  | Sum.inr (d, top, back) => Matrix.of fun X' X =>
      if X'.1 = X.1 then T.crossMatrix B Γ b s d top back X'.2 X.2 else 0

variable {P : Type*} (L : Γ.PlaquetteSystem P)

/-- The steps of the end during the visit that starts at `x`. -/
noncomputable def visitSteps (x : Γ.SidePoint L.mid L.corner) : List (D ⊕ (D × Bool × Bool)) :=
  (L.visitPoints x).flatMap fun y => chordSteps Γ b L y (L.chord y)

/-- The matrix of the visit that starts at `x` on the state of its vertex and the junction: the
product of its steps, the first one on the right. -/
noncomputable def visitMatrix (s : M) (x : Γ.SidePoint L.mid L.corner) :
    Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ :=
  (((visitSteps Γ b L x).map (T.localStep B Γ b s)).reverse).prod

omit [Fintype E] [DecidableEq E] in
/-- `IsWalk P Q l`: the steps `l` take the end from `P` to `Q`, where a position is a dart and
whether the end is to the left of it, seen from the vertex. A slide leaves from the left of a dart
and comes to the right of the next one; a swing takes the end from the right to the left. -/
def IsWalk : D × Bool → D × Bool → List (D ⊕ (D × Bool × Bool)) → Prop
  | P, Q, [] => P = Q
  | P, Q, Sum.inl d :: l => P = (d, true) ∧ IsWalk (Γ.rot d, false) Q l
  | P, Q, Sum.inr (d, _, _) :: l => P = (d, false) ∧ IsWalk (d, true) Q l

/-- Whether the end, at a point on the middle of an edge or on a corner, is to the left of the
dart of the point, seen from its vertex. -/
def endSide (x : Γ.SidePoint L.mid L.corner) : Bool :=
  x.2.1 || decide (b.1 (Γ.edge x.1) = x.1)

/-- The label of the segment of the edge of `d` on the side of the vertex of `d`, shown by a
junction `j` with the string to the left or right, seen from the vertex, as `P.2` says. -/
def innerLabel (P : D × Bool) (j : Σ a b c, T.V a b c) : M :=
  if b.1 (Γ.edge P.1) = P.1 then j.2.2.1 else if P.2 then j.1 else j.2.1

/-- The label of the segment of the edge of `P.1` away from its vertex, shown by a junction `j`. -/
def outerLabel (P : D × Bool) (j : Σ a b c, T.V a b c) : M :=
  if b.1 (Γ.edge P.1) = P.1 then (if P.2 then j.2.1 else j.1) else j.2.2.1

/-- The string label of a junction `j` at the position `P`. -/
def stringLabel (P : D × Bool) (j : Σ a b c, T.V a b c) : M :=
  if decide (b.1 (Γ.edge P.1) = P.1) = P.2 then j.1 else j.2.1

/-- A state and a junction fit at a position: the string has its label and the inner segment the
label of the dart in the state. -/
def Fits (s : M) (P : D × Bool) (X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : Prop :=
  T.stringLabel Γ b P X.2 = s ∧ T.innerLabel Γ b P X.2 = stateLabel Γ b.1 X.1 P.1

/-- The labels outside the end: the outer segment at the dart of the position, the labels of the
state at the other darts. -/
def frameLabel (P : D × Bool) (X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) (d : D) : M :=
  if d = P.1 then T.outerLabel Γ b P X.2 else stateLabel Γ b.1 X.1 d

variable {T B Γ b} (hΓ : Γ.IsTrivalent)
include hΓ

omit [DecidableEq E] [Fintype E] in
/-- A slide fits at both ends and keeps the labels outside the end. -/
theorem fits_of_slideMatrix_ne_zero {s : M} {d : D}
    {X' X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (h : T.slideMatrix Γ b s d X' X ≠ 0) :
    T.Fits Γ b s (d, true) X ∧ T.Fits Γ b s (Γ.rot d, false) X' ∧
      ∀ d', Γ.vert d' = Γ.vert d →
        T.frameLabel Γ b (Γ.rot d, false) X' d' = T.frameLabel Γ b (d, true) X d' := by
  obtain ⟨r, ⟨hrv, hr⟩, hu⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert d)
  have huniq : ∀ r', Γ.vert r' = Γ.vert d → Γ.IsRoot b.1 r' → r' = r :=
    fun r' h1 h2 => hu r' ⟨h1, h2⟩
  have hv1 : Γ.vert (Γ.rot d) = Γ.vert d := Γ.vert_rot_apply d
  have hv2 : Γ.vert (Γ.rot (Γ.rot d)) = Γ.vert d := (Γ.vert_rot_apply _).trans hv1
  have n1 : Γ.rot d ≠ d := hΓ.rot_ne d
  have n2 : Γ.rot (Γ.rot d) ≠ d := hΓ.rot_rot_ne d
  have n3 : Γ.rot (Γ.rot d) ≠ Γ.rot d := hΓ.rot_rot_ne_rot d
  have n4 : d ≠ Γ.rot (Γ.rot d) := n2.symm
  unfold slideMatrix at h
  obtain ⟨hA, hB⟩ := hr
  by_cases r0 : Γ.IsRoot b.1 d
  · obtain rfl := huniq d rfl r0
    have r1 : ¬ Γ.IsRoot b.1 (Γ.rot d) := fun hh => n1 (huniq _ hv1 hh)
    have r2 : ¬ Γ.IsRoot b.1 (Γ.rot (Γ.rot d)) := fun hh => n2 (huniq _ hv2 hh)
    rw [if_pos r0] at h
    split_ifs at h with ho <;>
    · simp only [Matrix.sum_apply] at h
      obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨a', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨c, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨m, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Matrix.single_apply] at h
      split_ifs at h with hx
      · obtain ⟨rfl, rfl⟩ := hx
        have o1 := hA
        have o2 := hB
        simp only [ho, true_iff, false_iff, ne_eq, not_not] at o1 o2
        refine ⟨?_, ?_, ?_⟩
        · simp [Fits, stringLabel, innerLabel, stateLabel, r0, ho]
        · simp [Fits, stringLabel, innerLabel, stateLabel, r1, r2, o1]
        · intro d' hd'
          rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd' with rfl | rfl | rfl <;>
            simp [frameLabel, outerLabel, stateLabel, r0, r1, r2, ho, o1, o2, n1, n2, n3,
              n1.symm, hΓ.rot_rot_rot]
      · exact absurd rfl h
  · by_cases r1 : Γ.IsRoot b.1 (Γ.rot d)
    · obtain rfl := huniq _ hv1 r1
      have r2 : ¬ Γ.IsRoot b.1 (Γ.rot (Γ.rot d)) := fun hh => n3 (huniq _ hv2 hh)
      rw [if_neg r0, if_pos r1] at h
      rw [hΓ.rot_rot_rot] at hB
      split_ifs at h with ho <;>
      · simp only [Matrix.sum_apply] at h
        obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨a', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨c, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨m, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        rw [Matrix.single_apply] at h
        split_ifs at h with hx
        · obtain ⟨rfl, rfl⟩ := hx
          have o1 := hA
          have o2 := hB
          simp only [ne_eq, ho, not_true_eq_false, not_false_eq_true, iff_false, iff_true] at o1 o2
          simp only [o2, false_iff, true_iff, not_not] at o1
          refine ⟨?_, ?_, ?_⟩
          · simp [Fits, stringLabel, innerLabel, stateLabel, r0, r1, ho]
          · simp [Fits, stringLabel, innerLabel, stateLabel, r1, o2]
          · intro d' hd'
            rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd' with rfl | rfl | rfl <;>
              simp [frameLabel, outerLabel, stateLabel, r0, r1, r2, ho, o1, o2, n1, n2, n3,
                n1.symm, hΓ.rot_rot_rot]
        · exact absurd rfl h
    · have r2 : Γ.IsRoot b.1 (Γ.rot (Γ.rot d)) := by
        rcases hΓ.eq_or_eq_or_eq_of_vert_eq hrv with rfl | rfl | rfl
        · exact absurd ⟨hA, hB⟩ r0
        · exact absurd ⟨hA, hB⟩ r1
        · exact ⟨hA, hB⟩
      obtain rfl := huniq _ hv2 r2
      rw [if_neg r0, if_neg r1] at h
      rw [hΓ.rot_rot_rot] at hA hB
      split_ifs at h with ho <;>
      · simp only [Matrix.sum_apply] at h
        obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨a', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨c, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨m, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        rw [Matrix.single_apply] at h
        split_ifs at h with hx
        · obtain ⟨rfl, rfl⟩ := hx
          have o1 := hA
          have o2 := hB
          simp only [ne_eq, ho, not_true_eq_false, not_false_eq_true, iff_false, iff_true] at o1 o2
          simp only [o1, false_iff, true_iff, not_not] at o2
          refine ⟨?_, ?_, ?_⟩
          · simp [Fits, stringLabel, innerLabel, stateLabel, r0, r1, ho]
          · simp [Fits, stringLabel, innerLabel, stateLabel, r1, r2, o2]
          · intro d' hd'
            rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd' with rfl | rfl | rfl <;>
              simp [frameLabel, outerLabel, stateLabel, r0, r1, r2, ho, o2, n1, n2, n3,
                n1.symm]
        · exact absurd rfl h

omit hΓ [DecidableEq E] [Fintype E] in
/-- A swing exchanges the sides and keeps the labels. -/
theorem fits_iff_of_localStep_inr_ne_zero {s : M} {d : D} {top back : Bool}
    {X' X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (h : T.localStep B Γ b s (Sum.inr (d, top, back)) X' X ≠ 0) :
    (T.Fits Γ b s (d, false) X ↔ T.Fits Γ b s (d, true) X') ∧
      ∀ d', T.frameLabel Γ b (d, true) X' d' = T.frameLabel Γ b (d, false) X d' := by
  obtain ⟨x', j'⟩ := X'
  obtain ⟨x, j⟩ := X
  rw [localStep, Matrix.of_apply] at h
  split_ifs at h with hx
  · obtain rfl : x' = x := hx
    unfold crossMatrix at h
    split_ifs at h with ho <;>
    · simp only [Matrix.sum_apply] at h
      obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨a', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨c, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Matrix.single_apply] at h
      split_ifs at h with hj
      · obtain ⟨rfl, rfl⟩ := hj
        refine ⟨?_, fun d' => ?_⟩
        · simp [Fits, stringLabel, innerLabel, ho]
        · simp [frameLabel, outerLabel, ho]
      · exact absurd rfl h
  · exact absurd rfl h

omit hΓ [Fintype E] [DecidableEq E] [DecidableEq D] in
/-- Walks that follow each other make a walk. -/
theorem IsWalk.append : ∀ {l l' : List (D ⊕ (D × Bool × Bool))} {P Q R : D × Bool},
    IsWalk Γ P Q l → IsWalk Γ Q R l' → IsWalk Γ P R (l ++ l')
  | [], _, P, Q, _, h, h' => by rwa [show P = Q from h]
  | Sum.inl _ :: _, _, _, _, _, h, h' => ⟨h.1, IsWalk.append h.2 h'⟩
  | Sum.inr (_, _, _) :: _, _, _, _, _, h, h' => ⟨h.1, IsWalk.append h.2 h'⟩

omit [Fintype E] [DecidableEq E] in
/-- A non-zero entry along a walk keeps the labels outside the end; it fits at one end when it
fits at the other, and at both when the walk changes the dart. -/
theorem fits_of_prod_ne_zero {s : M} : ∀ {l : List (D ⊕ (D × Bool × Bool))} {P Q : D × Bool},
    IsWalk Γ P Q l → ∀ {X' X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)},
      (((l.map (T.localStep B Γ b s)).reverse).prod) X' X ≠ 0 →
      (T.Fits Γ b s P X ↔ T.Fits Γ b s Q X') ∧ (P.1 ≠ Q.1 → T.Fits Γ b s P X) ∧
        ∀ d', Γ.vert d' = Γ.vert P.1 →
          T.frameLabel Γ b Q X' d' = T.frameLabel Γ b P X d'
  | [], P, Q, hw, X', X, h => by
    obtain rfl : P = Q := hw
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    exact h ▸ ⟨Iff.rfl, fun hne => absurd rfl hne, fun _ _ => rfl⟩
  | Sum.inl d :: l, P, Q, hw, X', X, h => by
    obtain ⟨rfl, hw⟩ := hw
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mul_apply] at h
    obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨f1, f2, f3⟩ := fits_of_slideMatrix_ne_zero hΓ (right_ne_zero_of_mul hY)
    obtain ⟨g1, -, g3⟩ := fits_of_prod_ne_zero hw (left_ne_zero_of_mul hY)
    exact ⟨iff_of_true f1 (g1.1 f2), fun _ => f1, fun d' hd' =>
      (g3 d' (hd'.trans (Γ.vert_rot_apply d).symm)).trans (f3 d' hd')⟩
  | Sum.inr (d, top, back) :: l, P, Q, hw, X', X, h => by
    obtain ⟨rfl, hw⟩ := hw
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mul_apply] at h
    obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨f1, f3⟩ := fits_iff_of_localStep_inr_ne_zero (right_ne_zero_of_mul hY)
    obtain ⟨g1, g2, g3⟩ := fits_of_prod_ne_zero hw (left_ne_zero_of_mul hY)
    exact ⟨f1.trans g1, fun hne => f1.2 (g2 hne),
      fun d' hd' => (g3 d' hd').trans (f3 d')⟩

omit [Fintype E] [DecidableEq E] in
/-- The steps along a chord, from its end before to its end after. -/
theorem chordSteps_isWalk (x y : Γ.SidePoint L.mid L.corner) (hv : Γ.vert y.1 = Γ.vert x.1)
    (hxy : x.2.1 = false → y.2.1 = false → y.1 ≠ x.1) :
    IsWalk Γ (x.1, endSide Γ b L x) (y.1, endSide Γ b L y) (chordSteps Γ b L x y) := by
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
  unfold chordSteps endSide
  obtain ⟨k, hkdef⟩ : ∃ k, k = legsPassed (⟨dx, cx, tx, ix⟩ : Γ.SidePoint L.mid L.corner)
      ⟨dy, cy, ty, iy⟩ := ⟨_, rfl⟩
  rw [← hkdef] at hk hle h0 ⊢
  dsimp only at hk hxy ⊢
  interval_cases k
  · rw [pow_zero, Equiv.Perm.one_apply] at hk
    cases cx <;> cases cy
    · exact absurd hk.symm (hxy rfl rfl)
    · subst hk
      by_cases ho : b.1 (Γ.edge dx) = dx <;> simp [IsWalk, ho]
    · exact absurd ⟨rfl, rfl⟩ (h0 rfl)
    · simp [IsWalk, hk]
  all_goals
    clear hkdef h0
    cases cx <;> cases cy <;>
      by_cases ho : b.1 (Γ.edge dx) = dx <;> by_cases ho' : b.1 (Γ.edge dy) = dy <;>
      simp_all [IsWalk, List.range_succ, pow_succ', Equiv.Perm.mul_apply]

omit [Fintype E] [DecidableEq E] in
/-- The steps of a visit move the end from the entry to the exit. -/
theorem visitSteps_isWalk {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) :
    IsWalk Γ (x.1, decide (b.1 (Γ.edge x.1) = x.1))
      ((L.exitPoint x).1, decide (b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1))
      (visitSteps Γ b L x) := by
  have key : ∀ n, n + 1 ≤ L.visitLength x →
      IsWalk Γ (x.1, endSide Γ b L x)
        ((L.chord (L.next^[n] x)).1, endSide Γ b L (L.chord (L.next^[n] x)))
        ((List.iterate L.next x (n + 1)).flatMap fun y => chordSteps Γ b L y (L.chord y)) := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp only [List.iterate, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Function.iterate_zero, id_eq]
      refine chordSteps_isWalk L hΓ x (L.chord x) (L.chord_vert x) fun _ hy => ?_
      have hlen : L.visitLength x = 1 := by
        refine le_antisymm (Nat.sInf_le ⟨one_pos, ?_⟩) hn
        simpa [PlaquetteSystem.next, joinPoint_side] using hy
      have hz : L.exitPoint x = L.chord x := by simp [PlaquetteSystem.exitPoint, hlen]
      rw [← hz]
      exact (L.dart_ne_exitPoint_dart hx hx hx0 hx0).symm
    | succ n ih =>
      intro hn
      have hside := L.side_iterate_of_lt (x := x) n.succ_pos (by omega)
      have hc : (L.chord (L.next^[n] x)).2.1 = true := by
        rw [Function.iterate_succ_apply', PlaquetteSystem.next, joinPoint_side] at hside
        exact hside
      rw [List.iterate_add, List.flatMap_append]
      refine (ih (by omega)).append ?_
      simp only [List.iterate, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hd : (L.next^[n + 1] x).1 = (L.chord (L.next^[n] x)).1 := by
        rw [Function.iterate_succ_apply']
        exact joinPoint_dart_of_corner hc
      rw [show endSide Γ b L (L.chord (L.next^[n] x)) = endSide Γ b L (L.next^[n + 1] x) from
        (show endSide Γ b L (L.chord (L.next^[n] x)) = true by simp [endSide, hc]).trans
          (show endSide Γ b L (L.next^[n + 1] x) = true by
            unfold endSide
            rw [hside, Bool.true_or]).symm, ← hd]
      exact chordSteps_isWalk L hΓ _ _ (L.chord_vert _) fun h =>
        absurd (hside.symm.trans h) (by simp)
  obtain ⟨h0, -⟩ := L.visitLength_spec hx0
  have h := key (L.visitLength x - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at h
  simp only [endSide, hx0, Bool.false_or,
    show (L.chord (L.next^[L.visitLength x - 1] x)).2.1 = false from L.exitPoint_side hx0] at h
  unfold visitSteps PlaquetteSystem.visitPoints PlaquetteSystem.exitPoint
  convert h

omit [Fintype E] [DecidableEq E] in
/-- The labels that a non-zero entry of the matrix of a visit forces: the strings have their
label, each junction shows the old and the new label of its edge, and the third dart keeps its
label. -/
theorem stateLabel_of_visitMatrix_ne_zero {p : P} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) {s : M} {y' y j' j : Σ a b c, T.V a b c}
    (h : T.visitMatrix B Γ b L s x (y', j') (y, j) ≠ 0) :
    (j.1 = s ∧
      stateLabel Γ b.1 y x.1 = (if b.1 (Γ.edge x.1) = x.1 then j.2.2.1 else j.2.1) ∧
      stateLabel Γ b.1 y' x.1 = (if b.1 (Γ.edge x.1) = x.1 then j.2.1 else j.2.2.1)) ∧
    (j'.1 = s ∧
      stateLabel Γ b.1 y' (L.exitPoint x).1 =
        (if b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1 then j'.2.2.1 else j'.2.1) ∧
      stateLabel Γ b.1 y (L.exitPoint x).1 =
        (if b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1 then j'.2.1 else j'.2.2.1)) ∧
    ∀ d, Γ.vert d = Γ.vert x.1 → d ≠ x.1 → d ≠ (L.exitPoint x).1 →
      stateLabel Γ b.1 y' d = stateLabel Γ b.1 y d := by
  obtain ⟨h1, h2, h3⟩ := fits_of_prod_ne_zero hΓ (visitSteps_isWalk L hΓ hx hx0) h
  have hne : x.1 ≠ (L.exitPoint x).1 := L.dart_ne_exitPoint_dart hx hx hx0 hx0
  obtain ⟨s1, s2⟩ := h2 hne
  obtain ⟨t1, t2⟩ := h1.1 (h2 hne)
  have fa := h3 x.1 rfl
  have fz := h3 (L.exitPoint x).1 (L.vert_exitPoint hx0)
  simp only [frameLabel, hne, hne.symm, if_false, if_true] at fa fz
  refine ⟨?_, ?_, fun d hd ha hz => by simpa [frameLabel, ha, hz] using h3 d hd⟩
  · simp only [stringLabel, innerLabel, outerLabel] at s1 s2 fa
    by_cases ho : b.1 (Γ.edge x.1) = x.1 <;>
      simp_all
  · simp only [stringLabel, innerLabel, outerLabel] at t1 t2 fz
    by_cases ho : b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1 <;>
      simp_all

end FusionTheory
