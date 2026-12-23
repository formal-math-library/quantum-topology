/-
Relations between the cohomologies with dots of classes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.ClassValues

/-!
# Half twists, snakes and turns of classes

Half twists of two classes exchange two dots of their cohomology, a snake gives the dot of its point
to three points, with a sign in the middle, and the half twist of the two points of a small arc
moves the degree.

## Main results

* `SeidelSmith.dottedClass_twist`
* `SeidelSmith.dottedClass_cup_left`, `SeidelSmith.dottedClass_cup_right`
* `SeidelSmith.dottedClass_turn`
-/

open EmbeddedKahler HeegaardFloer Set SymplecticKhovanov Braid SeidelSmith.ArcCalculus
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff Manifold Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {F : Type} [Field F] {n : ℕ}

/-- The exchange of two values exchanges two dots. -/
theorem movesMarks_swap {m j : ℕ} (hj : j + 1 < m) :
    MovesMarks (F := F) (fun v : Fin m → Matrix (Fin 2) (Fin 2) ℂ =>
      v ∘ (Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩).symm) (Equiv.swap j (j + 1)) 1 := by
  have h (k : ℕ) : Equiv.swap j (j + 1) k = if k = j then j + 1 else if k = j + 1 then j else k :=
    Equiv.swap_apply_def _ _ _
  refine ⟨fun k => ⟨?_, .inl ⟨fun v => congrArg v (Fin.ext ?_), rfl⟩⟩, fun p hp => ?_⟩
  · have := k.2
    rw [h]
    split_ifs <;> omega
  · simp only [Equiv.symm_swap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl
  · rw [h]
    split_ifs <;> omega

/-- A snake gives the dot of its point to three points. -/
theorem movesMarks_snakeValue (i : Fin (2 * n)) :
    MovesMarks (snakeValue i) (collapse i 0) (collapseSign F i) := by
  refine ⟨fun k => ?_, fun p hp => ?_⟩
  · have := k.2
    have h1 := i.2
    have h2 : collapse i 0 k < 2 * n := by
      unfold collapse
      split_ifs <;> omega
    refine ⟨h2, ?_⟩
    by_cases h : k.val = i.val + 1
    · refine .inr ⟨fun v => ?_, if_pos h⟩
      rw [snakeValue, dif_neg (by omega), if_pos h]
      congr 3
      exact Fin.ext (by simp [collapse, h])
    · refine .inl ⟨fun v => ?_, if_neg h⟩
      unfold snakeValue
      split_ifs with h3 h4
      · exact congrArg v (Fin.ext (by simp [collapse, h3]))
      · refine congrArg v (Fin.ext ?_)
        simp only [collapse]
        split_ifs <;> omega
      · refine congrArg v (Fin.ext ?_)
        simp only [collapse]
        split_ifs <;> omega
  · unfold collapse
    split_ifs <;> omega

/-- **Half twists of both classes** exchange two dots. -/
theorem dottedClass_twist {j : ℕ} {b : Bool} {X Y : Quotient isotopy}
    (hs : sizeClass X = sizeClass Y) (hj : j + 2 ≤ 2 * sizeClass X) :
    ((dottedClass F (twistClass j b X) (twistClass j b Y)).relabel (Equiv.swap j (j + 1)) 1).IsSame
      (dottedClass F X Y) 0 := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨m, hm, B, rfl⟩ := exists_toClass_eq Y
  obtain rfl : n = m := hs
  change j + 2 ≤ 2 * n at hj
  obtain ⟨A', hA⟩ := exists_carries hn (halfTwist n j b) A
  obtain ⟨B', hB⟩ := exists_carries hn (halfTwist n j b) B
  rw [twistClass_toClass hn hA, twistClass_toClass hn hB]
  have h := sameMarked_of_carries hn hA hB
  rw [halfTwist_of_lt (by omega), toPerm_mk_singleton] at h
  have key := (h.isSame_dottedClass hn hn (movesMarks_swap (F := F) (by omega))).symm
  rw [sub_self, sub_self, neg_zero] at key
  exact (key.of_relabel_left (Equiv.swap_mul_self _ _)).symm

/-- **The snake** gives the dot of its point to three points. -/
theorem dottedClass_cup_left {i : ℕ} {X Y : Quotient isotopy} (hs : sizeClass X = sizeClass Y)
    (hi : i < 2 * sizeClass X) : (dottedClass F (cupClass i X) (cupClass (i + 1) Y)).IsSame
      ((dottedClass F X Y).relabel (collapse i 0) (collapseSign F i)) 0 := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨m, hm, B, rfl⟩ := exists_toClass_eq Y
  obtain rfl : n = m := hs
  change i < 2 * n at hi
  obtain ⟨L, hL⟩ := exists_isArc hn hi.le A
  obtain ⟨M, hM⟩ := exists_isArc hn (show i + 1 ≤ 2 * n by omega) B
  rw [cupClass_toClass hn hi.le hL, cupClass_toClass hn (by omega) hM]
  have key := (sameMarked_snake_symm hi hL hM).isSame_dottedClass hn (by omega)
    (movesMarks_snakeValue (F := F) ⟨i, hi⟩)
  rwa [Nat.cast_succ, add_sub_cancel_left, sub_self] at key

/-- **The other snake.** -/
theorem dottedClass_cup_right {i : ℕ} {X Y : Quotient isotopy} (hs : sizeClass X = sizeClass Y)
    (hi : i < 2 * sizeClass X) : (dottedClass F (cupClass (i + 1) X) (cupClass i Y)).IsSame
      ((dottedClass F X Y).relabel (collapse i 0) (collapseSign F i)) 0 := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨m, hm, B, rfl⟩ := exists_toClass_eq Y
  obtain rfl : n = m := hs
  change i < 2 * n at hi
  obtain ⟨L, hL⟩ := exists_isArc hn (show i + 1 ≤ 2 * n by omega) A
  obtain ⟨M, hM⟩ := exists_isArc hn hi.le B
  rw [cupClass_toClass hn (by omega) hL, cupClass_toClass hn hi.le hM]
  have key := (sameMarked_snake hi hL hM).isSame_dottedClass hn (by omega)
    (movesMarks_snakeValue (F := F) ⟨i, hi⟩)
  rwa [Nat.cast_succ, add_sub_cancel_left, sub_self] at key

section Shift

attribute [local instance] MarkedPair.topologicalSpace MarkedPair.chartedSpace
  MarkedPair.isManifold

/-- The cohomology with dots in other degrees. -/
theorem HasDots.sub_int {d m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
    {deg : X → ℤ} {h : Fin m → PointCondition d X} {V : DottedSpace F}
    (hV : HasDots F J Tα Tβ deg h V) (s : ℤ) :
    HasDots F J Tα Tβ (fun x => deg x - s) h (V.shift (-s)) :=
  hV.of_sameComplex hV.nonempty fun o => ⟨o, .refl F _, fun _ => rfl, fun k v => by
    simp [← sub_eq_add_neg], fun _ => .of_forall fun _ _ => rfl⟩

/-- An integer that is added to the first grading of a regular pair is subtracted from the
degrees. -/
theorem IsPairOf.add_int_fst {T E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d n : ℕ}
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y A B : Set E} {a b : E → ℝ} {v : E → T} {P : MarkedPair T}
    (h : IsPairOf n η Y A a B b v P) (m : ℤ) :
    IsPairOf n η Y A (fun y => a y + m) B b v { P with degree := fun x => P.degree x - m } := by
  obtain ⟨hY, hB, h⟩ := h
  refine .mk hY hB { h with
    isGradedLagrangian_fst := h.isGradedLagrangian_fst.add_int m
    hasMaslovDegree := fun x h₀ h₁ => ?_ }
  obtain ⟨l, e, α, he, hs, hα, h₂, h₃, hk⟩ := h.hasMaslovDegree x h₀ h₁
  refine ⟨l, e, α, he, hs, hα, h₂, h₃, ?_⟩
  rw [Int.cast_sub, hk]
  ring

/-- **An integer may be added to the grading of the first submanifold.** -/
theorem dottedClass_shift (hn : 1 ≤ n) (A B : GradedSubmanifold n) (m : ℤ) :
    (dottedClass F ((A.shift m).toClass hn) (B.toClass hn)).IsSame
      (dottedClass F (A.toClass hn) (B.toClass hn)) m := by
  obtain ⟨P, hP⟩ := A.exists_isRegular hn B (rootValue fun k => (symmetricPoints n k : ℂ))
  obtain ⟨V, -, hV, -⟩ := (isSame_of_carries_one hn (carries_one A) (carries_one B) hP
    hP).exists_hasDots F
  have h1 := isSame_dottedClass hn hP hV
  obtain ⟨hv, hV⟩ := hV
  have h2 := isSame_dottedClass (A := A.shift m) (B := B) (W := V.shift (-m)) hn (hP.add_int_fst m)
    ⟨hv, hV.sub_int m⟩
  convert (h2.trans (V.isSame_shift (-m)).symm).trans h1.symm using 1
  ring

end Shift

/-- The half twist of the two points of a small arc moves its grading. -/
theorem IsArc.carries_halfTwist {A : GradedSubmanifold n} {L : GradedSubmanifold (n + 1)} {i : ℕ}
    (hn : 1 ≤ n) (hi : i ≤ 2 * n) (h : IsArc i A L) (b : Bool) :
    Carries (halfTwist (n + 1) i b) L (L.shift (if b then -1 else 1)) := by
  have h1 := h.carries_turn hn hi
  rw [← halfTwist_of_lt (n := n + 1) (by omega)] at h1
  cases b
  · have h2 := h1.inv.shift 1
    rw [← halfTwist_not] at h2
    simpa [GradedSubmanifold.shift] using h2
  · exact h1

/-- **The half twist of the two points of a small arc** moves the degree. -/
theorem dottedClass_turn {i : ℕ} {b : Bool} {X Y : Quotient isotopy}
    (hs : sizeClass Y = sizeClass X + 1) (hi : i ≤ 2 * sizeClass X) :
    (dottedClass F (twistClass i b (cupClass i X)) Y).IsSame (dottedClass F (cupClass i X) Y)
      (if b then -1 else 1) := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨m, hm, B, rfl⟩ := exists_toClass_eq Y
  obtain rfl : m = n + 1 := hs
  obtain ⟨L, hL⟩ := exists_isArc hn hi A
  rw [cupClass_toClass hn hi hL, twistClass_toClass _ (hL.carries_halfTwist hn hi b)]
  exact dottedClass_shift hm L B _

end SeidelSmith
