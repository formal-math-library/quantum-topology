/-
Signs with the prescribed products in the point model exist.
-/
import Canon.Lemmas.Khovanov.Odd.PointSigns

/-!
# Existence of signs in the point model

`KhovanovOdd.exists_edgeSigns` gives signs with the products `KhovanovOdd.squareSign`.  These
differ from the products `KhovanovOdd.pointSquare` of the point model, taken with the other
convention at ladybugs, by the products of `KhovanovOdd.parityCorrection`: the ordinary sign of
the cube times, on an edge that splits, the parity of the number of circles.

* `KhovanovOdd.exists_isPointSign`: the signs exist for every choice of under darts.
-/

namespace KhovanovOdd

open Diagram Function KhovanovB

variable {D : PD}

/-- The ordinary sign of an edge times, at a split, the parity of the number of circles. -/
def parityCorrection (D : PD) (s : D.State) (c : D.Crossing) : ℤ :=
  CubeCommutes.edgeSign s c *
    if D.dartCircle s (c, 0) = D.dartCircle s (c, 2) then (-1) ^ Fintype.card (D.Circle s) else 1

/-- The correction is a sign. -/
theorem parityCorrection_mul_self (s : D.State) (c : D.Crossing) :
    parityCorrection D s c * parityCorrection D s c = 1 := by
  unfold parityCorrection CubeCommutes.edgeSign
  split_ifs <;> simp only [mul_one, ← pow_add, ← two_mul, pow_mul] <;> norm_num

/-- The number of circles at the two ends of an edge. -/
theorem card_circle_edge {s : D.State} {c : D.Crossing} (hc : s c = false) :
    (D.dartCircle s (c, 0) = D.dartCircle s (c, 2) →
        Fintype.card (D.Circle (update s c true)) = Fintype.card (D.Circle s) + 1) ∧
      (D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) →
        Fintype.card (D.Circle (update s c true)) + 1 = Fintype.card (D.Circle s)) := by
  rcases (isPointCube_marks D fun _ => 0).card_update D.circleOf_surjective hc with
    ⟨n, e⟩ | ⟨y, e⟩
  · exact ⟨fun h => absurd ((D.dartCircle_opp_iff_zero s c 0).2 h) n, fun _ => e⟩
  · exact ⟨fun _ => e, fun h => absurd ((D.dartCircle_opp_iff_zero s c 0).1 y) h⟩

/-- The prescribed products of the point model from those of `KhovanovOdd.squareSign`. -/
theorem parityCorrection_mul_squareSign {k : D.Crossing → ZMod 4}
    (hk : ∀ c, D.isOver (c, k c) = false) (ty : Bool) {s : D.State} {a b : D.Crossing}
    (hab : a ≠ b) (ha : s a = false) (hb : s b = false) :
    parityCorrection D s a * parityCorrection D (update s a true) b *
        (parityCorrection D s b * parityCorrection D (update s b true) a) *
      squareSign D k (!ty) s a b = pointSquare D k ty s a b := by
  have hu : ∀ n : ℕ, (-1 : ℤ) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have he : CubeCommutes.edgeSign s a * CubeCommutes.edgeSign (update s a true) b *
      (CubeCommutes.edgeSign s b * CubeCommutes.edgeSign (update s b true) a) = -1 := by
    rw [CubeCommutes.edgeSign_antisymm s hab ha hb, neg_mul]
    unfold CubeCommutes.edgeSign
    simp only [← pow_add]
    exact congrArg Neg.neg (Even.neg_one_pow ⟨_, rfl⟩)
  have opp : ∀ t c, D.dartCircle t (c, k c) = D.dartCircle t (c, k c + 2) ↔
      D.dartCircle t (c, 0) = D.dartCircle t (c, 2) :=
    fun t c => D.dartCircle_opp_iff_zero t c (k c)
  obtain ⟨ea, ea'⟩ := card_circle_edge (D := D) ha
  obtain ⟨eb, eb'⟩ := card_circle_edge (D := D) hb
  simp only [parityCorrection, squareSign, ne_eq, opp]
  rw [show ∀ u v w x p q r t : ℤ, u * p * (v * q) * (w * r * (x * t)) =
    u * v * (w * x) * (p * q * (r * t)) by intros; ring, he]
  rcases pointSquare_cases hab ha hb with ⟨t1, t2, hv⟩ | ⟨n1, e1', n2, e2', hv⟩ |
    ⟨e1, n1', e2, n2', -, hv⟩
  · rw [hv k ty]
    simp only [← t1, ← t2]
    by_cases A : D.dartCircle s (a, 0) = D.dartCircle s (a, 2) <;>
      by_cases B : D.dartCircle s (b, 0) = D.dartCircle s (b, 2)
    · rw [ea A, eb B]
      simp [A, B, pow_succ, hu]
    · rw [← eb' B]
      simp [A, B, pow_succ, hu]
    · rw [← ea' A]
      simp [A, B, pow_succ, hu]
    · simp [A, B]
  · rw [(hv k).2 ty]
    have c₁ := ea' n1
    have c₂ := eb' n2
    have hc : Fintype.card (D.Circle (update s a true)) =
        Fintype.card (D.Circle (update s b true)) := by omega
    obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
    have hσ := checkerState_eq_of_parallel h1 h2 hab ha hb n1 e1' n2 e2'
    have nA : D.dartCircle s (a, k a) ≠ D.dartCircle s (a, k a + 2) := fun e => n1 ((opp _ _).1 e)
    have nB : D.dartCircle s (b, k b) ≠ D.dartCircle s (b, k b + 2) := fun e => n2 ((opp _ _).1 e)
    obtain ⟨-, nF, -⟩ := parallel_cases hab ha hb nA nB ((opp _ _).2 e2')
    have h22 : k b + 2 + 2 = k b := by rw [add_assoc]; exact add_eq_left.2 rfl
    have key : D.dartCircle (update (update s a true) b true) (a, k a) =
          D.dartCircle (update (update s a true) b true) (b, k b) ↔
        ¬ D.dartCircle s (a, k a) = D.dartCircle s (b, k b) := by
      rcases (hv k).1 with ⟨e, e'⟩ | ⟨e, e'⟩
      · have := PD.dartCircle_parallel h1 h2 hab ha hb hσ (hk a) (hk b) nA e e'
        exact ⟨fun x => absurd (x.symm.trans this) nF, fun x => absurd e x⟩
      · have := PD.dartCircle_parallel h1 h2 hab ha hb hσ (hk a)
          ((LadybugFace.isOver_add_two D b (k b)).trans (hk b)) nA e (by rw [h22]; exact e')
        rw [h22] at this
        exact ⟨fun _ x => nB (x.symm.trans e), fun _ => this⟩
    simp only [key]
    by_cases hT : D.dartCircle s (a, k a) = D.dartCircle s (b, k b) <;>
      simp [n1, e1', n2, e2', hT, hc, hu]
  · rw [hv k ty]
    simp only [e1, n1', e2, n2', and_self, if_true, if_false, mul_one, hu]
    cases ty <;> simp

/-- **Signs with the prescribed products exist.** -/
theorem exists_isPointSign (D : PD) (k : D.Crossing → ZMod 4)
    (hk : ∀ c, D.isOver (c, k c) = false) (ty : Bool) : ∃ ε, IsPointSign D k ty ε := by
  obtain ⟨σ, hσ, hprod⟩ := exists_edgeSigns D k hk (!ty)
  have hsq : ∀ s c, σ s c * parityCorrection D s c * (σ s c * parityCorrection D s c) = 1 :=
    fun s c => by rw [mul_mul_mul_comm, hσ, parityCorrection_mul_self, one_mul]
  refine ⟨fun s c => ⟨_, _, hsq s c, hsq s c⟩, fun s a b hab ha hb => ?_⟩
  rw [← parityCorrection_mul_squareSign hk ty hab ha hb, ← hprod s a b hab ha hb]
  simp only [Units.val_mul]
  ring

end KhovanovOdd
