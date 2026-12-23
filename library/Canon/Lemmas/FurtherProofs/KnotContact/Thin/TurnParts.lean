/-
The parts of the half turns of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage

/-!
# The parts of the half turns

The half turns over the resting half of a thin knot are combinations of two matrices of cords over
the integers, with weights in the ring of the knot.  If the weights are independent over the
integers, a twist over the integers that respects the combinations respects both matrices.
-/

noncomputable section

namespace NgDGA

open FreeAlgebra (equivMonoidAlgebraFreeMonoid)

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The coefficients of an element over the integers do not change when it is taken over another
ring. -/
theorem equivMonoidAlgebraFreeMonoid_lift_ι (x : FreeAlgebra ℤ ι) :
    equivMonoidAlgebraFreeMonoid (FreeAlgebra.lift ℤ (FreeAlgebra.ι R) x) =
      MonoidAlgebra.mapRingHom _ (Int.castRingHom R) (equivMonoidAlgebraFreeMonoid x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [equivMonoidAlgebraFreeMonoid]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Two elements over the integers vanish if a combination of them does whose weights are
independent over the integers. -/
theorem eq_zero_of_smul_add_smul {u v : R} (h : ∀ a b : ℤ, (a * u + b * v : R) = 0 → a = 0 ∧ b = 0)
    {x y : FreeAlgebra ℤ ι} (hxy : u • FreeAlgebra.lift ℤ (FreeAlgebra.ι R) x +
      v • FreeAlgebra.lift ℤ (FreeAlgebra.ι R) y = 0) : x = 0 ∧ y = 0 := by
  have key (w : FreeMonoid ι) := h ((equivMonoidAlgebraFreeMonoid x).coeff w)
    ((equivMonoidAlgebraFreeMonoid y).coeff w) (by
      simpa [equivMonoidAlgebraFreeMonoid_lift_ι, mul_comm] using
        congrArg (fun z => (equivMonoidAlgebraFreeMonoid z).coeff w) hxy)
  constructor <;> apply equivMonoidAlgebraFreeMonoid.injective <;> ext w
  · simpa using (key w).1
  · simpa using (key w).2

end NgDGA

namespace KnotContact.Thin

open NgDGA

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The half turns are combinations of their parts. -/
theorem StepCounts.halfTurn_eq (D : StepCounts n) (b : Bool) (u v : R) :
    D.halfTurn b u v = u • (D.turn b).mA.map (FreeAlgebra.lift ℤ (FreeAlgebra.ι R)) +
      v • (D.turn b).mH.map (FreeAlgebra.lift ℤ (FreeAlgebra.ι R)) := by
  ext i j
  simp only [halfTurn, Weight.mA, Weight.mH, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]
  by_cases h : i = j
  · subst h
    simp [Algebra.algebraMap_eq_smul_one, add_smul, mul_smul, Int.cast_smul_eq_zsmul]
  · rw [weighted_ne _ _ _ h, weighted_ne _ _ _ h, weighted_ne _ _ _ h, map_smul, map_smul]
    simp [add_smul, mul_smul, Int.cast_smul_eq_zsmul]

/-- **The parts of the half turns.**  If a twist over the integers respects the half turns with
weights that are independent over the integers, it respects their parts. -/
theorem StepCounts.isValid_turn {U μ : Rˣ}
    (hU : ∀ a b : ℤ, (a * U + b * μ : R) = 0 → a = 0 ∧ b = 0)
    (hμ : ∀ a b : ℤ, (a + b * μ : R) = 0 → a = 0 ∧ b = 0) {D : StepCounts n}
    {t : Twist ℤ (Fin n)} {w : Weight R (Fin n)} (hX : D.halfTurn true (U : R) μ = -w.mH)
    (hY : D.halfTurn false 1 (μ : R) = w.mA) (h : (Twist.baseChange R t).IsValid w) (b : Bool) :
    t.IsValid (D.turn b) := by
  obtain ⟨u, v, huv, hM⟩ : ∃ u v : R, (∀ a b : ℤ, (a * u + b * v : R) = 0 → a = 0 ∧ b = 0) ∧
      (D.halfTurn b u v).map (Twist.baseChange R t).φ =
        (Twist.baseChange R t).L * D.halfTurn b u v * (Twist.baseChange R t).R' := by
    cases b
    · exact ⟨1, μ, by simpa using hμ, hY ▸ h.mapA⟩
    · refine ⟨U, μ, hU, ?_⟩
      rw [hX, Matrix.mul_neg, Matrix.neg_mul, ← h.mapH]
      ext i j
      simp
  have key : ∀ x, (Twist.baseChange R t).φ (FreeAlgebra.lift ℤ (FreeAlgebra.ι R) x) =
      FreeAlgebra.lift ℤ (FreeAlgebra.ι R) (t.φ x) := fun x => by
    induction x using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 p => simp [Twist.baseChange]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hmul (M : Matrix (Fin n) (Fin n) (CordAlg ℤ (Fin n))) :
      (Twist.baseChange R t).L * M.map (FreeAlgebra.lift ℤ (FreeAlgebra.ι R)) *
          (Twist.baseChange R t).R' =
        (t.L * M * t.R').map (FreeAlgebra.lift ℤ (FreeAlgebra.ι R)) := by
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  have main : ∀ i j, ((D.turn b).mA.map t.φ - t.L * (D.turn b).mA * t.R') i j = 0 ∧
      ((D.turn b).mH.map t.φ - t.L * (D.turn b).mH * t.R') i j = 0 := fun i j => by
    refine eq_zero_of_smul_add_smul huv ?_
    have := congrFun (congrFun hM i) j
    rw [D.halfTurn_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, hmul, hmul] at this
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_smul,
      key] at this
    simp only [Matrix.sub_apply, map_sub, smul_sub, Matrix.map_apply]
    rw [sub_add_sub_comm, this, sub_self]
  constructor <;> ext i j
  · exact sub_eq_zero.1 (main i j).1
  · exact sub_eq_zero.1 (main i j).2

end KnotContact.Thin
