/-
Augmentations of the algebras of twists with the half turns of thin knots.
-/
import Canon.Lemmas.KnotContact.SliceGauge
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Units
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.UnknotTests

/-!
# Maps of the algebra of a twist

The half turns of thin knots over the half at rest are the weight of a twist.  A map of the cords
that is compatible with the closure of the twist is an augmentation of its algebra.

## Main definitions

* `KnotContact.Thin.StepCounts.weight D U μ`: the half turns as a weight.
* `KnotContact.Thin.augment g`: a map of the cords as one of the whole algebra.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {n : ℕ}

namespace StepCounts

variable {R : Type*} [CommRing R] (D : StepCounts n) (U μ : R)

/-- The half turns over the half at rest as a weight: those forwards and, with the opposite sign,
those backwards. -/
def weight : Weight R (Fin n) where
  α i j := 1 * (D.turn false).α i j + μ * (D.turn false).β i j
  β i j := -(U * (D.turn true).α i j + μ * (D.turn true).β i j)
  δ := 1 * (D.turn false).δ + μ * (D.turn false).γ
  γ := -(U * (D.turn true).δ + μ * (D.turn true).γ)

theorem mA_weight : (D.weight U μ).mA = D.halfTurn false 1 μ := rfl

theorem mH_weight : -(D.weight U μ).mH = D.halfTurn true U μ := by
  ext i j
  by_cases h : i = j
  · simp [Weight.mH, weighted, halfTurn, weight, h]
  · simp [Weight.mH, weighted, halfTurn, weight, h, neg_smul, add_smul]

end StepCounts

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- A map of the cords to a ring as a map of the algebra of a twist. -/
def augment (g : CordAlg ℤ (Fin n) →ₐ[ℤ] S) : Alg R (Fin n) →ₐ[R] S :=
  FreeAlgebra.lift R fun
    | .a p => g (FreeAlgebra.ι ℤ p)
    | _ => 0

theorem augment_incl (g : CordAlg ℤ (Fin n) →ₐ[ℤ] S) (x : CordAlg ℤ (Fin n)) :
    augment (R := R) g (incl (FreeAlgebra.lift ℤ (FreeAlgebra.ι R) x)) = g x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [augment]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Maps that are compatible with the closure of a twist are augmentations of its algebra. -/
theorem isAugmentation_augment {D : StepCounts n} {t : Twist ℤ (Fin n)} {U μ l : Rˣ}
    {U' μ' l' : Sˣ} (hU : algebraMap R S U = U') (hμ : algebraMap R S μ = μ')
    (hl : algebraMap R S l = l') {g : CordAlg ℤ (Fin n) →ₐ[ℤ] S}
    (hg : t.IsClosed (D.turn true) (D.turn false) (firstScale l') U' μ' g) :
    IsAugmentation Gen.deg ((Twist.baseChange R t * scaleTwist (firstScale l)).dGen
      (D.weight (U : R) μ)) (augment (R := R) g) := by
  have h (b : Bool) (u v : R) (u' v' : S) (hu : algebraMap R S u = u') (hv : algebraMap R S v = v')
      (h0 : u' • (D.turn b).mA.map g + v' • (D.turn b).mH.map g = 0) :
      ((D.halfTurn b u v).map incl).map (augment (R := R) g) = 0 := by
    rw [← h0]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases h : i = j
    · simp [StepCounts.halfTurn, Weight.mA, Weight.mH, weighted, h, hu, hv]
    · simp [StepCounts.halfTurn, Weight.mA, Weight.mH, weighted, h, hu, hv, augment,
        Algebra.smul_def]
      ring
  have hA : (D.weight (U : R) μ).gA.map (augment (R := R) g) = 0 :=
    h false 1 μ 1 μ' (map_one _) hμ (by simpa using hg.map_eq_zero')
  have hH : (D.weight (U : R) μ).gH.map (augment (R := R) g) = 0 := by
    have := h true U μ U' μ' hU hμ hg.map_eq_zero
    rw [← D.mH_weight] at this
    ext i j
    simpa [Weight.gH] using congrFun (congrFun this i) j
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · cases x <;> simp_all [augment, Gen.deg]
  · cases x with
    | a p => simp [Twist.dGen]
    | b p =>
      have h1 := hg.map_φ p
      have h2 : ∀ i : Fin n, Units.map (algebraMap R S : R →* S) (firstScale l i) =
          firstScale l' i := fun i => by
        simp only [firstScale]
        split_ifs
        · exact Units.ext hl
        · exact map_one _
      have h3 : (Twist.baseChange R t * scaleTwist (firstScale l)).φ (FreeAlgebra.ι R p) =
          ((firstScale l p.1.1 * (firstScale l p.1.2)⁻¹ : Rˣ) : R) •
            FreeAlgebra.lift ℤ (FreeAlgebra.ι R) (t.φ (FreeAlgebra.ι ℤ p)) := by
        simp [Twist.baseChange, scaleTwist]
      have h4 : algebraMap R S ((firstScale l p.1.1 * (firstScale l p.1.2)⁻¹ : Rˣ) : R) =
          ((firstScale l' p.1.1 * (firstScale l' p.1.2)⁻¹ : Sˣ) : S) := by
        rw [← h2, ← h2, ← map_inv, ← map_mul]
        rfl
      rw [Twist.dGen, h3, map_sub, map_sub, map_smul, map_smul, augment_incl, Algebra.smul_def, h4,
        Units.val_mul, mul_right_comm, h1, Units.mul_inv_cancel_right, sub_eq_zero]
      simp [augment]
    | c i j =>
      have : ((D.weight (U : R) μ).gH -
          (Twist.baseChange R t * scaleTwist (firstScale l)).L.map incl *
            (D.weight (U : R) μ).gA).map (augment (R := R) g) = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hA, hH, mul_zero, sub_zero]
      exact congrFun (congrFun this i) j
    | d i j =>
      have : ((D.weight (U : R) μ).gA - (D.weight (U : R) μ).gH *
          (Twist.baseChange R t * scaleTwist (firstScale l)).R'.map incl).map
            (augment (R := R) g) = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hA, hH, zero_mul, sub_zero]
      exact congrFun (congrFun this i) j
    | e i j =>
      by_cases h : i = j <;>
        simp [Twist.dGen, Matrix.mul_apply, gC, gD, Weight.gBH, augment, weighted, h]
    | f i j =>
      by_cases h : i = j <;>
        simp [Twist.dGen, Matrix.mul_apply, gC, gD, Weight.gB, augment, weighted, h]

end KnotContact.Thin
