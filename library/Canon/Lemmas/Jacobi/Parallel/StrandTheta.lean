/-
The parallels of the unknot with framing one.
-/
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.Parallel.DoubledWheeling
import Canon.Lemmas.Jacobi.Wheeling.StrandWheeling

/-!
# The parallels of `Ω exp (θ / 2)`

Taking parallels of a strand is multiplicative for the stacking product. With the Wheeling theorem
on one strand this gives the parallels of `χ (Ω) exp (θ / 2)`: the wheeled symmetrisation of
`exp ((x + y)² / 2)`.

## Main results

* `Jacobi.parallelStrands_mul`: parallels respect stacking.
* `Jacobi.sum_parallelStrands_lineWheels`: the parallels of `χ (Ω) exp (θ / 2)`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable {K : Type*} [CommRing K]

/-- The stacking product of two classes on strands. -/
theorem strand_of_mul_of {S : Type} (D E : TangleDiagram S) :
    of K (fun _ : S => SiteKind.interval) D * of K _ E = of K _ (D.stack E) :=
  stack_of_of K _ (fun _ => Or.inl rfl) D E

/-- Lifts of a stacked diagram are stacked lifts. -/
theorem liftLegs_stack {n : ℕ} (D E : TangleDiagram Unit) (f : D.L → Fin n) (g : E.L → Fin n) :
    (D.stack E).liftLegs (Sum.elim f g) = (D.liftLegs f).stack (E.liftLegs g) := by
  refine mk_legs_congr _ (funext fun j => ?_) ..
  change (((D.legs ()).map Sum.inl ++ (E.legs ()).map Sum.inr).filter
      fun l => Sum.elim f g l = j) =
    ((D.legs ()).filter fun l => f l = j).map Sum.inl ++
      ((E.legs ()).filter fun l => g l = j).map Sum.inr
  rw [List.filter_append, List.filter_map, List.filter_map]
  rfl

/-- **Parallels respect stacking.** -/
theorem parallelStrands_mul (n : ℕ) (a b : TangleSpace K (fun _ : Unit => SiteKind.interval)) :
    parallelStrands K n (a * b) = parallelStrands K n a * parallelStrands K n b := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      have hp : ∀ F : TangleDiagram Unit, parallelStrands K n (of K _ F) =
          ∑ f : F.L → Fin n, of K (fun _ : Fin n => SiteKind.interval) (F.liftLegs f) :=
        fun F => lift_of _ _ _ _ _ _ F
      rw [strand_of_mul_of, hp, hp, hp, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow D.L E.L (Fin n)).symm
        (fun fg => of K _ (D.liftLegs fg.1) * of K _ (E.liftLegs fg.2))
        (fun f => of K _ ((D.stack E).liftLegs f))
        fun fg => by rw [strand_of_mul_of, ← liftLegs_stack]; rfl).symm
    | hadd b c hb hc => rw [mul_add, map_add, hb, hc, map_add, mul_add]
    | hsmul r b hb => rw [mul_smul_comm, map_smul, hb, map_smul, mul_smul_comm]
  | hadd a c ha hc => rw [add_mul, map_add, ha, hc, map_add, add_mul]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]

section wheels

variable (K : Type*) [Field K] [CharZero K]

/-- The symmetrisation of an open diagram onto one strand. -/
def lineSymmetrization : OpenSpace K →ₗ[K] TangleSpace K (fun _ : Unit => SiteKind.interval) :=
  symmetrizationAt K () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
    (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)

variable {K}

/-- **The Wheeling theorem on one strand.** -/
theorem lineSymmetrization_wheelingMap_mul (a b : OpenSpace K) :
    lineSymmetrization K (wheelingMap K () (Or.inl rfl) (a * b)) =
      lineSymmetrization K (wheelingMap K () (Or.inl rfl) a) *
        lineSymmetrization K (wheelingMap K () (Or.inl rfl) b) := by
  have : Fact (∀ s, wheelKinds s = SiteKind.interval ∨ wheelKinds s = SiteKind.asterisk) :=
    ⟨wheelKinds_eq_interval_or_asterisk⟩
  exact symmetrizationAt_wheelingMap_union_of_isWheelMap wheelKinds_variable
    injective_wheelVariable wheelKinds_zero
    (isWheelMap_whPoly_of_nodup (e := 3) (ρ := 4) (t := 5) wheelKinds_variable
      wheelKinds_three wheelKinds_four wheelKinds_five nodup_wheelColours) a b

/-- The wheeled symmetrisation of the unit on one strand. -/
theorem lineSymmetrization_one : lineSymmetrization K 1 = 1 := by
  change symmetrizationAt K () _ _ _ _ (of K _ (TangleDiagram.empty Unit)) = _
  refine (lift_of _ _ _ _ _ _ (TangleDiagram.empty Unit)).trans ?_
  rw [show (TangleDiagram.empty Unit).legs () = [] from rfl, List.permutations_nil]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show (TangleDiagram.empty Unit).numLegs () = 0 from rfl, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul]
  exact congrArg _ (mk_legs_congr _ (funext fun _ => rfl) ..)

/-- The wheeled symmetrisation of a power of the strut is the power of the chord. -/
theorem lineSymmetrization_wheelingMap_strut_pow (s : ℕ) :
    lineSymmetrization K
        (wheelingMap K () (Or.inl rfl) ((of K _ SmallDiagram.strut : OpenSpace K) ^ s)) =
      lineSymmetrization K (of K _ SmallDiagram.strut) ^ s := by
  induction s with
  | zero => rw [pow_zero, pow_zero, wheelingMap_one, lineSymmetrization_one]
  | succ s ih => rw [pow_succ, lineSymmetrization_wheelingMap_mul, ih, wheelingMap_of_strut,
      pow_succ]

/-- **The parallels of `χ (Ω) exp (θ / 2)`.** -/
theorem sum_parallelStrands_lineWheels (d : ℕ) :
    ∑ p ∈ Finset.antidiagonal d, ((2 : K) ^ p.2 * p.2.factorial)⁻¹ •
        (parallelStrands K 2
            (lineSymmetrization K (GradedCompletion.component _ p.1 (wheelsElement K))) *
          parallelStrands K 2 (lineSymmetrization K (of K _ SmallDiagram.strut)) ^ p.2) =
      wheeledSymmetrization K 2 (doubledColours K (halfStrutPower K d)) := by
  rw [wheeledSymmetrization_doubledColours, wheelingMap_halfStrutPower]
  change _ = parallelStrands K 2 (lineSymmetrization K (wheelingMap K () _ _))
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [halfStrutPower, mul_smul_comm, map_smul, map_smul, map_smul,
    lineSymmetrization_wheelingMap_mul, wheelingMap_component_wheelsElement,
    lineSymmetrization_wheelingMap_strut_pow, parallelStrands_mul]
  congr 2
  induction p.2 with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ((lift_of _ _ _ _ _ _ (TangleDiagram.empty Unit)).trans ?_).symm
    have : Subsingleton ((TangleDiagram.empty Unit).L → Fin 2) :=
      ⟨fun f g => funext fun l => (l : Empty).elim⟩
    refine (Fintype.sum_subsingleton _ fun l => (l : Empty).elim).trans ?_
    exact congrArg _ (mk_legs_congr _ (funext fun _ => rfl) ..)
  | succ s ih => rw [pow_succ, pow_succ, parallelStrands_mul, ih]

end wheels

end Jacobi

end
