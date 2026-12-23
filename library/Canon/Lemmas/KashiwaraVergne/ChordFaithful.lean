import Canon.Lemmas.ChordDiagram.DerivationRep
import Canon.Published2.KashiwaraVergne.ChordAction

/-!
# Series of horizontal chord diagrams act faithfully

Series of horizontal chord diagrams on `n` strands act on the noncommutative formal series in `n`
variables, the chord joining the strands `i` and `j` by the tangential derivation of `t^{i,j}`.  The
action is faithful, since it is faithful on polynomials, degree by degree.

## Main results

* `Published2.KashiwaraVergne.chordSeriesAction_injective`: equal operators come from equal series.
-/

open ChordDiagram KV
open FreeAlgebra (gradedPart)
open GradedCompletion (component)

namespace Published2.KashiwaraVergne

variable {K : Type*} [Field K] {n : ℕ}

/-- The tangential derivation of `t^{i,j}` on polynomials. -/
private theorem tupleDer_infBraid_lift_gen (i j : Fin n) (P : FreeAlgebra K (Fin n)) :
    tupleDer (infBraid K n i j) (FreeAlgebra.lift K Ass.gen P) =
      FreeAlgebra.lift K Ass.gen (HorizontalAlgebra.strandDerivation K i j P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    rw [HorizontalAlgebra.strandDerivation_algebraMap, map_zero, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, map_smul, tupleDer_one, smul_zero]
  | grade1 c =>
    rw [FreeAlgebra.lift_ι_apply, tupleDer_gen, HorizontalAlgebra.strandDerivation_ι, infBraid,
      HorizontalAlgebra.strandValue]
    split_ifs with h1 h2
    · subst h1
      rw [map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    · subst h2
      rw [map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    · rw [mul_zero, zero_mul, sub_zero, map_zero]
  | mul a b ha hb =>
    rw [map_mul, tupleDer_mul, ha, hb, HorizontalAlgebra.strandDerivation_mul, map_add, map_mul,
      map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- On polynomials the chord diagrams act by derivations of the free algebra. -/
theorem chordAction_lift_gen (x : HorizontalAlgebra K n) (P : FreeAlgebra K (Fin n)) :
    chordAction K n x (FreeAlgebra.lift K Ass.gen P) =
      FreeAlgebra.lift K Ass.gen (HorizontalAlgebra.derivationRep K n x P) := by
  obtain ⟨y, rfl⟩ := HorizontalAlgebra.mk_surjective x
  induction y using FreeAlgebra.induction generalizing P with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | grade1 c =>
    obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
    change chordAction K n (HorizontalAlgebra.chord K i j h) _ = FreeAlgebra.lift K Ass.gen
      (HorizontalAlgebra.derivationRep K n (HorizontalAlgebra.chord K i j h) P)
    rw [HorizontalAlgebra.derivationRep_chord, ← tupleDer_infBraid_lift_gen, chordAction,
      HorizontalAlgebra.liftFamily_chord]
  | mul a b ha hb =>
    rw [map_mul (HorizontalAlgebra.mk K n), map_mul (chordAction K n),
      map_mul (HorizontalAlgebra.derivationRep K n), Module.End.mul_apply, Module.End.mul_apply,
      hb, ha]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, map_add]

/-- **Series of horizontal chord diagrams act faithfully on noncommutative series.** Two series of
diagrams with the same operator are equal. -/
theorem chordSeriesAction_injective :
    Function.Injective (chordSeriesAction (K := K) n) := by
  intro x y h
  refine GradedCompletion.ext fun d => HorizontalAlgebra.derivationRep_injective n ?_
  have key : ∀ (z : GradedCompletion (HorizontalAlgebra.gradedPart K n)) {m : ℕ}
      {P : FreeAlgebra K (Fin n)} (hP : P ∈ gradedPart K (Fin n) m),
      component (gradedPart K (Fin n)) (m + d)
          (chordSeriesAction n z (FreeAlgebra.lift K Ass.gen P)) =
        HorizontalAlgebra.derivationRep K n
          (component (HorizontalAlgebra.gradedPart K n) d z) P := by
    intro z m P hP
    have hz : ∀ d, component (HorizontalAlgebra.gradedPart K n) d z ∈
        HorizontalAlgebra.gradedPart K n d := z.2
    have e : chordSeriesAction n z (FreeAlgebra.lift K Ass.gen P) = Ass.sum fun d =>
        FreeAlgebra.lift K Ass.gen (HorizontalAlgebra.derivationRep K n
          (component (HorizontalAlgebra.gradedPart K n) d z) P) :=
      congrArg Ass.sum (funext fun d => chordAction_lift_gen _ P)
    rw [e, Ass.component_sum, Finset.sum_eq_single d]
    · rw [Ass.component_lift_gen_of_mem
        (HorizontalAlgebra.derivationRep_mem_gradedPart (hz d) hP), if_pos rfl]
    · intro i _ hi
      rw [Ass.component_lift_gen_of_mem
        (HorizontalAlgebra.derivationRep_mem_gradedPart (hz i) hP), if_neg (by omega)]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  refine (FreeAlgebra.basisFreeMonoid K (Fin n)).ext fun w => ?_
  rw [← key x (FreeAlgebra.basisFreeMonoid_mem_gradedPart w),
    ← key y (FreeAlgebra.basisFreeMonoid_mem_gradedPart w), h]

end Published2.KashiwaraVergne
