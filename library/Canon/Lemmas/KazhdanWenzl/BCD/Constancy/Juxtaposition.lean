/-
The algebra of a family on two blocks of strands and juxtaposition in a power tower.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.Shift
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.TraceContinuity
import Canon.Lemmas.KazhdanWenzl.BCD.TowerEquivalence
import Canon.Lemmas.KazhdanWenzl.PowerCalculus
import Canon.Lemmas.KazhdanWenzl.PowerHecke

/-!
# Values on two blocks of strands

In a power tower of an object `X`, the values of the inclusions of the first `m` and of the last
`n` of `m + n` strands are the juxtapositions with identities.

* `TubaWenzl.ParamFamily.evalTower_incl_le`, `TubaWenzl.ParamFamily.evalTower_shift`.
* `TubaWenzl.ParamFamily.evalTower_incl_mul_shift`: the juxtaposition of two values.
-/

namespace TubaWenzl.ParamFamily

open CategoryTheory MonoidalCategory KazhdanWenzl

universe z w v u

variable {k : Type w} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [ContinuousInv₀ k]
  {G : Type z} [TopologicalSpace G] (F : ParamFamily k G) {t : G}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {X : C}
  {T : Tower (F.par t) fun n => End (lpow X n)} {p : ExactPairing X X} {γ : k}

/-- Two ring homomorphisms that agree at a unit agree at its inverse. -/
theorem map_units_inv_eq {R S : Type*} [Ring R] [Ring S] (f g : R →+* S) (a : Rˣ)
    (h : f a = g a) : f (a⁻¹ : Rˣ) = g (a⁻¹ : Rˣ) :=
  congrArg Units.val (congrArg (·⁻¹) (Units.ext h :
    Units.map f.toMonoidHom a = Units.map g.toMonoidHom a))

/-- The first strands are juxtaposed with an identity on the right. -/
theorem evalTower_incl_le (hT : T.IsPowerTower p γ) (m n : ℕ) (x : F.BWM m) :
    F.evalTower T (m + n) (BWMAlgebra.incl F.rC F.dC (-F.etaC) (Nat.le_add_right m n) x) =
      juxt (F.evalTower T m x) (𝟙 (lpow X n)) := by
  let f : F.BWM m →+* End (lpow X (m + n)) :=
    (F.evalTower T (m + n)).comp
      (BWMAlgebra.incl F.rC F.dC (-F.etaC) (Nat.le_add_right m n)).toRingHom
  let g : F.BWM m →+* End (lpow X (m + n)) :=
    (juxtRightAlgHom k X m n).toRingHom.comp (F.evalTower T m)
  suffices h : ∀ x, f x = g x from h x
  intro x
  have hg : ∀ i : Fin (m - 1), f (BWMAlgebra.g F.rC F.dC (-F.etaC) i : F.BWM m) =
      g (BWMAlgebra.g F.rC F.dC (-F.etaC) i : F.BWM m) := fun i => by
    change F.evalTower T (m + n) (BWMAlgebra.incl _ _ _ _ _) = juxtRightAlgHom k X m n _
    rw [BWMAlgebra.incl_g, evalTower_g, evalTower_g, hT.gAt_eq (by simp; omega),
      hT.gAt_eq (by omega), map_smul, juxtRightAlgHom_apply, juxt_ePlace_id _ (by omega)]
    rfl
  induction x using BWMAlgebra.induction with
  | halg c =>
    change F.evalTower T (m + n) (BWMAlgebra.incl _ _ _ _ _) = juxtRightAlgHom k X m n _
    rw [AlgHom.commutes, evalTower_algebraMap, evalTower_algebraMap, AlgHom.commutes]
  | hg i => exact hg i
  | hginv i => exact map_units_inv_eq f g _ (hg i)
  | he i =>
    change F.evalTower T (m + n) (BWMAlgebra.incl _ _ _ _ _) = juxtRightAlgHom k X m n _
    rw [BWMAlgebra.incl_e, evalTower_e, evalTower_e, hT.eAt_eq (by simp; omega),
      hT.eAt_eq (by omega), map_smul, juxtRightAlgHom_apply, juxt_ePlace_id _ (by omega)]
    rfl
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]

/-- The last strands are juxtaposed with an identity on the left. -/
theorem evalTower_shift (hT : T.IsPowerTower p γ) (m n : ℕ) (x : F.BWM n) :
    F.evalTower T (m + n) (BWMAlgebra.shift F.rC F.dC (-F.etaC) m x) =
      juxt (𝟙 (lpow X m)) (F.evalTower T n x) := by
  let f : F.BWM n →+* End (lpow X (m + n)) :=
    (F.evalTower T (m + n)).comp (BWMAlgebra.shift F.rC F.dC (-F.etaC) m).toRingHom
  let g : F.BWM n →+* End (lpow X (m + n)) :=
    (juxtLeftAlgHom k X m n).toRingHom.comp (F.evalTower T n)
  suffices h : ∀ x, f x = g x from h x
  intro x
  have hg : ∀ i : Fin (n - 1), f (BWMAlgebra.g F.rC F.dC (-F.etaC) i : F.BWM n) =
      g (BWMAlgebra.g F.rC F.dC (-F.etaC) i : F.BWM n) := fun i => by
    change F.evalTower T (m + n) (BWMAlgebra.shift _ _ _ _ _) = juxtLeftAlgHom k X m n _
    rw [BWMAlgebra.shift_g, evalTower_g, evalTower_g,
      hT.gAt_eq (by simp [BWMAlgebra.shiftIndex]; omega), hT.gAt_eq (by omega), map_smul,
      juxtLeftAlgHom_apply, juxt_id_ePlace _ _ (by omega)]
    rfl
  induction x using BWMAlgebra.induction with
  | halg c =>
    change F.evalTower T (m + n) (BWMAlgebra.shift _ _ _ _ _) = juxtLeftAlgHom k X m n _
    rw [AlgHom.commutes, evalTower_algebraMap, evalTower_algebraMap, AlgHom.commutes]
  | hg i => exact hg i
  | hginv i => exact map_units_inv_eq f g _ (hg i)
  | he i =>
    change F.evalTower T (m + n) (BWMAlgebra.shift _ _ _ _ _) = juxtLeftAlgHom k X m n _
    rw [BWMAlgebra.shift_e, evalTower_e, evalTower_e,
      hT.eAt_eq (by simp [BWMAlgebra.shiftIndex]; omega), hT.eAt_eq (by omega), map_smul,
      juxtLeftAlgHom_apply, juxt_id_ePlace _ _ (by omega)]
    rfl
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]

/-- The product of the values on the two blocks is the juxtaposition of the values. -/
theorem evalTower_incl_mul_shift (hT : T.IsPowerTower p γ) {m n : ℕ} (x : F.BWM m)
    (y : F.BWM n) :
    F.evalTower T (m + n) (BWMAlgebra.incl F.rC F.dC (-F.etaC) (Nat.le_add_right m n) x *
      BWMAlgebra.shift F.rC F.dC (-F.etaC) m y) = juxt (F.evalTower T m x) (F.evalTower T n y) := by
  rw [map_mul, F.evalTower_incl_le hT, F.evalTower_shift hT, End.mul_def, ← juxt_comp,
    Category.id_comp, Category.comp_id]

end TubaWenzl.ParamFamily
