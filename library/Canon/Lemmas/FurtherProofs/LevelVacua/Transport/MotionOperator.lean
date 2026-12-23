/-
The operators of families of motions.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SeriesFamilies
import Canon.Lemmas.FurtherProofs.LevelVacua.Connection.Regular
import Canon.Lemmas.FurtherProofs.LevelVacua.FlatSections

/-!
# Operators of families of motions

Families of series at the points give families of motion and connection operators which move every
tensor in a family of finite type and differentiate with their series.  The bracket of such an
operator with a tuple of loops is the tuple of loops of the derivatives along the fields.

## Main results

* `LevelVacua.motionOperator_mem_finiteFamilies`.
* `LevelVacua.hasWeakLineDerivAt_motionOperator`.
* `LevelVacua.connectionOperator_tupleAction_sub`.
-/

noncomputable section

open Function BordismB CFT LieAlgebra QuantumGroup HahnSeries FarTopology.ConformalBlocks
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}

variable {D : LevelData} {S : MarkedSurface} {m : ℕ} {l : S.points → D.Label}

/-- The operator of a motion, point by point. -/
theorem motionOperator_eq_neg_sum [DecidableEq (PointIndex S m)]
    (ℓ : PointIndex S m → LaurentSeries ℂ) :
    motionOperator D l ℓ = -∑ i, factorMap (fun j => D.module (pointWeight D l j)) i
      (LaurentSeries.seriesOperator (exists_sugawaraOperator_apply_eq_zero D (pointWeight D l i))
        (single (-1 : ℤ) (1 : ℂ) * ℓ i)) := by
  rw [motionOperator_eq_neg_tupleOperator, tupleOperator_apply]

/-- **Families of motions move every tensor in a family of finite type.** -/
theorem motionOperator_mem_finiteFamilies {ℓ : P → PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, IsSeriesFamily n J fun t => ℓ t i) (u : StateSpace D l m) :
    (fun t => motionOperator D l (ℓ t) u) ∈ finiteFamilies (StateSpace D l m) n J := by
  classical
  have h : (fun t => motionOperator D l (ℓ t) u) = -∑ i, fun t =>
      factorMap (fun j => D.module (pointWeight D l j)) i (LaurentSeries.seriesOperator
        (exists_sugawaraOperator_apply_eq_zero D (pointWeight D l i))
        (single (-1 : ℤ) (1 : ℂ) * ℓ t i)) u :=
    funext fun t => by
      rw [motionOperator_eq_neg_sum, LinearMap.neg_apply, LinearMap.sum_apply, Pi.neg_apply,
        Finset.sum_apply]
  rw [h]
  exact neg_mem (sum_mem fun i _ => factorMap_seriesOperator_mem_finiteFamilies
    (H := fun j => D.module (pointWeight D l j)) (i := i)
    (exists_sugawaraOperator_apply_eq_zero D (pointWeight D l i)) (hℓ i).single_mul u)

/-- **The derivative of a family of motion operators.** -/
theorem hasWeakLineDerivAt_motionOperator {ℓ ℓ' : P → PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, IsSeriesFamily n J fun t => ℓ t i) (hℓ' : ∀ i, IsSeriesFamily n J fun t => ℓ' t i)
    {t e : P} (hd : ∀ i k, HasLineDerivAt ℝ (fun s => (ℓ s i).coeff k) ((ℓ' t i).coeff k) t e)
    (u : StateSpace D l m) :
    HasWeakLineDerivAt (fun s => motionOperator D l (ℓ s) u) (motionOperator D l (ℓ' t) u) t e := by
  classical
  intro φ
  simp only [motionOperator_eq_neg_sum, LinearMap.neg_apply, LinearMap.sum_apply, map_neg,
    map_sum, HasLineDerivAt]
  exact (HasDerivAt.fun_sum fun i _ => hasWeakLineDerivAt_factorMap_seriesOperator
    (H := fun j => D.module (pointWeight D l j)) (i := i)
    (exists_sugawaraOperator_apply_eq_zero D (pointWeight D l i)) (hℓ i).single_mul
    (hℓ' i).single_mul (hasLineDerivAt_coeff_single_mul (hd i)) u φ).fun_neg

/-- **Families of connection operators move every tensor in a family of finite type.** -/
theorem connectionOperator_mem_finiteFamilies {ℓ σ : P → PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, IsSeriesFamily n J fun t => ℓ t i) (hσ : ∀ i, IsSeriesFamily n J fun t => σ t i)
    (u : StateSpace D l m) :
    (fun t => connectionOperator D l (ℓ t) (σ t) u) ∈ finiteFamilies (StateSpace D l m) n J := by
  simpa only [connectionOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq, Pi.add_def] using! add_mem (motionOperator_mem_finiteFamilies (D := D) (l := l) hℓ u)
      (smul_mem_finiteFamilies ((contDiffOn_const (c := D.centralCharge / 12)).mul
        (contDiffOn_sum_residue hℓ hσ)) u)

/-- The operator of a field brackets loops to those of the derivatives along it. -/
theorem fieldOperator_loop_sub (w : D.Label) (ℓ f : LaurentSeries ℂ) (x : D.algebra) :
    fieldOperator D w ℓ * (D.rep w).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) -
        (D.rep w).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) * fieldOperator D w ℓ =
      (D.rep w).toLieHom (AffineLaurent.loop _ _
        ((ℓ * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ f)) ⊗ₜ x)) := by
  let b := Module.finBasis ℂ D.algebra
  have h := AffineLaurent.seriesOperator_commutator_loop (D.rep w)
    (D.isSmoothModule_rep w) (exists_sugawaraOperator_apply_eq_zero D w)
    (fun k f x => AffineLaurent.sugawara_commutator_loop D.form_nondegenerate
      b (D.rep w) (D.isSmoothModule_rep w) (D.sum_lie_lie_dualBasis b)
      D.level_add_coxeter_ne_zero k f x)
    (single (-1) 1 * ℓ) f x
  rw [show ℓ * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ f) =
    single (-1) 1 * ℓ * LaurentSeries.eulerDerivation ℂ f by ring]
  simp only [fieldOperator, neg_mul, mul_neg]
  refine Eq.trans ?_ ((congrArg Neg.neg h).trans (neg_neg _))
  abel

/-- **The connection operator brackets tuples of loops to those of the derivatives along the
fields.** -/
theorem connectionOperator_tupleAction_sub [DecidableEq (PointIndex S m)]
    (ℓ σ f : PointIndex S m → LaurentSeries ℂ) (x : D.algebra) :
    connectionOperator D l ℓ σ * tupleAction (fun i => D.rep (pointWeight D l i)) f x -
        tupleAction (fun i => D.rep (pointWeight D l i)) f x * connectionOperator D l ℓ σ =
      tupleAction (fun i => D.rep (pointWeight D l i))
        (fun i => ℓ i * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ (f i))) x := by
  have hM : motionOperator D l ℓ * tupleAction (fun i => D.rep (pointWeight D l i)) f x -
        tupleAction (fun i => D.rep (pointWeight D l i)) f x * motionOperator D l ℓ =
      tupleAction (fun i => D.rep (pointWeight D l i))
        (fun i => ℓ i * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ (f i))) x := by
    have h : motionOperator D l ℓ = tupleOperator (fun i => D.module (pointWeight D l i))
        (fun i => fieldOperator D (pointWeight D l i) (ℓ i)) := by
      rw [motionOperator_eq_neg_tupleOperator, ← map_neg]
      rfl
    rw [h, ← tupleOperator_loop, tupleOperator_commutator, ← tupleOperator_loop]
    exact congrArg _ (funext fun i => fieldOperator_loop_sub _ (ℓ i) (f i) x)
  rw [connectionOperator, ← hM, add_mul, mul_add]
  simp only [← Module.End.one_eq_id, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

end LevelVacua

end
