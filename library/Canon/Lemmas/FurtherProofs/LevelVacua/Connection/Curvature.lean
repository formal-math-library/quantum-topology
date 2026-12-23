/-
The curvature of the twisted connection on tensors.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.Virasoro
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Curvature
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SeriesFamilies
import Canon.Lemmas.FurtherProofs.LevelVacua.Connection.Regular

/-!
# The curvature of the connection

Along a motion `a` a family of forms with one pole changes by `-d (a C)` and a combination of the
forms which keeps the principal parts.  Read on the diagonal this gives the change of the series
of the projective connection.  For two motions the central term of the commutator of the Sugawara
operators is then cancelled, so the curvature of the connection is the operator of the bracket of
the motions.  Only the forms with one pole enter: no symmetry of their coefficients is used.

## Main results

* `LevelVacua.motionOperator_commutator`: the commutator of two motions.
* `LevelVacua.connectionOperator_curvature`: the curvature.
-/

open HahnSeries FarTopology.ConformalBlocks
open CFT.InsertionData (powerTuples)

noncomputable section

namespace LevelVacua

open BordismB CFT LieAlgebra QuantumGroup

variable {D : LevelData} {S : MarkedSurface} {m : ℕ}

/-- **The commutator of the operators of two motions**: the operator of their bracket and the
central term. -/
theorem motionOperator_commutator (l : S.points → D.Label)
    (a b : PointIndex S m → LaurentSeries ℂ) :
    motionOperator D l a * motionOperator D l b - motionOperator D l b * motionOperator D l a =
      motionOperator D l (a * Connection.differential b - b * Connection.differential a) +
        (D.centralCharge / 12 * ∑ i, LaurentSeries.virasoroForm
          (single (-1 : ℤ) (1 : ℂ) * a i) (single (-1 : ℤ) (1 : ℂ) * b i)) • 1 := by
  classical
  have hvir : ∀ (i : PointIndex S m) (p q : ℤ),
      sugawaraOperator D (pointWeight D l i) p * sugawaraOperator D (pointWeight D l i) q -
          sugawaraOperator D (pointWeight D l i) q * sugawaraOperator D (pointWeight D l i) p =
        ((p - q : ℤ) : ℂ) • sugawaraOperator D (pointWeight D l i) (p + q) +
          (if p + q = 0 then D.centralCharge / 12 * ((p ^ 3 - p : ℤ) : ℂ) else 0) • 1 := by
    intro i p q
    have h := (AffineLaurent.currents (D.rep (pointWeight D l i))
      (D.isSmoothModule_rep _)).sugawara_virasoro D.form_nondegenerate
        (Module.finBasis ℂ D.algebra) D.form_symm (h := (D.coxeter : ℂ))
        D.form_inv (D.sum_lie_lie_dualBasis _) D.level_add_coxeter_ne_zero p q
    rwa [Fintype.card_fin] at h
  rw [motionOperator_eq_neg_tupleOperator, motionOperator_eq_neg_tupleOperator,
    motionOperator_eq_neg_tupleOperator]
  have hneg : ∀ A B : Module.End ℂ (StateSpace D l m), -A * -B = A * B := fun A B =>
    LinearMap.ext fun v => by simp [Module.End.mul_apply]
  erw [hneg, hneg]
  rw [tupleOperator_seriesOperator_commutator
      (fun i => exists_sugawaraOperator_apply_eq_zero D (pointWeight D l i)) hvir]
  refine congrArg (· + _) ?_
  rw [tupleOperator_apply, tupleOperator_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_neg, ← map_neg, witt_single_mul]
  refine congrArg _ (congrArg _ ?_)
  simp only [Pi.sub_apply, Pi.mul_apply, Connection.differential, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- **The curvature of the connection.**  For two motions with derivatives `db` of `b` along `a`
and `da` of `a` along `b`, when the central terms cancel the curvature is the operator of
`a b' - b a' + db - da`. -/
theorem connectionOperator_curvature (l : S.points → D.Label)
    {a b da db σ σa σb : PointIndex S m → LaurentSeries ℂ}
    (hscalar : ∑ i, LaurentSeries.virasoroForm (single (-1 : ℤ) (1 : ℂ) * a i)
          (single (-1 : ℤ) (1 : ℂ) * b i) +
        Connection.residueSum σa b - Connection.residueSum σb a +
        Connection.residueSum σ
          (b * Connection.differential a - a * Connection.differential b) = 0) :
    connectionOperator D l a σ * connectionOperator D l b σ -
          connectionOperator D l b σ * connectionOperator D l a σ +
        (connectionOperator D l db σ +
          (D.centralCharge / 12 * Connection.residueSum σa b) • 1) -
        (connectionOperator D l da σ +
          (D.centralCharge / 12 * Connection.residueSum σb a) • 1) =
      connectionOperator D l
        (a * Connection.differential b - b * Connection.differential a + db - da) σ := by
  have hsub : ∀ x y : PointIndex S m → LaurentSeries ℂ, motionOperator D l (x - y) =
      motionOperator D l x - motionOperator D l y := fun x y => by
    classical
    simp only [motionOperator_eq_neg_tupleOperator, tupleOperator_apply, Pi.sub_apply, mul_sub,
      map_sub, Finset.sum_sub_distrib, neg_sub]
    abel
  have hadd : ∀ x y : PointIndex S m → LaurentSeries ℂ, motionOperator D l (x + y) =
      motionOperator D l x + motionOperator D l y := fun x y => by
    classical
    simp only [motionOperator_eq_neg_tupleOperator, tupleOperator_apply, Pi.add_apply, mul_add,
      map_add, Finset.sum_add_distrib, neg_add]
  have hc := motionOperator_commutator (D := D) l a b
  have e : ∀ x, connectionOperator D l x σ = motionOperator D l x +
      (D.centralCharge / 12 * Connection.residueSum σ x) • 1 := fun _ => rfl
  have hk : D.centralCharge / 12 * ∑ i, LaurentSeries.virasoroForm
        (single (-1 : ℤ) (1 : ℂ) * a i) (single (-1 : ℤ) (1 : ℂ) * b i) =
      -(D.centralCharge / 12) * (Connection.residueSum σa b - Connection.residueSum σb a +
        Connection.residueSum σ
          (b * Connection.differential a - a * Connection.differential b)) := by
    linear_combination (D.centralCharge / 12) * hscalar
  rw [hk, sub_eq_iff_eq_add, map_sub] at hc
  simp only [e, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsub, hadd,
    map_sub, map_add, smul_add, smul_smul]
  rw [hc]
  simp only [hsub]
  module

end LevelVacua

end
