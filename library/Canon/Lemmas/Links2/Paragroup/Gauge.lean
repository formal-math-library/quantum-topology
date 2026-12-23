import Canon.Lemmas.Links2.Paragroup.BlockDiagonal
import Canon.Published2.Paragroup.FourGraphs
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Gauges preserve biunitarity

A gauge multiplies the blocks of a connection by unitary matrices on both sides, so it carries
biunitary connections to biunitary connections.

## Main results

* `Published2.Paragroup.FourGraphs.Gauge.block_act`
* `Published2.Paragroup.FourGraphs.Gauge.isBiunitary_act`
-/

open scoped ComplexConjugate Matrix Kronecker

namespace Published2.Paragroup.FourGraphs

open Matrix

variable {V W : Type} {Γ : FourGraphs V W} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The unitary matrix of a gauge on the paths from `a` down and then right to `d`. -/
noncomputable def Gauge.left (u : Γ.Gauge) (a : V) (d : W) :
    Matrix (Σ c, Γ.Edge a c × Fin (Γ.lower.adj c d)) (Σ c, Γ.Edge a c × Fin (Γ.lower.adj c d)) ℂ :=
  blockDiagonal' fun c => (u.vertical a c).1 ⊗ₖ (u.lower c d).1

/-- The unitary matrix of a gauge on the paths from `a` right and then down to `d`. -/
noncomputable def Gauge.right (u : Γ.Gauge) (a : V) (d : W) :
    Matrix (Σ b, Fin (Γ.upper.adj a b) × Γ.Edge b d) (Σ b, Fin (Γ.upper.adj a b) × Γ.Edge b d) ℂ :=
  blockDiagonal' fun b => (u.upper a b).1 ⊗ₖ (u.vertical b d).1

theorem kronecker_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : unitaryGroup m ℂ) (B : unitaryGroup n ℂ) :
    (A.1 ⊗ₖ B.1) * (A.1 ⊗ₖ B.1)ᴴ = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  have hA : A.1 * A.1ᴴ = 1 := mem_unitaryGroup_iff.1 A.2
  have hB : B.1 * B.1ᴴ = 1 := mem_unitaryGroup_iff.1 B.2
  rw [hA, hB, one_kronecker_one]

omit [Fintype V] [DecidableEq V] in
theorem Gauge.left_mul_conjTranspose (u : Γ.Gauge) (a : V) (d : W) :
    u.left a d * (u.left a d)ᴴ = 1 := by
  unfold Gauge.left
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
  exact congrArg _ (funext fun c => kronecker_mul_conjTranspose _ _)

omit [Fintype W] [DecidableEq W] in
theorem Gauge.right_mul_conjTranspose (u : Γ.Gauge) (a : V) (d : W) :
    u.right a d * (u.right a d)ᴴ = 1 := by
  unfold Gauge.right
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
  exact congrArg _ (funext fun c => kronecker_mul_conjTranspose _ _)

/-- A gauge multiplies every block of a connection by unitary matrices on both sides. -/
theorem Gauge.block_act (u : Γ.Gauge) (α : Γ.Connection) (a : V) (d : W) :
    (u.act α).block a d = (u.left a d)ᴴ * α.block a d * u.right a d := by
  ext ⟨c, m, l⟩ ⟨b, k, n⟩
  unfold Gauge.left Gauge.right
  rw [mul_blockDiagonal'_apply, blockDiagonal'_conjTranspose]
  simp only [blockDiagonal'_mul_apply, Fintype.sum_prod_type, Connection.block, of_apply, Gauge.act,
    conjTranspose_apply, kroneckerMap_apply, star_mul', RCLike.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n' _ => Finset.sum_congr rfl fun m' _ =>
    Finset.sum_congr rfl fun l' _ => ?_
  ring

/-- A gauge carries biunitary connections to biunitary connections. -/
theorem Gauge.isBiunitary_act (u : Γ.Gauge) {α : Γ.Connection} (h : α.IsBiunitary) :
    (u.act α).IsBiunitary where
  block_mul_conjTranspose a d := by
    have hL : (u.left a d)ᴴ * u.left a d = 1 := mul_eq_one_comm.1 (u.left_mul_conjTranspose a d)
    calc (u.act α).block a d * ((u.act α).block a d)ᴴ
        = (u.left a d)ᴴ * (α.block a d * (u.right a d * (u.right a d)ᴴ) * (α.block a d)ᴴ) *
            u.left a d := by
          simp only [u.block_act, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by
          rw [u.right_mul_conjTranspose, Matrix.mul_one, h.block_mul_conjTranspose, Matrix.mul_one,
            hL]
  conjTranspose_mul_block a d := by
    have hR : (u.right a d)ᴴ * u.right a d = 1 := mul_eq_one_comm.1 (u.right_mul_conjTranspose a d)
    calc ((u.act α).block a d)ᴴ * (u.act α).block a d
        = (u.right a d)ᴴ * ((α.block a d)ᴴ * (u.left a d * (u.left a d)ᴴ) * α.block a d) *
            u.right a d := by
          simp only [u.block_act, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by
          rw [u.left_mul_conjTranspose, Matrix.mul_one, h.conjTranspose_mul_block, Matrix.mul_one,
            hR]
  renormalization a b c d k m n l := by
    unfold Gauge.act
    simp only [map_sum, Finset.mul_sum]
    rw [← Equiv.sum_comp (finCongr (Γ.upper.adj_comm a b))]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun n' _ => ?_
    rw [← Equiv.sum_comp (finCongr (Γ.lower.adj_comm c d))]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [finCongr_apply, finCongr_apply, h.renormalization k' m' n' l', u.upper_cast, u.lower_cast]
    simp only [map_mul, Complex.conj_conj]
    ring

end Published2.Paragroup.FourGraphs
