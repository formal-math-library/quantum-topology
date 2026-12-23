/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.SurfaceIsotopy

/-!
# A tubular embedding of a surface near the first holonomy

The tubular embedding of the correspondence of a surface may be chosen so that its first holonomy
is that of the connection times the exponential of a squeezed vector of the Lie algebra.

## Main results

* `FurtherProofs.PushForward.exists_squeezedEmbedding`
-/

noncomputable section

open Topology Module Set KTheory KTheory.ConjugationTwisting QuantisationTheory.SurfaceCorrespondence
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {g p m d : ℕ}

set_option synthInstance.maxHeartbeats 100000 in
/-- **A tubular embedding of a surface** whose first holonomy stays near that of the
connection. -/
theorem exists_squeezedEmbedding :
    ∃ (π : MatrixConj G →ₗ[ℝ] AdjointSpace G)
      (j : EquivariantMap (Fin (m + 1) → G)
        (SuspendedConnection G g p m d × SourceNormal G g p m d)
        (CirclePower G d (m + 1) × TargetNormal G g p m d)) (h : IsOpenEmbedding j.1) (δ : ℝ),
      0 < δ ∧ IsSurfaceTube π j h ∧ ∀ y, ((j.1 y).1 0).1.out =
        y.1.1.headHolonomy * expGroup (squeeze δ (liePoint y.2.out.2.1)) := by
  obtain ⟨π, h₁, hπ⟩ := exists_equivariantProjection (G := G)
  have hπc : Continuous π :=
    continuous_induced_rng.2 ((projMatrix π).continuous_of_finiteDimensional :)
  obtain ⟨ε, δ, hε, hδ, hinj⟩ :=
    injective_tubularMap (g := g) (p := p) (m := m) (d := d) π h₁ hπ
  refine ⟨π, tubularMap π hπc hπ ε δ, (isOpenEmbedding_surfaceFamily
    ((continuous_tubularFun π hπc ε δ).comp continuous_fst) fun _ _ => hinj).2
      ⟨0, left_mem_Icc.2 zero_le_one⟩, δ, hδ,
    ⟨h₁, hπ, scale ε, fun B => δ / (1 + ‖liePoint B‖), scale_pos hε,
      fun B => div_pos hδ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)),
      continuous_const.div (continuous_const.add (continuous_norm.comp
        (continuous_id : Continuous (liePoint : AdjointSpace G → lieSubmodule G))))
        fun _ => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne',
      fun y => ⟨?_, fun k => rfl, fun i => rfl, fun s => ⟨rfl, rfl, rfl⟩⟩⟩, fun y => rfl⟩
  exact (ConjugationTwisting.toMatrix_mul _ _).trans
    (congrArg (toMatrix G y.1.1.headHolonomy * ·) (toMatrix_expGroup _))

end FurtherProofs.PushForward
