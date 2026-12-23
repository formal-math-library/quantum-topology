/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Tubes

/-!
# The surface near its trivial connection

The exponentials of small vectors of the Lie algebra are the transports and holonomies of the
connections near the trivial one, which the diagonal of the gauge group fixes.  So a tubular
embedding of a surface is there an open embedding of a representation.

## Main definitions

* `KTheory.ConjugationTwisting.diagonalHom`: the diagonal.
* `KTheory.ConjugationTwisting.baseChart`: the connections near the trivial one.
* `KTheory.ConjugationTwisting.baseTube`: the embedding of the surface near the trivial connection.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

/-- The diagonal of a power of a group. -/
def diagonalHom (G : Type*) [Group G] [TopologicalSpace G] (k : ℕ) : G →ₜ* (Fin k → G) where
  toFun g _ := g
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_id

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ}

variable (G g m) in
/-- The directions of the transports `a_i`, `δ_k` and those of the holonomies `b_i`, `d_k`. -/
abbrev Directions : Type :=
  (Fin g ⊕ Fin m → AdjointSpace G) × (Fin g ⊕ Fin m → AdjointSpace G)

variable [CompactSpace G]

/-- The connections without incoming circles near the trivial one. -/
def baseChart (ε : ℝ) : EquivariantMap G (Directions G g m)
    (Along (diagonalHom G (m + 1)) (SurfaceConnection G g 0 m)) :=
  let e : AdjointSpace G → G := fun A => expGroup (squeeze ε (liePoint A))
  have he : Continuous e := continuous_expGroup.comp
    (continuous_squeeze (E := lieSubmodule G))
  have hg : ∀ (u : G) A, e (u • A) = u * e A * u⁻¹ := fun u A =>
    (congrArg (fun A : AdjointSpace G => Conjugation.mk (expGroup (liePoint A)))
      (adjointPoint_squeeze_smul ε u A)).trans (mk_expGroup_smul u _)
  ⟨⟨fun v => (Sum.elim (Sum.elim (fun i => e (v.1 (.inl i))) fun i => e (v.2 (.inl i)))
      (Sum.elim (fun i => i.elim0) fun k => e (v.1 (.inr k))), fun k => e (v.2 (.inr k))), by
    refine (continuous_pi fun s => ?_).prodMk (continuous_pi fun k =>
      he.comp ((continuous_apply _).comp continuous_snd))
    rcases s with (i | i) | i | k
    · exact he.comp ((continuous_apply _).comp continuous_fst)
    · exact he.comp ((continuous_apply _).comp continuous_snd)
    · exact i.elim0
    · exact he.comp ((continuous_apply _).comp continuous_fst)⟩, fun u v => by
    refine Prod.ext (funext fun s => ?_) (funext fun k => hg u _)
    rcases s with (i | i) | i | k
    · exact hg u _
    · exact hg u _
    · exact i.elim0
    · exact hg u _⟩

/-- An equivariant map read for another group. -/
def alongMap {K Γ W Z : Type*} [Group K] [Group Γ] [TopologicalSpace K] [TopologicalSpace Γ]
    (ψ : K →ₜ* Γ) [TopologicalSpace W] [TopologicalSpace Z] [MulAction Γ W] [MulAction Γ Z]
    (J : EquivariantMap Γ W Z) : EquivariantMap K (Along ψ W) (Along ψ Z) :=
  ⟨⟨fun w => Along.mk ψ (J.1 w.out), J.1.continuous⟩, fun k w => J.2 (ψ k) w.out⟩

/-- A map of a product, read for another group on the target and on the second factor. -/
def alongLeft {K Γ A Y W Z : Type*} [Group K] [Group Γ] [TopologicalSpace K] [TopologicalSpace Γ]
    (ψ : K →ₜ* Γ) [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace W]
    [TopologicalSpace Z] [MulAction K A] [MulAction Γ Y] [MulAction Γ W] [MulAction Γ Z]
    (J : EquivariantMap Γ (Y × W) Z) (c : EquivariantMap K A (Along ψ Y)) :
    EquivariantMap K (A × Along ψ W) (Along ψ Z) :=
  ⟨⟨fun v => Along.mk ψ (J.1 ((c.1 v.1).out, v.2.out)),
    J.1.continuous.comp ((c.1.continuous.comp continuous_fst).prodMk continuous_snd)⟩, fun k v =>
    (congrArg (fun y : Along ψ Y => J.1 (y.out, ψ k • v.2.out)) (c.2 k v.1)).trans
      (J.2 (ψ k) ((c.1 v.1).out, v.2.out))⟩

-- The target carries its action through several layers of products.
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
variable (p) in
/-- A tubular embedding of a surface near the trivial connection. -/
def baseTube (ε : ℝ) (j : EquivariantMap (Fin (m + 1) → G)
      (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)) :
    EquivariantMap G (Directions G g m ×
        Along (diagonalHom G (m + 1)) (IncomingTube G p m d × SourceNormal G g p m d))
      (Along (diagonalHom G (m + 1)) (CirclePower G d (m + 1) × TargetNormal G g p m d)) :=
  alongLeft (diagonalHom G (m + 1)) (surfaceTube p ε j) (baseChart ε)

end KTheory.ConjugationTwisting
