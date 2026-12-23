/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Tubes

/-!
# Push-forward after multiplication with a twisting of a point

Near a fixed point a twisting need not come from a twisting of the point, as the representations on its
fibres may jump there, but it does after multiplication with a suitable twisting of the point.  So the
push-forward of a class of functions is described in such a multiple.

## Main definitions

* `KTheory.CompactOperatorBundle.IsStablePush`: push-forwards of classes of functions.
* `KTheory.ConjugationTwisting.unitTube`: the tube around the unit of one circle.
* `KTheory.ConjugationTwisting.powerForm`: the square length on the Lie algebras of `k` circles.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

namespace CompactOperatorBundle

variable {G W Z H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W] [TopologicalSpace Z]
  [T2Space Z] [MulAction G Z] [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]

/-- The class `z` is a **push-forward of the class `u`** of functions along `J`: after multiplication with
the class `c₀` of the trivial representation in a twisting of a point it is the push-forward along
frames over `J` that come from a twisting of a point. -/
def IsStablePush (τ : CompactOperatorBundle G Z H P) {J : EquivariantMap G W Z}
    (hJ : IsOpenEmbedding J.1) (u : ScalarK G W) (z : equivariantK0 τ.action) : Prop :=
  ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
    (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q₀)
    (c₀ : equivariantK0 σ₀.action) (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
    (τ' : CompactOperatorBundle G Z H Q) (ν : Pairing τ σ₀ τ' EquivariantMap.fst)
    (D : τ'.PointFrames J) (z' : equivariantK0 τ'.action),
    σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧ ν.IsProduct z c₀ z' ∧
      D.IsPush hJ u z'

end CompactOperatorBundle

namespace ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))

/-- The exponentials of the Lie algebra, squeezed into the ball of radius `ε`, times `ℝ^d`. -/
def unitTube [CompactSpace G] (d : ℕ) (ε : ℝ) :
    EquivariantMap G (ThomSpace G d) (Suspended G (Conjugation G) d) :=
  ⟨⟨fun v => (Conjugation.mk (expGroup (squeeze ε (liePoint v.1))), v.2),
    (continuous_expGroup.comp (continuous_squeeze.comp continuous_fst)).prodMk continuous_snd⟩,
    fun u v => Prod.ext ((congrArg (fun A : AdjointSpace G => Conjugation.mk (expGroup (liePoint A)))
      (adjointPoint_squeeze_smul ε u v.1)).trans (mk_expGroup_smul u _)) rfl⟩

variable {G} in
/-- The square length on `k` copies of the Lie algebra times `ℝ^d`. -/
def powerForm {d k : ℕ} (v : Fin k → ThomSpace G d) : ℝ :=
  ∑ i, thomForm (v i)

end ConjugationTwisting

end KTheory
