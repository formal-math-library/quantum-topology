/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Value
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.NoStrands

/-!
# Matrices without rows, and matrices on a block

An even and invariant line with a vanishing differential is the factorization of a Koszul matrix
without rows.  The pullback of a factorization of a matrix to the points with a block is one of the
pulled back matrix.

## Main definitions

* `FurtherTheory.KoszulPresentation.block`: the pullback of a Koszul matrix.
* `FurtherNotions.OblomkovRozansky.emptyPresentation`: the matrix without rows.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {a r n : ℕ} (h : a + r ≤ n)

/-- The differential of the pullback is that at the block of a point. -/
theorem diff_blockPullbackObj (M : MixedFactorization (reducedSpace r) fun z =>
    -reducedPotential r z) (z : (blockSpace a r n).Point) :
    (blockPullbackObj h M).diff ∅ z = M.diff ∅ (blockPoint h z) :=
  (comap_apply (blockProjection h) (inflateForm h M.diff) ∅ z).trans
    (congrFun (Forms.comap_apply_map (e := blockRoot h) id M.diff ∅) (blockPoint h z))

/-- The pullback of a Koszul matrix to the points where `g` is upper triangular but for a block. -/
def KoszulPresentation.block {α β : Root r 1 → (reducedSpace r).Point → ℂ}
    {w : Root r 1 → StrongGroup Unit r 2 → ℂˣ}
    {M : MixedFactorization (reducedSpace r) fun z => -reducedPotential r z}
    (P : KoszulPresentation α β (weightAction w) M) :
    KoszulPresentation (fun k z => α k (blockPoint h z)) (fun k z => β k (blockPoint h z))
      (weightAction fun k s => w k (blockStrong Unit 2 h s))
      (blockPullbackObj h M) :=
  .ofDiff P.gens (fun g => P.rep_gens (blockHom Unit 2 h g)) P.sign_gens fun z v => by
    refine Eq.trans ?_ (P.diff_gens (blockPoint h z) v)
    exact congrArg (fun k : M.carrier →ₗ[ℂ] M.carrier => k (P.gens v)) (diff_blockPullbackObj h M z)

end FurtherTheory

namespace FurtherNotions.OblomkovRozansky

open FurtherTheory

/-- There are no roots for no strands. -/
instance {ℓ : ℕ} : IsEmpty (Root 0 ℓ) :=
  ⟨fun k => k.row.elim0⟩

/-- The exterior algebra on no generators has only one endomorphism. -/
theorem algHom_eq_id {ι : Type} [IsEmpty ι]
    (f : ExteriorAlgebra ℂ (ι → ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (ι → ℂ)) : f = AlgHom.id ℂ _ :=
  ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by
    rw [Subsingleton.elim v 0, map_zero, map_zero])

/-- An even and invariant line with a vanishing differential is the factorization of the matrix
without rows. -/
def emptyPresentation {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι] [IsEmpty ι]
    {X : MixedFactorization S F} (e : ℂ ≃ₗ[ℂ] X.carrier) (hrep : ∀ h v, X.rep h v = v)
    (hsign : ∀ v, X.sign v = v) (hdiff : ∀ z, X.diff ∅ z = 0) :
    KoszulPresentation (ι := ι) 0 0 (weightAction 1) X :=
  .ofDiff ((Pi.basisFun ℂ ι).ExteriorAlgebra.equivFun ≪≫ₗ LinearEquiv.funUnique _ ℂ ℂ ≪≫ₗ e)
    (fun h v => by
      rw [algHom_eq_id (ExteriorAlgebra.map _)]
      exact hrep h _)
    (fun v => by
      rw [algHom_eq_id CliffordAlgebra.involute]
      exact hsign _)
    fun z v => by simp [hdiff, ← Pi.zero_def]

/-- The trivial factorization for no strands is that of a matrix without rows. -/
def noStrandsPresentation : KoszulPresentation (ι := Root 0 1) 0 0 (weightAction 1) noStrands :=
  emptyPresentation (LinearEquiv.refl ℂ ℂ) (fun _ _ => rfl) (fun _ => rfl) fun _ =>
    congrFun (congrFun (show noStrands.diff = 0 from EquivariantTensor.diff_trivialLine _) ∅) _

end FurtherNotions.OblomkovRozansky

end
