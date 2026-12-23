/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CharacterTwist
import Canon.Lemmas.KTheory.Banach.CompactOperatorsRestrict

/-!
# Multiplication by a character and the classes of the compact operators

Flattening idempotents over a projective action takes multiplication by a character of the group
to multiplication by its composite with the projection of the extension.  So the isomorphism of
the equivariant `K_0` of the compact operators with the twisted classes of the extension does.

## Main results

* `KTheory.collapseHom_twistClass`: flattening and characters.
* `KTheory.IsCompactOperatorModel.k0Equiv_twistK0`: the isomorphism and characters.
-/

open Matrix

noncomputable section

namespace KTheory

variable {H E : Type*} [Group H] [TopologicalSpace H] [Group E] [TopologicalSpace E]
  {q : E →* H} {ν : H →* ℂ} (hν : Continuous ν)

section Collapse

variable {δ : Type} [Fintype δ] [DecidableEq δ] {χ : E → ℂ}
  {σ : H →* (Matrix δ δ ℂ →ₐ[ℂ] Matrix δ δ ℂ)} {W : E →* Matrix δ δ ℂ}
  (hσ : ∀ e X, σ (q e) X = W e * X * W e⁻¹) (hsurj : Function.Surjective q)
  (hX : IsTwistedExtension χ W q) (hq : Continuous q)

/-- **Flattening takes a character to its composite with the projection.** -/
theorem collapseHom_twistClass (x : equivariantK0 σ) :
    collapseHom hσ hsurj hX (twistClass hν x) =
      twistClass (ν := ν.comp q) (hν.comp hq) (collapseHom hσ hsurj hX x) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (collapseHom hσ hsurj hX).comp (twistClass hν))
    (ψ := (twistClass (ν := ν.comp q) (hν.comp hq)).comp (collapseHom hσ hsurj hX))
    fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, twistClass_of, collapseHom_of, idemClass]
  congr 1
  simp only [twistIdempotent, numbered]
  congr 1
  refine MonoidHom.ext fun e => Matrix.ext fun i j => ?_
  exact mul_assoc _ _ _

end Collapse

namespace IsCompactOperatorModel

variable {𝓗 A : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  [Nontrivial 𝓗] [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [IsTopologicalGroup E] [CompactSpace E] {α : AlgAction H A} {χ : E → ℂ}
  {W : E →* (𝓗 →L[ℂ] 𝓗)} {ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)}
  (hM : IsCompactOperatorModel α q χ W ev)

/-- **The isomorphism with the twisted classes takes a character to its composite with the
projection.** -/
theorem k0Equiv_twistK0 (hq : Continuous q) (x : α.k0) :
    (hM.k0Equiv (AlgAction.twistK0 hν x) : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) =
      twistClass (ν := ν.comp q) (hν.comp hq)
        (hM.k0Equiv x : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) := by
  have := hM.nonempty_nonzeroInvariant
  have := fun V : NonzeroInvariant W => hM.completeSpace_corner V.1
  obtain ⟨V, y, rfl⟩ := hM.isLimitCone.exists_k0Map_eq x
  refine ((congrArg (fun z => (hM.k0Equiv z : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))))
    (AlgAction.k0Map_twistK0 hν _ (hM.isLimitCone.equivariant_cone V) y).symm).trans
      (hM.k0Equiv_k0Map V _)).trans ?_
  refine Eq.trans ?_ (congrArg (twistClass (ν := ν.comp q) (hν.comp hq))
    (hM.k0Equiv_k0Map V y).symm)
  refine (congrArg (collapseHom (hM.matrixAction_proj V.1) hM.surjective_proj
    (hM.isTwistedExtension_matrixRep V.1)) (map_twistClass hν _ _ _)).trans ?_
  exact collapseHom_twistClass hν _ _ _ hq _

end IsCompactOperatorModel

end KTheory
