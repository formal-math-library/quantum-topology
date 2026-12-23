/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ThomClass.Complexification

/-!
# Thom classes and their complex conjugates

For every compact group a class with compact supports on a representation `V` is the Thom class of a
module of spinors exactly when its product with its complex conjugate is the Thom class of the
exterior algebra of the complexification of `V`.  So a class on an equivariant vector bundle is a
Thom class exactly when this holds on the fibre over each point, for the stabiliser of the point.

## Main results

* `KTheory.exists_eq_thomClass_iff_conjClass`: Thom classes of representations.
* `KTheory.EquivariantVectorBundle.isThomClass_iff_conjClass`: Thom classes of vector bundles.
-/

noncomputable section

namespace KTheory

open CompactOperatorBundle

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V]

/-- **Thom classes of representations and their conjugates**: for every compact group a class on a
representation `V` is the Thom class of spinors exactly when its product with its complex conjugate
is the Thom class of the exterior algebra of the complexification of `V`. -/
theorem exists_eq_thomClass_iff_conjClass {q : V → ℝ} {u : ScalarK K V} :
    (∃ S : SpinorModule K V q, u = S.thomClass) ↔
      ∃ T : SpinorModule K (V × V) fun v => q v.1 + q v.2, T.IsComplexification ∧
        (trivialPairing K V V).IsProduct u (conjClass u) T.thomClass := by
  constructor
  · rintro ⟨S, rfl⟩
    have := S.isClosedEmbedding_clifford.isEmbedding.t2Space
    have := S.locallyCompactSpace
    exact ⟨S.prod S.conj, S.isComplexification_prod_conj,
      S.conjClass_thomClass ▸ S.isProduct_thomClass S.conj⟩
  · rintro ⟨T, -, hT⟩
    obtain ⟨S, r, r', rfl, hr', h⟩ := exists_spinorModule_of_isProduct T hT
    have hS := S.isFreeGenerator_thomClass_of_compact
    refine S.exists_repAct_eq_thomClass fun g => ?_
    obtain ⟨χ, hχ, h₁⟩ := S.exists_thomClass_eq S.conj
    have h₂ : ‖equivariantK0.character g r'‖ = ‖equivariantK0.character g r‖ := by
      rw [conjClass_repAct, S.conjClass_thomClass] at hr'
      have hmem := repAct_mem_twistedK hS.1 r'
      rcases h₁ with h₁ | h₁
      · rw [h₁, repAct_repAct] at hr'
        rw [← (hS.2 _ hmem).unique hr' rfl, character_repAct, character_repConj,
          character_charClass, norm_mul, norm_apply_eq_one_of_continuous hχ, mul_one,
          RCLike.norm_conj]
      · rw [h₁, ← AddMonoidHom.neg_apply, ← map_neg, repAct_repAct] at hr'
        rw [← (hS.2 _ hmem).unique hr' rfl, character_repAct, character_repConj, map_neg,
          character_charClass, norm_mul, norm_neg, norm_apply_eq_one_of_continuous hχ, mul_one,
          RCLike.norm_conj]
    have h₃ := h g
    rw [norm_mul, h₂] at h₃
    nlinarith [norm_nonneg (equivariantK0.character g r)]

/-- **Thom classes of vector bundles.**  For every compact group a class on an equivariant vector
bundle is a Thom class exactly when its restriction to the fibre over each point freely generates
the `K`-group of the fibre with compact supports over the representation ring of the stabiliser, and
the product of the restriction with its complex conjugate is the Thom class of the exterior algebra
of the complexified fibre. -/
theorem EquivariantVectorBundle.isThomClass_iff_conjClass {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousSMul G X] {E : EquivariantVectorBundle G X} {u : E.totalK} :
    E.IsThomClass u ↔ ∀ x v,
      v = ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1 →
      IsFreeGenerator v ∧ ∃ (q : E.Fibre x → ℝ)
        (T : SpinorModule (MulAction.stabilizer G x) (E.Fibre x × E.Fibre x)
          fun w => q w.1 + q w.2), T.IsComplexification ∧
          (trivialPairing _ _ _).IsProduct v (conjClass v) T.thomClass := by
  constructor
  · rintro hu x _ rfl
    obtain ⟨q, S, hS⟩ := hu x
    exact ⟨hu.isFreeGenerator x, q,
      exists_eq_thomClass_iff_conjClass.1 ⟨S, congrArg Subtype.val hS⟩⟩
  · intro h x
    obtain ⟨-, q, hT⟩ := h x _ rfl
    obtain ⟨S, hS⟩ := exists_eq_thomClass_iff_conjClass.2 hT
    exact ⟨q, S, Subtype.ext hS⟩

end KTheory
