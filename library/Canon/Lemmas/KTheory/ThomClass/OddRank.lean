/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.PointGroups
import Canon.Lemmas.KTheory.Sections.Product
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pullback

/-!
# The `K`-group with compact supports of a space of odd dimension

A compact group that acts trivially on a real vector space of odd dimension has no equivariant
classes with compact supports on it.

## Main results

* `KTheory.CompactOperatorBundle.eq_zero_of_odd`: the group is zero.
-/

noncomputable section

open FurtherNotions.TwistedDegree

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]

/-- **The equivariant `K`-group with compact supports of a space of odd dimension** with trivial
action is zero. -/
theorem eq_zero_of_odd {n : ℕ} (hn : Odd n) (e : V ≃ₜ EuclideanSpace ℝ (Fin n))
    (h : ∀ (g : G) (v : V), g • v = v) (x : (trivialTwisting G V ℂ).twistedK) : x = 0 := by
  have : LocallyCompactSpace V := e.isClosedEmbedding.locallyCompactSpace
  let σ := trivialTwisting G (WithTrivialAction G PUnit.{1}) ℂ
  have h₁ : IsBundleMap (σ.prodSpace V) ((trivialTwisting G V ℂ).along (.id G))
      (fun q => Along.mk (.id G) q.2) (fun q => Along.mk (.id G) (q.2, q.1.2)) :=
    ⟨continuous_snd.prodMk (continuous_snd.comp continuous_fst), fun _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have h₂ : IsBundleMap (trivialTwisting G V ℂ) ((σ.prodSpace V).along (.id G))
      (fun v => Along.mk (.id G) (default, v)) (fun q => Along.mk (.id G) ((default, q.2), q.1)) :=
    ⟨(continuous_const.prodMk continuous_snd).prodMk continuous_fst, fun _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  have hp₁ := (Homeomorph.uniqueProd (WithTrivialAction G PUnit.{1}) V).isHomeomorph.isProperMap
  have hp₂ :=
    (Homeomorph.uniqueProd (WithTrivialAction G PUnit.{1}) V).symm.isHomeomorph.isProperMap
  have hid : IsBundleMap (trivialTwisting G V ℂ) ((trivialTwisting G V ℂ).along (.id G))
      (Along.mk _) (Along.mk _) := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let A := σ.sectionsAction
  let y : (σ.prodSpace V).sectionsAction.k0 := h₁.twistedMap hp₁ x
  have hy : y = 0 := by
    refine (σ.k0EquivProd V).injective ((A.k0EquivOfTrivial h).injective ?_)
    refine (A.k0EquivHomeomorph e).symm.injective ?_
    exact (σ.point_k0_eq_zero_of_odd (default, Frame.one) hn _).trans
      (σ.point_k0_eq_zero_of_odd (default, Frame.one) hn _).symm
  refine Subtype.ext (((k0Map_k0Map h₁ hp₁ h₂ hp₂ x.1).trans (k0Map_id hid x.1)).symm.trans ?_)
  exact (congrArg (h₂.k0Map hp₂) (congrArg Subtype.val hy)).trans (map_zero _)

end KTheory.CompactOperatorBundle
