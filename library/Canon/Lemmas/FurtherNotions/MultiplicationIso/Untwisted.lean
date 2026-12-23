/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.ProjectiveSections

/-!
# The isomorphism over the multiplication of the untwisted group

Without a twisting the product of scalars is an isomorphism over the multiplication of the group.

## Main definitions

* `FurtherNotions.MultiplicationIso.untwisted`: the isomorphism.
-/

noncomputable section

open KTheory

namespace FurtherNotions.MultiplicationIso

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Without a twisting the product of scalars is an isomorphism over the multiplication. -/
def untwisted : MultiplicationIso (trivialTwisting G (Conjugation G) ℂ) where
  tensor := LinearMap.mul ℂ ℂ
  inner_tensor v v' w w' := by
    simp [RCLike.inner_apply]
    ring
  dense_tensor := by
    refine top_unique fun v _ => Submodule.le_topologicalClosure _ ?_
    exact Submodule.subset_span ⟨(v, 1), by simp⟩
  left := AlgHom.id ℂ _
  left_tensor T v w := by
    rw [show (LinearMap.mul ℂ ℂ) v w = w • v by simp [mul_comm], AlgHom.id_apply, map_smul]
    simp [mul_comm]
  right := AlgHom.id ℂ _
  right_tensor T v w := by
    rw [show (LinearMap.mul ℂ ℂ) v w = v • w by simp, AlgHom.id_apply, map_smul]
    simp
  frame p q := (Conjugation.mulMap.1 (p.1, q.1), Frame.one)
  continuous_frame := ((Conjugation.mulMap (G := G)).1.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      continuous_const
  proj_frame _ _ := rfl
  frame_smul g p q := by
    refine Eq.trans ?_ (smul_trivialTwisting g _).symm
    rw [smul_trivialTwisting g p, smul_trivialTwisting g q]
    exact Prod.ext (Conjugation.mulMap.2 g (p.1, q.1)) rfl
  frame_act_left p q u :=
    ⟨u, rfl, Prod.ext rfl ((Frame.act_eq_self_iff _ u).2
      ⟨(u : ℂ →L[ℂ] ℂ) 1, ContinuousLinearMap.ext_ring (by simp)⟩).symm⟩
  frame_act_right p q v :=
    ⟨v, rfl, Prod.ext rfl ((Frame.act_eq_self_iff _ v).2
      ⟨(v : ℂ →L[ℂ] ℂ) 1, ContinuousLinearMap.ext_ring (by simp)⟩).symm⟩

end FurtherNotions.MultiplicationIso
