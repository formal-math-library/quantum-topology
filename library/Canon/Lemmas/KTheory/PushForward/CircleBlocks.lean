/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PowerSystem

/-!
# Suspension coordinates of powers of a group

The flat connections on `k` circles may be suspended circle by circle or all at once.

## Main definitions

* `KTheory.vectorBlocks`: the coordinates of `ℝ^{dk}` as `k` vectors of `ℝ^d`.
* `KTheory.circlesMap`: the points of `G^k × ℝ^{dk}` as `k` points of `G × ℝ^d`.
-/

open Topology

noncomputable section

namespace KTheory

/-- The coordinates of `ℝ^{dk}` as `k` vectors of `ℝ^d`. -/
def vectorBlocks (d : ℕ) : (k : ℕ) →
    EuclideanSpace ℝ (Fin (d * k)) ≃ₜ (Fin k → EuclideanSpace ℝ (Fin d))
  | 0 =>
    have : Subsingleton (EuclideanSpace ℝ (Fin (d * 0))) :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    have : Unique (EuclideanSpace ℝ (Fin (d * 0))) := Unique.mk' _
    Homeomorph.homeomorphOfUnique _ _
  | k + 1 => (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d * k) (m := d)).toHomeomorph.trans
      (((vectorBlocks d k).prodCongr (Homeomorph.refl _)).trans
        { toFun := fun q => Fin.snoc q.1 q.2
          invFun := fun v => (Fin.init v, v (Fin.last k))
          left_inv := fun _ => Prod.ext (Fin.init_snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) _ _)
            (Fin.snoc_last (α := fun _ => EuclideanSpace ℝ (Fin d)) _ _)
          right_inv := fun v => Fin.snoc_init_self v
          continuous_toFun := Continuous.finSnoc continuous_fst continuous_snd
          continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
            (continuous_apply (Fin.last k)) })

/-- The blocks of a pair of vectors. -/
theorem vectorBlocks_symm_prod (d k : ℕ) (v : EuclideanSpace ℝ (Fin (d * k)))
    (w : EuclideanSpace ℝ (Fin d)) :
    vectorBlocks d (k + 1) (EuclideanSpace.finAddEquivProd.symm (v, w)) =
      Fin.snoc (vectorBlocks d k v) w :=
  congrArg (fun q : EuclideanSpace ℝ (Fin (d * k)) × EuclideanSpace ℝ (Fin d) =>
    (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin d)) (vectorBlocks d k q.1) q.2 :
      Fin (k + 1) → EuclideanSpace ℝ (Fin d))) ((EuclideanSpace.finAddEquivProd
      (𝕜 := ℝ) (n := d * k) (m := d)).apply_symm_apply (v, w))

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The points of `G^k × ℝ^{dk}` as `k` points of `G × ℝ^d`. -/
def circlesMap (d k : ℕ) : EquivariantMap (Fin k → G)
    (Suspended (Fin k → G) (Fin k → Conjugation G) (d * k)) (CirclePower G d k) :=
  ⟨⟨fun y i => (y.1 i, WithTrivialAction.mk (vectorBlocks d k y.2.out i)),
    continuous_pi fun i => ((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp ((vectorBlocks d k).continuous.comp continuous_snd))⟩,
    fun _ _ => rfl⟩

/-- It is a homeomorphism. -/
theorem isHomeomorph_circlesMap (d k : ℕ) : IsHomeomorph (circlesMap G d k).1 := by
  refine Homeomorph.isHomeomorph
    { toFun := (circlesMap G d k).1
      invFun := fun z => (fun i => (z i).1,
        WithTrivialAction.mk ((vectorBlocks d k).symm fun i => (z i).2.out))
      left_inv := fun y => Prod.ext rfl ((vectorBlocks d k).symm_apply_apply y.2.out)
      right_inv := fun z => funext fun i => Prod.ext rfl
        (congrFun ((vectorBlocks d k).apply_symm_apply fun i => (z i).2.out) i)
      continuous_toFun := (circlesMap G d k).1.continuous
      continuous_invFun := (continuous_pi fun i => continuous_fst.comp (continuous_apply i)).prodMk
        ((vectorBlocks d k).symm.continuous.comp
          (continuous_pi fun i => continuous_snd.comp (continuous_apply i))) }

end KTheory
