/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.Pushforward
import Canon.Lemmas.KTheory.PushForward.TrivialBundle

/-!
# `K`-orientations with trivial normal bundle

An equivariant open embedding of the product of `X` with a representation with spinors in the
product of `Y` with another one is a `K`-orientation of a map from `X` to `Y`.

## Main definitions

* `KTheory.KOrientation.ofEmbedding`: the orientation.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

namespace KOrientation

variable {G V W X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [MulAction G W]
  [ContinuousSMul G W] {q : V → ℝ} {r : W → ℝ} (S : SpinorModule G V q) (T : SpinorModule G W r)
  {f : EquivariantMap G X Y} {a b : ℕ}

variable (X) in
/-- The total space of a product bundle, times `ℝᵃ`, in coordinates. -/
def splitTotal (a : ℕ) : EquivariantMap G (Suspended G (KOrientedBundle.ofSpinors X S).Total a)
    (Suspended G X a × V) :=
  ⟨⟨(KOrientedBundle.ofSpinors X S).coordinates a (KOrientedBundle.productCoordinate S),
    ((KOrientedBundle.ofSpinors X S).isProperMap_coordinates a _
      (KOrientedBundle.isProperMap_productCoordinate S)).continuous⟩, fun _ _ => rfl⟩

/-- These coordinates are a homeomorphism. -/
theorem isHomeomorph_splitTotal (a : ℕ) : IsHomeomorph (splitTotal X S a).1 := by
  have h : Continuous fun w : Suspended G X a × V =>
      (⟨w.1.1, w.2⟩ : (KOrientedBundle.ofSpinors X S).Total) :=
    continuous_induced_rng.2 (continuous_fst.fst.prodMk continuous_snd)
  exact Homeomorph.isHomeomorph
    { toFun := (splitTotal X S a).1
      invFun := fun w => (⟨w.1.1, w.2⟩, w.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (splitTotal X S a).1.continuous
      continuous_invFun := h.prodMk continuous_fst.snd }

/-- **An equivariant open embedding** `X × ℝᵃ × V → Y × ℝᵇ × W` over `f` on the zero section, for
representations `V` and `W` with spinors, is a `K`-orientation of `f` with trivial normal bundle. -/
def ofEmbedding (j : EquivariantMap G (Suspended G X a × V) (Suspended G Y b × W))
    (hj : IsOpenEmbedding j.1) (h₀ : ∀ x t, (j.1 ((x, t), 0)).1.1 = f.1 x) :
    KOrientation f a b where
  normal := KOrientedBundle.ofSpinors X S
  Thickening := W
  form := r
  spinors := T
  tube := ⟨j.1.comp (splitTotal X S a).1, fun g w => j.2 g ((splitTotal X S a).1 w)⟩
  isOpenEmbedding_tube := hj.comp (isHomeomorph_splitTotal S a).isOpenEmbedding
  tube_zeroAt x := h₀ x 0

end KOrientation

end KTheory
