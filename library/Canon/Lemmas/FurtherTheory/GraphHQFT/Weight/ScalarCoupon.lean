/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ScalarCoupon
import Canon.Lemmas.FurtherTheory.GraphHQFT.Weight.Isos

/-!
# The weight of a coupon coloured by a scalar

The weight that detects isomorphisms is `1` on the graph of one coupon coloured by `1` and `0` on
the one coloured by `0`.

## Main results

* `FurtherTheory.GraphHQFT.Weight.total_isos_scalarCoupon_one`
* `FurtherTheory.GraphHQFT.Weight.total_isos_scalarCoupon_zero`
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

namespace FurtherTheory.GraphHQFT.Weight

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

theorem total_isos_scalarCoupon_one : (isos S φ).total (scalarCoupon S φ 1) = 1 := by
  refine (Fintype.prod_unique (ι := Fin 1) _).trans (if_pos fun _ p γ => ?_)
  change IsIso ((1 : k) • 𝟙 (𝟙_ C))
  rw [one_smul]
  infer_instance

theorem total_isos_scalarCoupon_zero (h : 𝟙 (𝟙_ C) ≠ 0) :
    (isos S φ).total (scalarCoupon S φ 0) = 0 := by
  refine (Fintype.prod_unique (ι := Fin 1) _).trans (if_neg fun H => h ?_)
  obtain ⟨p, ⟨γ⟩⟩ := (scalarCoupon S φ 0).exists_track (.inr (0 : Fin 1))
  have : IsIso ((0 : k) • 𝟙 (𝟙_ C)) := H (fun _ => rfl) p γ
  exact (IsIso.hom_inv_id ((0 : k) • 𝟙 (𝟙_ C))).symm.trans
    (by simp only [zero_smul, Limits.zero_comp])

end FurtherTheory.GraphHQFT.Weight
