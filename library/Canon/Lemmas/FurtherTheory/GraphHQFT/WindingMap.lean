/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold.FlatTorus

/-!
# A map of the torus to the circle

## Main results

* `FurtherTheory.GraphHQFT.not_homotopicRel_winding`: the first coordinate of the torus is not
  homotopic to a constant.
-/

open Set

namespace FurtherTheory.GraphHQFT

/-- A map that is the first coordinate on a torus is not homotopic to a constant. -/
theorem not_homotopicRel_winding {Y : Type*} [TopologicalSpace Y] {f : C(Y, UnitAddCircle)}
    (j : C(Manifold.FlatTorus 2, Y)) (hf : ∀ m, f (j m) = m 0) {S : Set Y} (hS : j 0 ∈ S) :
    ¬ f.HomotopicRel (.const _ 0) S := by
  rintro ⟨H⟩
  let s : C(UnitAddCircle, Manifold.FlatTorus 2) :=
    ⟨fun y => Pi.single (M := fun _ : Fin 2 => UnitAddCircle) 0 y,
      continuous_single (A := fun _ : Fin 2 => UnitAddCircle) 0⟩
  have hs : ∀ y, f (j (s y)) = y := fun y =>
    (hf _).trans (Pi.single_eq_same (M := fun _ : Fin 2 => UnitAddCircle) 0 y)
  have h : (AddCircle.loop 1 0 1).Homotopic (.refl _) := ⟨
    { toFun := fun p => H (p.1, j (s (AddCircle.loop 1 0 1 p.2)))
      continuous_toFun := by fun_prop
      map_zero_left := fun t => (H.apply_zero _).trans (hs _)
      map_one_left := fun t => H.apply_one _
      prop' := fun t u hu => by
        have hu' : AddCircle.loop 1 0 1 u = 0 := by
          rcases hu with rfl | rfl
          exacts [(AddCircle.loop 1 0 1).source, (AddCircle.loop 1 0 1).target]
        exact (H.eq_fst t (hu' ▸ (congrArg j (Pi.single_zero _)).symm ▸ hS)).trans (hs _) }⟩
  have h₁ := (AddCircle.fundamentalGroupEquiv_loop 1 0 1).symm.trans (congrArg
    (fun γ => AddCircle.fundamentalGroupEquiv 1 _ (FundamentalGroup.fromPath γ))
      (Quotient.sound h))
  exact absurd (h₁.trans (map_one _)) (by decide)

end FurtherTheory.GraphHQFT
