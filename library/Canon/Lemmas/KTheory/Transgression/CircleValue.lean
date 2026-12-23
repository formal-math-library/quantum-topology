/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.CircleClassifying
import Canon.Lemmas.KTheory.Transgression.LoopValues
import Canon.Lemmas.KTheory.Transgression.PathFibre

/-!
# Classes of degree two of the classifying space of the circle

The multiple of the Chern class in the class of a cocycle is the value on an orbit of a cochain of
the universal space that the cocycle bounds there.

## Main results

* `Supplements.exists_eq_zsmul_chern`: each class is a multiple of the Chern class.
* `Supplements.sub_eq_of_eq_smul_chern`: the multiple of the Chern class.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial SingularCochain SingularSimplex TopGSpace
  TopGSpace.CircleUniversalSphere

noncomputable section

namespace Supplements

/-- The Chern class generates the second cohomology. -/
theorem exists_eq_zsmul_chern (a : singularCohomologyB ℤ (Action.orbitSpace.obj space.obj) ℤ 2) :
    ∃ i : ℤ, a = i • chern := by
  obtain ⟨b, rfl⟩ := (CircleClassifying.bijective_map_orbitMap 2).2 a
  obtain ⟨i, rfl⟩ := CircleClassifying.exists_eq_zsmul_euler b
  exact ⟨i, map_zsmul _ _ _⟩

/-- **The multiple of the Chern class** in the class of a cocycle `κ` that pulls back to the
coboundary of `ξ`: the value of `ξ` on the orbit of a point, against its value on the constant
loop. -/
theorem sub_eq_of_eq_smul_chern (κ : singularCocyclesB ℤ (Action.orbitSpace.obj space.obj) ℤ 2)
    (ξ : singularCochain space.obj.V ℤ 1)
    (h : singularCoboundary ℤ space.obj.V ℤ 1 ξ =
      singularCochainMap ℤ ℤ 2 (Action.orbitProjection space.obj).hom κ.1)
    {m : ℤ} (hm : Submodule.Quotient.mk κ = m • chern) (e : Point) :
    ξ (arc ((Supplements.orbitMap space e).comp (Circle.loop 0 1).toContinuousMap)) -
      ξ (arc (.const _ e)) = m := by
  obtain ⟨R⟩ := nonempty_pathToTranslate space isUniversalFree
  let T := fun a : singularCohomologyB ℤ (Action.orbitSpace.obj space.obj) ℤ 2 =>
    singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 (fibreMap e)
      (transgression space isUniversalFree 1 a))
  have h₁ : T (Submodule.Quotient.mk κ) = m := by
    rw [hm]
    refine Eq.trans ?_ ((congrArg (m • ·) (singularCohomologyOneCircle_transgression_chern e)).trans
      (by simp))
    simp only [T, map_zsmul]
  have h₂ := prismCochain_orbitPath_fibre R κ.1 ξ h e
  let L : (TopCat.toSSet.obj (TopCat.of Circle)) _⦋1⦌ := ofPath (Circle.loop 0 1)
  have h₃ : T (Submodule.Quotient.mk κ) = singularCochainMap ℤ ℤ 1 (conjugationFibre space e)
      (prismCochain R.orbitPath 1 κ.1) L := by
    refine (congrArg (fun a => singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1
      (fibreMap e) a)) (transgression_eq_prismCohomology isUniversalFree 1 R _)).trans ?_
    exact singularCohomologyOneCircle_mk _
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 h₂
  have h₄ : singularCoboundary ℤ Circle ℤ 0 ψ L = 0 := by
    have e₀ : (TopCat.toSSet.obj (TopCat.of Circle)).δ 0 L = vertexAt (Circle.exp 0) :=
      δ_zero_ofPath _
    have e₁ : (TopCat.toSSet.obj (TopCat.of Circle)).δ 1 L = vertexAt (Circle.exp 0) :=
      δ_one_ofPath _
    rw [singularCoboundary_zero_apply, e₀, e₁, sub_self]
  have h₅ : ∀ f : C(Circle, space.obj.V), singularCochainMap ℤ ℤ 1 f ξ L =
      ξ (arc (f.comp (Circle.loop 0 1).toContinuousMap)) := fun f =>
    congrArg ξ ((congrArg _ (arc_toContinuousMap (Circle.loop 0 1)).symm).trans (map_arc f _))
  rw [hψ, Pi.sub_apply, Pi.sub_apply, ← h₃, h₁, h₅, h₅, sub_eq_zero] at h₄
  exact h₄.symm

end Supplements
