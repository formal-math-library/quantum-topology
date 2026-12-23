/-
The weight of the zigzag of two bent cylinders.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.CylinderEnds

/-!
# The weight of the zigzag

The Maslov index in the gluing of the two halves of the zigzag over an extended surface vanishes:
the weight of the zigzag is the sum of the weights of the two bent cylinders.

## Main results

* `FurtherTheory.GraphTheory.maslovIndexB_eq_zero_of_forall`: the Maslov index vanishes when its
  quadratic form does.
* `FurtherTheory.GraphTheory.maslovIndexB_zigzag`
-/

open scoped Manifold ContDiff Topology
open BordismB AlgebraicTopology LinearMap.BilinForm ClosedOrientedManifold

noncomputable section

namespace FurtherTheory.GraphTheory

/-- The Maslov index vanishes when its quadratic form does. -/
theorem maslovIndexB_eq_zero_of_forall {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {L₁ L₂ L₃ : Submodule ℝ V}
    (h : ∀ a ∈ L₁, ∀ b ∈ L₂, a + b ∈ L₃ → B b (a + b) = 0) : B.maslovIndexB L₁ L₂ L₃ = 0 := by
  have h0 : maslovForm B L₁ L₂ L₃ = 0 := by
    ext x
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := x
    have hx' : x₁ ∈ L₁ ∧ x₂ ∈ L₂ ∧ x₁ + x₂ ∈ L₃ := by
      simpa [maslovDomain, Submodule.mem_prod, and_assoc] using hx
    simpa [maslovForm] using h x₁ hx'.1 x₂ hx'.2.1 hx'.2.2
  have hneg : -(0 : QuadraticForm ℝ (maslovDomain L₁ L₂ L₃)) = 0 := by
    ext x
    simp
  have h1 : sigNeg (0 : QuadraticForm ℝ (maslovDomain L₁ L₂ L₃)) =
      sigPos (0 : QuadraticForm ℝ (maslovDomain L₁ L₂ L₃)) := by
    rw [← sigPos_neg, hneg]
  rw [maslovIndexB, h0, h1, sub_self]

/-- Along two composites that agree a class has the same restriction. -/
theorem map_map_eq {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] {f : C(Y, X)} {g : C(Z, Y)} {f' : C(W, X)} {g' : C(Z, W)}
    (h : f.comp g = f'.comp g') (c : singularCohomologyB ℝ X ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 g (singularCohomologyB.map ℝ ℝ 1 f c) =
      singularCohomologyB.map ℝ ℝ 1 g' (singularCohomologyB.map ℝ ℝ 1 f' c) := by
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h, singularCohomologyB.map_comp,
    LinearMap.comp_apply]

variable {M : ClosedOrientedManifold 2}
  {L₀ : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.empty 2).carrier ℝ 1)}
  {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}

/-- The two restrictions of a class of the cylinder agree. -/
theorem map_ends (c : singularCohomologyB ℝ (cylinder M).carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 (cylinder M).inEnd c =
      singularCohomologyB.map ℝ ℝ 1 (cylinder M).outEnd c :=
  LinearMap.congr_fun (map_inEnd_cylinder_eq_map_outEnd M ℝ ℝ 1) c

/-- The classes carried through the first half of the zigzag. -/
theorem mem_pushLagrangian_zigzag {x : singularCohomologyB ℝ (M.sum (M.reverse.sum M)).carrier ℝ 1}
    (hx : x ∈ (((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
      (preserves_sumAssoc M M.reverse M)).pushLagrangian (sumLagrangian L₀ L)) :
    singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M.carrier, (M.sum (M.reverse.sum M)).carrier)) x =
      singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl :
        C(M.reverse.carrier, (M.reverse.sum M).carrier))
          (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr :
            C((M.reverse.sum M).carrier, (M.sum (M.reverse.sum M)).carrier)) x) ∧
    singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr :
        C(M.carrier, (M.reverse.sum M).carrier))
          (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr :
            C((M.reverse.sum M).carrier, (M.sum (M.reverse.sum M)).carrier)) x) ∈ L := by
  obtain ⟨c, hc, rfl⟩ := hx
  let W := ((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
      (preserves_sumAssoc M M.reverse M)
  let l : C((cylinder M).carrier, W.carrier) := ContinuousMap.sumInl
  let r : C((cylinder M).carrier, W.carrier) := ContinuousMap.sumInr
  have h₁ := map_map_eq (f := W.outEnd) (f' := l) (g' := (cylinder M).outEnd)
    (g := (ContinuousMap.sumInl : C(M.carrier, (M.sum (M.reverse.sum M)).carrier))) rfl c
  have h₂ := map_map_eq (f := W.outEnd.comp (ContinuousMap.sumInr :
      C((M.reverse.sum M).carrier, (M.sum (M.reverse.sum M)).carrier))) (f' := l)
    (g' := (cylinder M).inEnd)
    (g := (ContinuousMap.sumInl : C(M.reverse.carrier, (M.reverse.sum M).carrier))) rfl c
  have h₃ := map_map_eq (f := W.outEnd.comp (ContinuousMap.sumInr :
      C((M.reverse.sum M).carrier, (M.sum (M.reverse.sum M)).carrier))) (f' := r)
    (g' := (cylinder M).outEnd)
    (g := (ContinuousMap.sumInr : C(M.carrier, (M.reverse.sum M).carrier))) rfl c
  have h₄ := map_map_eq (f := W.inEnd) (f' := r) (g' := (cylinder M).inEnd)
    (g := (ContinuousMap.sumInr : C(M.carrier,
      ((ClosedOrientedManifold.empty 2).sum M).carrier))) rfl c
  have h₅ : singularCohomologyB.map ℝ ℝ 1 (W.outEnd.comp (ContinuousMap.sumInr :
      C((M.reverse.sum M).carrier, (M.sum (M.reverse.sum M)).carrier))) c =
      singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr :
        C((M.reverse.sum M).carrier, (M.sum (M.reverse.sum M)).carrier))
          (singularCohomologyB.map ℝ ℝ 1 W.outEnd c) :=
    LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1 W.outEnd (ContinuousMap.sumInr :
      C((M.reverse.sum M).carrier, (M.sum (M.reverse.sum M)).carrier))) c
  rw [h₅] at h₂ h₃
  exact ⟨h₁.trans ((map_ends _).symm.trans h₂.symm),
    Eq.subst (motive := (· ∈ L)) (h₄.trans ((map_ends _).trans h₃.symm)) hc.2⟩

/-- The classes carried back through the second half of the zigzag. -/
theorem mem_pullLagrangian_zigzag {x : singularCohomologyB ℝ (M.sum (M.reverse.sum M)).carrier ℝ 1}
    (hx : x ∈ ((cylinder M).sum (cylinder M).bendOut).pullLagrangian (sumLagrangian L L₀)) :
    singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(M.carrier, (M.sum (M.reverse.sum M)).carrier)) x ∈ L := by
  obtain ⟨c, hc, rfl⟩ := hx
  let W := (cylinder M).sum (cylinder M).bendOut
  let l : C((cylinder M).carrier, W.carrier) := ContinuousMap.sumInl
  have h₁ := map_map_eq (f := W.inEnd) (f' := l) (g' := (cylinder M).inEnd)
    (g := (ContinuousMap.sumInl : C(M.carrier, (M.sum (M.reverse.sum M)).carrier))) rfl c
  have h₂ := map_map_eq (f := W.outEnd) (f' := l) (g' := (cylinder M).outEnd)
    (g := (ContinuousMap.sumInl : C(M.carrier,
      (M.sum (ClosedOrientedManifold.empty 2)).carrier))) rfl c
  exact Eq.subst (motive := (· ∈ L)) (h₂.trans ((map_ends _).symm.trans h₁.symm)) hc.1

/-- **The weights in a zigzag just add up**: the Maslov index of the gluing vanishes. -/
theorem maslovIndexB_zigzag
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (M.sum (M.reverse.sum M)).carrier ℝ 1)}
    {L' : Submodule ℝ (singularCohomologyB ℝ M.reverse.carrier ℝ 1)} (hL' : ∀ a, a ∈ L → a ∈ L')
    (hβ : β.IsLagrangianB (sumLagrangian L (sumLagrangian L' L))) :
    β.maslovIndexB ((((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
      (preserves_sumAssoc M M.reverse M)).pushLagrangian (sumLagrangian L₀ L))
      (sumLagrangian L (sumLagrangian L' L))
      (((cylinder M).sum (cylinder M).bendOut).pullLagrangian (sumLagrangian L L₀)) = 0 := by
  refine maslovIndexB_eq_zero_of_forall β fun a ha b hb hab => ?_
  obtain ⟨h₁, h₂⟩ := mem_pushLagrangian_zigzag ha
  have h₃ := mem_pullLagrangian_zigzag hab
  have h₄ := (Submodule.add_mem_iff_left L hb.1).1
    ((congrArg (· ∈ L) (LinearMap.map_add _ a b)).mp h₃)
  have ha' : a ∈ sumLagrangian L (sumLagrangian L' L) :=
    ⟨h₄, hL' _ (h₁ ▸ h₄), h₂⟩
  exact hβ.1 b hb _ (Submodule.add_mem _ ha' hb)

end FurtherTheory.GraphTheory

end
