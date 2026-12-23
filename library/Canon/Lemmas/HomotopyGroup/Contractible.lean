/-
Homotopy groups of contractible spaces.
-/
import Canon.Lemmas.HomotopyGroup.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Homotopy groups of contractible spaces

## Main results

* `HomotopyGroup.subsingleton_of_contractibleSpace`: the homotopy groups of positive dimension of
  a contractible space are trivial.
-/

open scoped unitInterval Topology Topology.Homotopy

namespace HomotopyGroup

variable {N : Type*} {X : Type*} [TopologicalSpace X]

/-- The homotopy groups of positive dimension of a contractible space are trivial: a contraction
of the space moves a generalized loop to a constant map through maps that are constant on the
boundary of the cube. -/
theorem subsingleton_of_contractibleSpace [ContractibleSpace X] [Fintype N] [Nonempty N] (x : X) :
    Subsingleton (HomotopyGroup N X x) := by
  rw [subsingleton_iff]
  intro g
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic X
  let K : ContinuousMap.Homotopy g.1 (ContinuousMap.const _ c) :=
    { toFun := fun p => H (p.1, g p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp
      map_one_left := fun t => by simp }
  refine GenLoop.homotopic_const_of_homotopy g K fun s t ht t' ht' => ?_
  have h1 : g t = x := g.2 t ht
  have h2 : g t' = x := g.2 t' ht'
  change H (s, g t) = H (s, g t')
  rw [h1, h2]

end HomotopyGroup
