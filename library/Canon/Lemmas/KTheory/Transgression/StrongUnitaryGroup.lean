/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherNotions.StrongUnitary

/-!
# The unitary group with the strong topology is a topological group

## Main results

* `Supplements.StrongUnitary.continuous_apply`: the operators act continuously on the space.
* The instances `Group` and `IsTopologicalGroup` of `Supplements.StrongUnitary H`.
-/

open KTheory Topology

noncomputable section

namespace Supplements.StrongUnitary

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance : Group (StrongUnitary H) :=
  inferInstanceAs (Group (unitary (H →L[ℂ] H)))

/-- The product is the composite. -/
theorem out_mul (u v : StrongUnitary H) : (u * v).out = u.out * v.out :=
  rfl

/-- The inverse is the adjoint. -/
theorem out_inv (u : StrongUnitary H) : u⁻¹.out = star u.out :=
  rfl

/-- The unit is the identity. -/
theorem out_one : (1 : StrongUnitary H).out = 1 :=
  rfl

/-- A continuous family of operators applied to a continuous family of vectors. -/
theorem continuous_apply {Y : Type*} [TopologicalSpace Y] {u : Y → StrongUnitary H} {x : Y → H}
    (hu : Continuous u) (hx : Continuous x) : Continuous fun y => ((u y).out : H →L[ℂ] H) (x y) :=
  continuousOn_univ.1 (IsStrongOn.continuousOn_apply (u := fun y => (u y).out) (s := Set.univ)
    (fun v => (continuous_iff.1 hu v).continuousOn) hx.continuousOn)

instance : IsTopologicalGroup (StrongUnitary H) where
  continuous_mul := continuous_iff.2 fun x =>
    continuous_apply (u := fun q : StrongUnitary H × StrongUnitary H => q.1)
      (x := fun q => (q.2.out : H →L[ℂ] H) x) continuous_fst (continuous_iff.1 continuous_snd x)
  continuous_inv := continuous_iff.2 fun x =>
    continuousOn_univ.1 (IsStrongOn.star (u := fun u : StrongUnitary H => u.out) (s := Set.univ)
      (fun v => (continuous_iff.1 continuous_id v).continuousOn) x)

end Supplements.StrongUnitary
