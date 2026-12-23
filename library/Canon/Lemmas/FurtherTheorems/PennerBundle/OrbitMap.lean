/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.PrincipalBundle
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Orbit maps with an equivariant map to the group

A space on which a topological group acts continuously and which has a continuous equivariant map
to the group is the product of its orbit space with the group.

## Main results

* `FurtherTheorems.PennerBundle.isPrincipalBundle_orbitMap`: the orbit map is a principal bundle.
-/

open Topology

namespace FurtherTheorems.PennerBundle

variable {G P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P]

/-- **A trivial principal bundle.**  If a continuous map `s` from the space to the group commutes
with the action, the orbit map is a principal bundle, and the action is free. -/
theorem isPrincipalBundle_orbitMap {s : P → G} (hs : Continuous s)
    (h : ∀ (g : G) (p : P), s (g • p) = g * s p) :
    IsPrincipalBundle G (Quotient.mk (MulAction.orbitRel G P)) := by
  have hq : IsOpenMap (Quotient.mk (MulAction.orbitRel G P)) := isOpenMap_quotient_mk'_mul
  have hmk : ∀ (g : G) (p : P), (Quotient.mk (MulAction.orbitRel G P) (g • p)) =
      Quotient.mk (MulAction.orbitRel G P) p := fun g p =>
    Quotient.sound ⟨g, rfl⟩
  -- the point of the orbit of `p` at which `s` takes the value `1`
  let r : Quotient (MulAction.orbitRel G P) → P := Quotient.lift (fun p => (s p)⁻¹ • p) (by
    rintro _ p ⟨g, rfl⟩
    simp only [h, mul_inv_rev, mul_smul, inv_smul_smul])
  have hr : Continuous r := Continuous.quotient_lift (hs.inv.smul continuous_id) _
  let e : P ≃ₜ Quotient (MulAction.orbitRel G P) × G :=
    { toFun := fun p => (Quotient.mk _ p, (s p)⁻¹)
      invFun := fun x => x.2⁻¹ • r x.1
      left_inv := fun p => by simp [r]
      right_inv := by
        rintro ⟨x, k⟩
        obtain ⟨p, rfl⟩ := Quotient.exists_rep x
        simp [r, h, hmk]
      continuous_toFun := continuous_quotient_mk'.prodMk hs.inv
      continuous_invFun := continuous_snd.inv.smul (hr.comp continuous_fst) }
  refine fun x => ⟨⟨e.toOpenPartialHomeomorph, Set.univ, isOpen_univ, rfl, ?_, fun _ _ => rfl⟩,
    trivial, fun p _ g => ⟨trivial, ?_⟩⟩
  · simp
  · exact Prod.ext (hmk g p) (by
      change (s (g • p))⁻¹ = (s p)⁻¹ * g⁻¹
      rw [h, mul_inv_rev])

end FurtherTheorems.PennerBundle
