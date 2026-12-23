import Canon.Lemmas.Braid.BandInvariants
import Canon.Lemmas.Braid.GammaGroup.CycleBraid
import Canon.Lemmas.Braid.GarsideValues

/-!
# The coil braid

The coil `StrandChord.BraidRep.coil m` is the braid `σ_0 σ_1 ⋯ σ_{m-1}` on `m + 1` strands. It is
the torus braid with one twist. The element `δ` of Birman, Ko and Lee, `Braid.dualGarside (m + 1)`,
is the product of the same generators in the opposite order. It is the image of the coil under the
symmetry `σ_i ↦ σ_{m-1-i}` of the braid group, which is the conjugation by the half twist
`Braid.garside (m + 1)`, and it is another braid as soon as there are two generators.

## Main results

* `Published.Links.Coil.coil_eq_torusBraid`: the coil is the torus braid with one twist.
* `Published.Links.Coil.garside_conj_coil`: the conjugate of the coil by the half twist is `δ`.
* `Published.Links.Coil.coil_eq_dualGarside_iff`: the coil is `δ` only for at most two strands.
-/

open Braid StrandChord.BraidRep

namespace Published.Links.Coil

/-- **The coil is a torus braid**: the braid `StrandChord.BraidRep.coil m` on `m + 1` strands is
`Braid.torusBraid (m + 1) 1`, the torus braid with one twist. -/
theorem coil_eq_torusBraid (m : ℕ) : coil m = torusBraid (m + 1) 1 := by
  rw [← cycleBraid_succ_eq_coil, cycleBraid_eq_torusBraid]

/-- The conjugate of `StrandChord.BraidRep.coil m` by the half twist, that is, its image under the
symmetry `σ_i ↦ σ_{m-1-i}`, is the element `δ` of Birman, Ko and Lee, `Braid.dualGarside (m + 1)`. -/
theorem garside_conj_coil (m : ℕ) :
    (garside (m + 1))⁻¹ * coil m * garside (m + 1) = dualGarside (m + 1) := by
  have h (l : List (Fin (m + 1 - 1))) :
      (garside (m + 1))⁻¹ * (l.map BraidGroup.σ).prod * garside (m + 1) =
        (l.map fun i => BraidGroup.σ i.rev).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih,
        ← garside_inv_mul_σ_mul_garside]
      group
  rw [coil_eq_torusBraid, torusBraid, zpow_one, h, dualGarside_eq_prod, List.finRange_reverse,
    List.map_map]
  rfl

/-- The braid `StrandChord.BraidRep.coil m` is the element `δ` of Birman, Ko and Lee,
`Braid.dualGarside (m + 1)`, exactly when there are at most two strands. -/
theorem coil_eq_dualGarside_iff (m : ℕ) : coil m = dualGarside (m + 1) ↔ m ≤ 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! hm
    have h₁ := congrArg (fun b => (BraidGroup.toPerm (m + 1) b 0).val) h
    have h₂ : BraidGroup.toPerm (m + 1) (dualGarside (m + 1)) 0 = ⟨m, _⟩ :=
      toPerm_dualGarside_apply_zero m.succ_pos
    have h₃ : (0 : Fin (m + 1)) ≠ Fin.last m := fun h₀ => by simp [Fin.ext_iff] at h₀; omega
    simp only [← cycleBraid_succ_eq_coil, toPerm_cycleBraid, coe_finRotate, h₂, h₃, if_false,
      Fin.val_zero] at h₁
    omega
  · rw [coil_eq_torusBraid, torusBraid, zpow_one, dualGarside_eq_prod]
    interval_cases m <;> simp [List.finRange_succ]

end Published.Links.Coil
