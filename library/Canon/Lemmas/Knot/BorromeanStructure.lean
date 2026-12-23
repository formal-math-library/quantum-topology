/-
The hyperbolic structure on the complement of the Borromean rings is obtained from two regular
ideal octahedra.
-/
import Canon.Lemmas.Hyperbolic.Borromean.OctahedraGluing
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Knot.BorromeanVolume

/-!
# The hyperbolic structure on the complement of the Borromean rings from two octahedra

The complement of the Borromean rings in the 3-sphere is the orbit space of hyperbolic 3-space
by the Borromean group `Hyperbolic.Borromean.group`, and the orbits of this group on two regular
ideal octahedra, placed by `Hyperbolic.Borromean.place`, are the classes of the gluing of their
faces.  So the complete hyperbolic structure with the Borromean group is obtained from the two
octahedra, and by the rigidity of the Borromean group so is every complete hyperbolic structure
on the complement, with the octahedra moved by one isometry.

## Main statements

* `Hyperbolic.isBorromeanStructure_of_Γ_eq_map`, `Hyperbolic.isBorromeanStructure_place`: a
  structure whose group is a conjugate of the Borromean group is obtained from the two octahedra.
* `Hyperbolic.exists_isBorromeanStructure`: the complement has such a structure, of volume
  `16 Λ(π/4)`.
* `Hyperbolic.exists_isBorromeanStructure_of_completeStructure`: every complete hyperbolic
  structure on the complement is obtained from the two octahedra.
-/

open scoped Real

noncomputable section

namespace Hyperbolic

open Borromean IsBorromeanStructure

/-- A complete hyperbolic structure on the complement of the Borromean rings whose group is the
conjugate of the Borromean group by an isometry `h` is obtained from the two regular ideal
octahedra placed by `h * place 0` and `h * place 1`. -/
theorem isBorromeanStructure_of_Γ_eq_map
    (S : CompleteStructure ↥Knot.borromeanRings.complement) (h : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hS : S.Γ = group.map (MulAut.conj h).toMonoidHom) :
    IsBorromeanStructure S fun i => h * place i := by
  have hmem : ∀ γ₀ ∈ group, h * γ₀ * h⁻¹ ∈ S.Γ := fun γ₀ hγ₀ => by
    rw [hS]
    exact ⟨γ₀, hγ₀, rfl⟩
  have hmem' : ∀ γ ∈ S.Γ, ∃ γ₀ ∈ group, h * γ₀ * h⁻¹ = γ := fun γ hγ => by
    rw [hS] at hγ
    obtain ⟨γ₀, hγ₀, rfl⟩ := hγ
    exact ⟨γ₀, hγ₀, rfl⟩
  refine ⟨fun x => ?_, fun a b => ?_⟩
  · obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨γ₀, hγ₀, a, ha⟩ := exists_mem_group_apply_eq_place (h⁻¹ p)
    refine ⟨a, ?_⟩
    change S.proj (h (place a.2 a.1)) = S.proj p
    rw [← ha, ← S.proj_apply_of_mem (hmem γ₀ hγ₀) p]
    rfl
  · change S.proj (h (place a.2 a.1)) = S.proj (h (place b.2 b.1)) ↔ _
    rw [S.proj_eq_iff_exists_mem, ← exists_mem_group_iff_eqvGen]
    constructor
    · rintro ⟨γ, hγ, hγab⟩
      obtain ⟨γ₀, hγ₀, rfl⟩ := hmem' γ hγ
      refine ⟨γ₀, hγ₀, h.injective ?_⟩
      rw [← hγab]
      change _ = h (γ₀ (h⁻¹ (h (place a.2 a.1))))
      rw [IsometryEquiv.inv_apply_self]
    · rintro ⟨γ₀, hγ₀, hab⟩
      refine ⟨h * γ₀ * h⁻¹, hmem γ₀ hγ₀, ?_⟩
      change h (γ₀ (h⁻¹ (h (place a.2 a.1)))) = _
      rw [IsometryEquiv.inv_apply_self, hab]

/-- A complete hyperbolic structure on the complement of the Borromean rings whose group is the
Borromean group is obtained from the two regular ideal octahedra placed by `place 0`, the
identity, and `place 1`. -/
theorem isBorromeanStructure_place (S : CompleteStructure ↥Knot.borromeanRings.complement)
    (hS : S.Γ = group) : IsBorromeanStructure S place := by
  have e0 : group.map (MulAut.conj (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace)).toMonoidHom =
      group := by
    rw [map_one]
    exact Subgroup.map_id group
  have h := isBorromeanStructure_of_Γ_eq_map S 1 (by rw [hS, e0])
  have e : (fun i => 1 * place i) = place := funext fun i => one_mul _
  rwa [e] at h

/-- **The hyperbolic structure on the complement of the Borromean rings.**  The complement of
the Borromean rings in the 3-sphere has a complete hyperbolic structure obtained from two regular
ideal octahedra; its group is the Borromean group and its volume is `16 Λ(π/4)`. -/
theorem exists_isBorromeanStructure :
    ∃ S : CompleteStructure ↥Knot.borromeanRings.complement,
      S.Γ = group ∧ IsBorromeanStructure S place ∧
        S.volume = ENNReal.ofReal (16 * lobachevsky (π / 4)) := by
  obtain ⟨S, hS, hv, -⟩ := Knot.exists_completeStructure_complement_borromeanRings_volume_eq
  exact ⟨S, hS, isBorromeanStructure_place S hS, hv⟩

/-- **Every complete hyperbolic structure on the complement of the Borromean rings is obtained
from the two regular ideal octahedra**, suitably placed: its group is conjugate to the Borromean
group, by the rigidity of this group. -/
theorem exists_isBorromeanStructure_of_completeStructure
    (S : CompleteStructure ↥Knot.borromeanRings.complement) :
    ∃ g : Fin 2 → UpperHalfSpace ≃ᵢ UpperHalfSpace, IsBorromeanStructure S g := by
  obtain ⟨S₀, hΓ, -⟩ := Knot.exists_completeStructure_complement_borromeanRings_volume_eq
  obtain ⟨e⟩ := S₀.nonempty_mulEquiv_Γ S
  obtain ⟨h, hh⟩ := exists_map_conj_eq_of_mulEquiv S.free S.properlyDiscontinuous
    ((MulEquiv.subgroupCongr hΓ.symm).trans e)
  exact ⟨_, isBorromeanStructure_of_Γ_eq_map S h hh⟩

end Hyperbolic
