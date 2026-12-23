/-
The limit sets of the proofs and the official limit set.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Bridge.Proofs.JSJ.LimitSet
import Canon.Lemmas.Kleinian.Uniformisation.LimitSetConj

/-!
# Limit sets in the boundary plane

The proofs work in the upper half-space with the points `(z, t)` of `Canon.UpperHalfSpace3` and take
limit points in the plane `ℂ` at infinity: `Manifold3.JSJBridge.limitSet A` is the set of the
accumulation points in the plane of the points `γ (0, 1)`, for `γ` in a set `A` of elements of a
group `Γ` of isometries. When `A` is a subgroup, this is the official limit set
`Hyperbolic.limitSet` of the subgroup without the point `∞`. The point `∞` is an official limit
point exactly when `0` is a limit point, in the sense of the proofs, of the group conjugated by the
inversion.

## Main results

* `Published2.Links.LimitSet.mem_limitSet_iff_frequently`: the accumulation points of any set of
  elements in the terms of the official definition.
* `Published2.Links.LimitSet.limitSet_eq_preimage`: the limit set of a subgroup.
* `Published2.Links.LimitSet.preimage_limitSet`: every official limit set arises.
* `Published2.Links.LimitSet.infty_mem_limitSet_iff`: the point `∞`.
-/

open Filter Set Topology
open scoped MatrixGroups OnePoint

namespace Published2.Links.LimitSet

open Hyperbolic (idealNhds isometryGroupEquiv moebius otherGroup)

/-- A point of the upper half-space is near the point `z` of the plane at infinity when its
coordinates are near `(z, 0)`. -/
theorem idealNhds_coe (z : ℂ) : idealNhds (z : OnePoint ℂ) =
    comap (fun p : Hyperbolic.UpperHalfSpace => (p.z, p.t)) (𝓝 (z, 0)) := by
  rw [idealNhds, OnePoint.map_some,
    OnePoint.isOpenEmbedding_coe.isInducing.nhds_eq_comap ((z, 0) : ℂ × ℝ), comap_comap]
  rfl

variable {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}

/-- The accumulation points of a set of elements in the terms of the official definition: `z` is one
exactly when images of the point `(0, 1)` under elements of the set lie in every neighbourhood of
the point `z` at infinity. -/
theorem mem_limitSet_iff_frequently (A : Set Γ) (z : ℂ) :
    z ∈ Manifold3.JSJBridge.limitSet A ↔ ∃ᶠ x in idealNhds (z : OnePoint ℂ), ∃ γ ∈ A,
      isometryGroupEquiv.symm γ.1 (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) = x := by
  have h : ∀ γ : Γ, Manifold3.JSJBridge.coord (γ • Manifold3.JSJBridge.origin) =
      ((isometryGroupEquiv.symm γ.1 (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)).z,
        (isometryGroupEquiv.symm γ.1 (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)).t) := fun _ => rfl
  rw [idealNhds_coe, frequently_comap, Manifold3.JSJBridge.limitSet, mem_ofPred_eq,
    mem_closure_iff_frequently]
  refine frequently_congr (Eventually.of_forall fun q => ?_)
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, (h γ).symm, γ, hγ, rfl⟩
  · rintro ⟨_, rfl, γ, hγ, rfl⟩
    exact ⟨γ, hγ, h γ⟩

/-- **The limit set of a subgroup** `K` of a group of isometries: in the sense of the proofs it is
the part in the plane of the official limit set of `K`. -/
theorem limitSet_eq_preimage (K : Subgroup Γ) :
    Manifold3.JSJBridge.limitSet (K : Set Γ) = (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹'
      Hyperbolic.limitSet ((K.map Γ.subtype).map isometryGroupEquiv.symm.toMonoidHom) := by
  ext z
  rw [mem_limitSet_iff_frequently]
  refine frequently_congr (Eventually.of_forall fun x => ?_)
  constructor
  · rintro ⟨γ, hγ, hx⟩
    exact ⟨_, Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hγ), hx⟩
  · rintro ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, hx⟩
    exact ⟨γ, hγ, hx⟩

/-- **The official limit set of a group in the plane** is the limit set, in the sense of the proofs,
of all the elements of the corresponding group. -/
theorem preimage_limitSet (G : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) :
    (fun z : ℂ => (z : OnePoint ℂ)) ⁻¹' Hyperbolic.limitSet G =
      Manifold3.JSJBridge.limitSet (univ : Set (otherGroup G)) := by
  ext z
  rw [mem_limitSet_iff_frequently]
  refine frequently_congr (Eventually.of_forall fun x => ?_)
  constructor
  · rintro ⟨γ, hγ, hx⟩
    refine ⟨⟨isometryGroupEquiv γ, Subgroup.mem_map_of_mem _ hγ⟩, mem_univ _, ?_⟩
    rwa [MulEquiv.symm_apply_apply]
  · rintro ⟨⟨_, γ, hγ, rfl⟩, -, hx⟩
    exact ⟨γ, hγ, Eq.trans (congrArg (fun δ : Hyperbolic.UpperHalfSpace ≃ᵢ
      Hyperbolic.UpperHalfSpace => δ (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos))
      (isometryGroupEquiv.symm_apply_apply γ)).symm hx⟩

/-- The point `∞` is an official limit point of a group exactly when `0` is a limit point, in the
sense of the proofs, of the group conjugated by the inversion, which exchanges `0` and `∞`. With
`preimage_limitSet` this describes the whole official limit set. -/
theorem infty_mem_limitSet_iff
    (G : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) :
    ∞ ∈ Hyperbolic.limitSet G ↔ 0 ∈ Manifold3.JSJBridge.limitSet (univ : Set (otherGroup
      (G.map (MulAut.conj (moebius Hyperbolic.inversionMatrix)).toMonoidHom))) := by
  rw [← preimage_limitSet, mem_preimage, ← Kleinian.Uniformisation.image_limitSet_eq]
  have h : Hyperbolic.moebiusAtInfinity Hyperbolic.inversionMatrix ∞ = ((0 : ℂ) : OnePoint ℂ) := by
    have h10 : (Matrix.SpecialLinearGroup.toGL Hyperbolic.inversionMatrix :
        Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
      show (Hyperbolic.inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1
      simp [Hyperbolic.inversionMatrix]
    have h00 : (Matrix.SpecialLinearGroup.toGL Hyperbolic.inversionMatrix :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      show (Hyperbolic.inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0
      simp [Hyperbolic.inversionMatrix]
    rw [Hyperbolic.moebiusAtInfinity, OnePoint.smul_infty_eq_ite, h10, h00]
    simp
  have hinj : Function.Injective (Hyperbolic.moebiusAtInfinity Hyperbolic.inversionMatrix) :=
    MulAction.injective (Matrix.SpecialLinearGroup.toGL Hyperbolic.inversionMatrix)
  rw [← h, hinj.mem_set_image]

end Published2.Links.LimitSet
