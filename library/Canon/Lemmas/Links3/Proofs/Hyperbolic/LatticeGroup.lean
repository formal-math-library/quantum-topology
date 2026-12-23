/-
The lattice groups of the proofs and the groups of hyperbolic 3-manifolds of finite volume.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Rigid.Tiles
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Cusps
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts
import Canon.Lemmas.Links3.Hyperbolic.LatticeGeneration
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Kinds
import Canon.Published3.Hyperbolic.LatticeGroup

/-!
# Lattice groups

The proofs use the volume of a hyperbolic manifold only through the thick part.  For them a group of
isometries is a torsion-free lattice when it acts freely and properly discontinuously and the points
of the thick part with separated orbits are bounded in number.  Such a group has finitely many
cusps, so the translates of a ball and of finitely many parts of horoballs cover hyperbolic space,
and the orbit space has finite volume.

## Main results

* `Published3.Links.LatticeGroup.volume_lt_top`: the orbit space of a lattice has finite volume.
* `Published3.Links.LatticeGroup.isLatticeGroup_iff`: lattice groups.
-/

open Set Metric MeasureTheory Hyperbolic Hyperbolic.HalfSpaceModel LowDimensionalTopology
open Hyperbolic.CompleteStructure (conjUpperHalfSpace_inj)

noncomputable section

namespace Published3.Links.LatticeGroup

/-- The horizontal coordinate in the two models of hyperbolic space has the same norm. -/
theorem norm_z_symm (x : HalfSpaceModel 2) :
    ‖(upperHalfSpaceIsometryEquiv.symm x).z‖ = ‖horiz x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- The part of a horoball over a ball has finite volume. -/
theorem volume_setOf_lt_top (a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) (R : ℝ) :
    volume {p | 1 ≤ (a (upperHalfSpaceIsometryEquiv p)).height ∧
      ‖horiz (a (upperHalfSpaceIsometryEquiv p))‖ ≤ R} < ⊤ := by
  set ι := upperHalfSpaceIsometryEquiv
  set E : Set UpperHalfSpace := {p | p.z ∈ closedBall (0 : ℂ) R ∧ 1 / 2 < p.t} with hE
  have hsub : {p | 1 ≤ (a (ι p)).height ∧ ‖horiz (a (ι p))‖ ≤ R} ⊆
      (ι.trans (a.trans ι.symm)).symm '' E := by
    rintro p ⟨h1, h2⟩
    exact ⟨ι.symm (a (ι p)), ⟨mem_closedBall_zero_iff.2 ((norm_z_symm _).trans_le h2),
      one_half_lt_one.trans_le h1⟩, IsometryEquiv.symm_apply_apply _ p⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [UpperHalfSpace.volume_image_isometryEquiv, hE,
    UpperHalfSpace.volume_setOf_z_mem_and_lt_t measurableSet_closedBall one_half_pos]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top ENNReal.ofReal_lt_top

/-- **The orbit space of a lattice has finite volume.** -/
theorem volume_lt_top {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (hS : IsTorsionFreeLattice (S.Γ.map conjUpperHalfSpace)) : S.volume < ⊤ := by
  set ι := upperHalfSpaceIsometryEquiv
  let p₀ : HalfSpaceModel 2 := mk' 0 1 one_pos
  obtain ⟨k, a, R, hc⟩ := hS.exists_cuspSystem two_ne_zero p₀
  refine (S.volume_le_of_forall_exists_mem (F := ι ⁻¹' tile a p₀ R)
    (isClosed_tile.preimage ι.continuous).measurableSet fun p => ?_).trans_lt ?_
  · obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := exists_mem_tile hc (ι p)
    refine ⟨g⁻¹, S.Γ.inv_mem hg, ?_⟩
    rwa [← map_inv, conjUpperHalfSpace_apply] at h
  · rw [tile, preimage_union, preimage_iUnion]
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · rw [ι.preimage_closedBall]
      exact measure_closedBall_lt_top
    · refine (measure_iUnion_le _).trans_lt ?_
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.2 fun i _ => volume_setOf_lt_top (a i) |R|

/-- The complete hyperbolic structure on the orbit space of a lattice. -/
def latticeStructure (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hΓ : IsTorsionFreeLattice (Γ.map conjUpperHalfSpace)) :
    CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) where
  Γ := Γ
  free g hg p hp := conjUpperHalfSpace_inj ((hΓ.free _ ⟨g, hg, rfl⟩ (upperHalfSpaceIsometryEquiv p)
    (by rw [conjUpperHalfSpace_apply, hp])).trans (map_one _).symm)
  properlyDiscontinuous c r := by
    refine ((hΓ.finite_le (upperHalfSpaceIsometryEquiv c) (2 * r)).preimage
      (f := conjUpperHalfSpace) fun _ _ _ _ h => conjUpperHalfSpace_inj h).subset ?_
    rintro g ⟨hg, _, ⟨x, hx, rfl⟩, hgx⟩
    refine ⟨⟨g, hg, rfl⟩, ?_⟩
    rw [conjUpperHalfSpace_apply, upperHalfSpaceIsometryEquiv.dist_eq]
    have h1 := dist_triangle (g c) (g x) c
    rw [g.dist_eq, dist_comm c x] at h1
    rw [mem_closedBall] at hx hgx
    linarith
  homeomorph := .refl _

/-- **Lattice groups.** A group is a lattice group of the proofs if and only if it is the group of a
complete hyperbolic 3-manifold of finite volume.  The proofs ask for finite generation as well, which
such a group has. -/
theorem isLatticeGroup_iff {Q : Type} [Group Q] :
    UniversalPairing.IsLatticeGroup Q ↔ Hyperbolic.IsLatticeGroup Q := by
  constructor
  · rintro ⟨-, r, hr, hΓ⟩
    have hsurj : Function.Surjective conjUpperHalfSpace := fun g =>
      ⟨upperHalfSpaceIsometryEquiv.trans (g.trans upperHalfSpaceIsometryEquiv.symm),
        IsometryEquiv.ext fun x => by
          obtain ⟨p, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
          rw [conjUpperHalfSpace_apply]
          exact upperHalfSpaceIsometryEquiv.apply_symm_apply _⟩
    set Γ := r.range.comap conjUpperHalfSpace
    have hmap : Γ.map conjUpperHalfSpace = r.range :=
      Subgroup.map_comap_eq_self_of_surjective hsurj _
    rw [← hmap] at hΓ
    refine ⟨⟨_, latticeStructure Γ hΓ, volume_lt_top _ hΓ⟩, ⟨?_⟩⟩
    exact (MonoidHom.ofInjective hr).trans ((MulEquiv.subgroupCongr hmap).symm.trans
      (Γ.equivMapOfInjective _ fun _ _ h => conjUpperHalfSpace_inj h).symm)
  · rintro ⟨M, ⟨e⟩⟩
    have := fg_of_volume_lt_top M.volume_lt_top
    refine ⟨Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective,
      (conjUpperHalfSpace.comp M.hyperbolicStructure.Γ.subtype).comp e.toMonoidHom,
      fun a b h => e.injective (Subtype.ext (conjUpperHalfSpace_inj h)), ?_⟩
    have h : IsTorsionFreeLattice (M.hyperbolicStructure.Γ.map conjUpperHalfSpace) :=
      isTorsionFreeLattice_of_volume_lt_top M.volume_lt_top
    rwa [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map,
      MonoidHom.range_comp, Subgroup.range_subtype]

end Published3.Links.LatticeGroup
