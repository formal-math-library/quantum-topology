/-
The commutator subgroup of the group of a fibred knot.
-/
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.FibreSequence
import Canon.Lemmas.Surface.DiscComplementGroup

/-!
# The commutator subgroup of the group of a fibred knot

Let `F` be a fibre surface of the knot `K` in the 3-sphere (`Knot.IsFibreSurface`).  By the exact
sequence of the fibration (`Knot.IsFibreSurface.exists_surjective_ker_eq_range`) the image of the
fundamental group of `F \ K` in the group of the knot is the kernel of a homomorphism onto the
integers; as the abelianised group of a knot is infinite cyclic, it is the commutator subgroup.
The interior of a Seifert surface has a finitely generated fundamental group, so the commutator
subgroup of the group of a fibred knot is finitely generated.

## Main results

* `Knot.IsSeifertSurface.fg_fundamentalGroup_diff`: the fundamental group of a Seifert surface
  without the knot is finitely generated.
* `Knot.IsFibreSurface.range_map_inclusion_eq_commutator`: for a knot in the 3-sphere, the image
  of the fundamental group of `F \ K` is the commutator subgroup of the group of the knot.
* `Knot.IsFibred.fg_commutator`: the commutator subgroup of the group of a fibred knot of the
  3-sphere is finitely generated.
-/

open Set Metric Topology
open scoped Manifold ContDiff

/-- An isomorphism of groups carries a finitely generated commutator subgroup to a finitely
generated commutator subgroup. -/
theorem MulEquiv.fg_commutator {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (h : (commutator G).FG) : (commutator G').FG := by
  have h1 : Group.FG ↥(commutator G) := (Group.fg_iff_subgroup_fg _).2 h
  have h2 : (commutator G).map e.toMonoidHom = commutator G' := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective,
      ← commutator_def]
  rw [← h2, ← Group.fg_iff_subgroup_fg]
  exact Group.fg_of_surjective (MonoidHom.subgroupMap_surjective e.toMonoidHom _)

namespace Knot

/-! ### The interior of a Seifert surface -/

/-- **The interior of a Seifert surface has a finitely generated fundamental group.**  If `F` is
a Seifert surface of the knot `K`, the fundamental group of `F \ K` is finitely generated:
`F \ K` is homeomorphic to the complement of a closed disc in a standard closed surface, which
deformation retracts onto a compact surface with boundary. -/
theorem IsSeifertSurface.fg_fundamentalGroup_diff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Link (𝓡 3) M 1} {F : Set M}
    (hF : IsSeifertSurface K F) (x : ↥(F \ K.carrier)) :
    Group.FG (FundamentalGroup ↥(F \ K.carrier) x) := by
  obtain ⟨g, D, hD, -, ⟨Φ⟩⟩ := hF.exists_homeomorph_diff
  have hcomp : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.StandardModel.isCompact_carrier g)
  have hpc : PathConnectedSpace ↥(F \ K.carrier) :=
    isPathConnected_iff_pathConnectedSpace.1 hF.isPathConnected_diff
  have hX : IsPathConnected (D '' closedBall 0 1)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.2 (Φ.surjective.pathConnectedSpace Φ.continuous)
  have hfg := Surface.fg_fundamentalGroup_compl_image_closedBall hD hX (Φ x)
  let f := MulEquiv.ofBijective (FundamentalGroup.map (Φ : C(↥(F \ K.carrier), _)) x)
    (FundamentalGroup.map_homeomorph_bijective Φ x)
  exact Group.fg_of_surjective (f := f.symm.toMonoidHom) f.symm.surjective

/-! ### The commutator subgroup -/

/-- **The fibre of a fibred knot of the 3-sphere carries the commutator subgroup.**  Let `F` be
a fibre surface of the knot `K` in the 3-sphere.  The image of the fundamental group of `F \ K`
in the group of the knot is the commutator subgroup: it is the kernel of a homomorphism onto the
integers, and the abelianised group of a knot is cyclic. -/
theorem IsFibreSurface.range_map_inclusion_eq_commutator
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsFibreSurface K F)
    (x : ↥(F \ K.carrier)) :
    (FundamentalGroup.map
      (⟨Set.inclusion (sdiff_subset_compl F K.carrier), continuous_inclusion _⟩ :
        C(↥(F \ K.carrier), ↥(K.carrierᶜ))) x).range =
      commutator (FundamentalGroup ↥(K.carrierᶜ)
        (Set.inclusion (sdiff_subset_compl F K.carrier) x)) := by
  obtain ⟨φ, hφ, hker⟩ := h.exists_surjective_ker_eq_range x
  have hc : IsCyclic (Abelianization (FundamentalGroup ↥(K.carrierᶜ)
      (Set.inclusion (sdiff_subset_compl F K.carrier) x))) :=
    Link.isCyclic_abelianization_fundamentalGroup_complement K _
  rw [← hker]
  exact φ.ker_eq_commutator_of_isCyclic_abelianization hφ

/-- **The commutator subgroup of the group of a fibred knot is finitely generated**, at a base
point on a fibre surface `F`: it is the image of the fundamental group of `F \ K`. -/
theorem IsFibreSurface.fg_commutator
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsFibreSurface K F)
    (x : ↥(F \ K.carrier)) :
    (commutator (FundamentalGroup ↥(K.carrierᶜ)
      (Set.inclusion (sdiff_subset_compl F K.carrier) x))).FG := by
  have := h.isSeifertSurface.fg_fundamentalGroup_diff x
  rw [← h.range_map_inclusion_eq_commutator x, ← Group.fg_iff_subgroup_fg]
  exact Group.fg_range _

/-- **The commutator subgroup of the group of a fibred knot of the 3-sphere is finitely
generated**, at every base point. -/
theorem IsFibred.fg_commutator {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsFibred K) (y : ↥(K.carrierᶜ)) :
    (commutator (FundamentalGroup ↥(K.carrierᶜ) y)).FG := by
  obtain ⟨F, hF⟩ := isFibred_iff_exists_isFibreSurface.1 h
  obtain ⟨x, hx⟩ := hF.isPathConnected_diff.nonempty
  have hpc : PathConnectedSpace ↥(K.carrierᶜ) := Link.pathConnectedSpace_complement_knot K
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (Set.inclusion (sdiff_subset_compl F K.carrier) ⟨x, hx⟩)
      y)).fg_commutator (hF.fg_commutator ⟨x, hx⟩)

end Knot
