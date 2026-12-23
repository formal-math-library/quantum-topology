/-
The fundamental group of a closed hyperbolic 3-manifold: first algebraic properties.
-/
import Canon.Lemmas.GroupTheory.LinearResiduallyFinite
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.LinearRep
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.CocompactGroup
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Algebraic properties of the group of a closed hyperbolic 3-manifold

Let `S` be a complete hyperbolic structure on a compact space, with group `Γ`.

## Main results

* `Hyperbolic.CompleteStructure.group_fg`, `Hyperbolic.CompleteStructure.fg_fundamentalGroup`:
  finite generation.
* `Hyperbolic.CompleteStructure.pow_ne_one`: the group is torsion-free.
* `Hyperbolic.CompleteStructure.residuallyFinite_group`,
  `Hyperbolic.CompleteStructure.residuallyFinite_fundamentalGroup`: residual finiteness.
* `Hyperbolic.CompleteStructure.exists_centralizer_le_zpowers`: centralisers are cyclic.
* `Hyperbolic.CompleteStructure.not_finiteIndex_zpowers`,
  `Hyperbolic.CompleteStructure.not_isCyclic_of_finiteIndex`: the group is not virtually cyclic.
-/

open Set Metric

noncomputable section

namespace Hyperbolic.CompleteStructure

open HalfSpaceModel

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The group of a structure, carried to the upper half-space model. -/
def modelGroup : Subgroup (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) :=
  S.Γ.map conjUpperHalfSpace

/-- The conjugation to the upper half-space model is one-to-one on isometries. -/
theorem conjUpperHalfSpace_inj {g h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (he : conjUpperHalfSpace g = conjUpperHalfSpace h) : g = h :=
  IsometryEquiv.ext fun p => upperHalfSpaceIsometryEquiv.injective (by
    rw [← conjUpperHalfSpace_apply, ← conjUpperHalfSpace_apply, he])

/-- The model group acts freely. -/
theorem free_modelGroup : ∀ g ∈ S.modelGroup, ∀ x, g x = x → g = 1 := by
  rintro _ ⟨g, hg, rfl⟩ x hx
  obtain ⟨p, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
  rw [conjUpperHalfSpace_apply, upperHalfSpaceIsometryEquiv.injective.eq_iff] at hx
  rw [S.free g hg p hx, map_one]

/-- Few elements of the model group move a point a short way. -/
theorem finite_dist_le_modelGroup (x : HalfSpaceModel 2) (R : ℝ) :
    {g | g ∈ S.modelGroup ∧ dist (g x) x ≤ R}.Finite := by
  obtain ⟨p, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
  refine ((S.finite_dist_orbit_le p R).image fun g : S.Γ => conjUpperHalfSpace g.1).subset ?_
  rintro _ ⟨⟨g, hg, rfl⟩, hd⟩
  rw [conjUpperHalfSpace_apply, upperHalfSpaceIsometryEquiv.dist_eq, dist_comm] at hd
  exact ⟨⟨g, hg⟩, hd, rfl⟩

/-- The orbits of the model group are cobounded. -/
theorem cobounded_modelGroup [CompactSpace X] :
    ∃ (x₀ : HalfSpaceModel 2) (R : ℝ), ∀ x, ∃ g ∈ S.modelGroup, dist x (g x₀) ≤ R := by
  let o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le o
  refine ⟨upperHalfSpaceIsometryEquiv o, D, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
  obtain ⟨g, hg⟩ := hD p
  exact ⟨_, ⟨g.1, g.2, rfl⟩, by
    rwa [conjUpperHalfSpace_apply, upperHalfSpaceIsometryEquiv.dist_eq]⟩

/-- The group of a complete hyperbolic structure is torsion-free. -/
theorem pow_ne_one {g : S.Γ} (hg : g ≠ 1) {k : ℕ} (hk : k ≠ 0) : g ^ k ≠ 1 := fun h => by
  refine HalfSpaceModel.pow_ne_one S.free_modelGroup (g := conjUpperHalfSpace g.1)
    ⟨g.1, g.2, rfl⟩ (fun h1 => hg (Subtype.ext (conjUpperHalfSpace_inj ?_))) hk ?_
  · rw [h1, OneMemClass.coe_one, map_one]
  · rw [← map_pow, ← SubmonoidClass.coe_pow, h, OneMemClass.coe_one, map_one]

/-- The group of a closed hyperbolic 3-manifold is finitely generated. -/
theorem group_fg [CompactSpace X] : Group.FG S.Γ := by
  let o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le o
  obtain ⟨T, hT, hgen⟩ := Group.exists_finite_closure_eq_top_of_orbit S.Γ.subtype (o := o)
    (fun a b => (exists_segment a b).imp fun f hf => ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩)
    (D := D) hD (fun r => S.finite_dist_orbit_le o r)
  exact Group.fg_iff.2 ⟨T, hgen, hT⟩

include S in
/-- The fundamental group of a closed hyperbolic 3-manifold is finitely generated. -/
theorem fg_fundamentalGroup [CompactSpace X] (x : X) : Group.FG (FundamentalGroup X x) :=
  have := S.group_fg
  Group.fg_of_surjective (f := ((S.nonempty_mulEquiv_fundamentalGroup x).some.symm :
    S.Γ →* FundamentalGroup X x)) (MulEquiv.surjective _)

/-- The group of a closed hyperbolic 3-manifold is residually finite. -/
theorem residuallyFinite_group [CompactSpace X] : Group.ResiduallyFinite S.Γ := by
  classical
  have := S.group_fg
  let b := Module.finBasis ℝ (ℝ × EuclideanSpace ℝ (Fin (2 + 1)))
  let Φ : ((ℝ × EuclideanSpace ℝ (Fin (2 + 1))) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin (2 + 1))) →*
      Matrix _ _ ℝ :=
    (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp
      { toFun := fun T => T.toLinearMap, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine Group.residuallyFinite_of_injective_matrix
    (Φ.comp ((linearRep (n := 2)).comp (conjUpperHalfSpace.comp S.Γ.subtype))) fun g h hgh => ?_
  refine Subtype.ext (conjUpperHalfSpace_inj (linearRep_injective ?_))
  exact ContinuousLinearMap.coe_injective ((LinearMap.toMatrixAlgEquiv b).injective hgh)

include S in
/-- The fundamental group of a closed hyperbolic 3-manifold is residually finite. -/
theorem residuallyFinite_fundamentalGroup [CompactSpace X] (x : X) :
    Group.ResiduallyFinite (FundamentalGroup X x) := by
  have := S.residuallyFinite_group
  obtain ⟨e⟩ := S.nonempty_mulEquiv_fundamentalGroup x
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  obtain ⟨H, hH, hgH⟩ := Group.residuallyFinite_iff_exists_finiteIndex.1 this (e g)
    (by simpa using hg)
  refine ⟨H.comap (e : FundamentalGroup X x →* S.Γ), ?_, hgH⟩
  rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective _ e.surjective]
  exact hH.index_ne_zero

/-- Centralisers in the group of a closed hyperbolic 3-manifold are cyclic. -/
theorem exists_centralizer_le_zpowers [CompactSpace X] {g : S.Γ} (hg : g ≠ 1) :
    ∃ p : S.Γ, Subgroup.centralizer {g} ≤ Subgroup.zpowers p := by
  obtain ⟨_, ⟨p, hp, rfl⟩, hmem⟩ := exists_forall_commute_mem_zpowers_of_cobounded
    S.free_modelGroup S.finite_dist_le_modelGroup S.cobounded_modelGroup
    (g := conjUpperHalfSpace g.1) ⟨g.1, g.2, rfl⟩
    fun h1 => hg (Subtype.ext (conjUpperHalfSpace_inj (by rw [h1, OneMemClass.coe_one, map_one])))
  refine ⟨⟨p, hp⟩, fun h hh => ?_⟩
  obtain ⟨k, hk⟩ := hmem (conjUpperHalfSpace h.1) ⟨h.1, h.2, rfl⟩ (by
    have := congrArg (fun x : S.Γ => conjUpperHalfSpace x.1)
      (Subgroup.mem_centralizer_singleton_iff.1 hh)
    simpa [Commute, SemiconjBy] using this.symm)
  refine ⟨k, Subtype.ext (conjUpperHalfSpace_inj ?_)⟩
  rw [← hk]
  dsimp only
  rw [← map_zpow]
  rfl

/-- The group of a closed hyperbolic 3-manifold is not virtually cyclic. -/
theorem not_finiteIndex_zpowers [CompactSpace X] (p : S.Γ) :
    ¬ (Subgroup.zpowers p).FiniteIndex := by
  intro hfin
  let o := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le o
  set Z := Subgroup.zpowers p
  have : Finite (S.Γ ⧸ Z) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨B, hB⟩ := (finite_range fun c : S.Γ ⧸ Z => dist o ((c.out⁻¹ : S.Γ).1 o)).bddAbove
  refine not_cobounded_zpowers S.free_modelGroup S.finite_dist_le_modelGroup
    S.cobounded_modelGroup two_ne_zero (p := conjUpperHalfSpace p.1) ⟨p.1, p.2, rfl⟩
    (upperHalfSpaceIsometryEquiv o) (D + B) fun x => ?_
  obtain ⟨q, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
  obtain ⟨g, hg⟩ := hD q
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Z g⁻¹
  obtain ⟨k, hk⟩ := h.2
  refine ⟨(conjUpperHalfSpace p.1) ^ k, ⟨k, rfl⟩, ?_⟩
  have hc : conjUpperHalfSpace p.1 ^ k = conjUpperHalfSpace ((h : S.Γ) : _) := by
    rw [← map_zpow, ← hk]; rfl
  rw [hc, conjUpperHalfSpace_apply, upperHalfSpaceIsometryEquiv.dist_eq]
  have hB' := hB ⟨QuotientGroup.mk g⁻¹, rfl⟩
  simp only [hh, mul_inv_rev, inv_inv] at hB'
  refine (dist_triangle q (g.1 o) _).trans (add_le_add hg ?_)
  rw [dist_comm, ← ((h : S.Γ).1)⁻¹.dist_eq, IsometryEquiv.inv_apply_self]
  exact hB'

/-- A subgroup of finite index of the group of a closed hyperbolic 3-manifold is not cyclic. -/
theorem not_isCyclic_of_finiteIndex [CompactSpace X] (H : Subgroup S.Γ) [hH : H.FiniteIndex] :
    ¬ IsCyclic H := by
  intro hc
  obtain ⟨p, hp⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).1 hc
  exact S.not_finiteIndex_zpowers p (hp ▸ hH)

end Hyperbolic.CompleteStructure
