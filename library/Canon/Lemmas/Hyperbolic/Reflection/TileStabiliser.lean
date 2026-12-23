/-
The matrix groups of the filled domains of forgotten classes.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileFilled
import Mathlib.GroupTheory.Schreier

/-!
# Stabilisers of filled domains

The matrices whose Möbius transformations lie in the group of a forgotten class form a finitely
generated group, containing `-1`, that preserves the filled domain, as soon as the symmetries of
the class are finitely generated and the orthogonal kept planes are finitely many up to them. If
some element of the group of the tile is outside the group of the class, the filled domain has
exterior points and more than one frontier point.

## Main results

* `Hyperbolic.fg_comap_moebius`: matrices over a finitely generated group of isometries.
* `Hyperbolic.frontier_nontrivial`: frontiers on the sphere have more than one point.
* `Hyperbolic.RightAngledWalls.fg_tileStab`: the group of a class is finitely generated.
* `Hyperbolic.RightAngledWalls.IsForgottenClass.nonempty_compl_closure`: exterior points.
-/

open Set Topology
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

/-- The orientation-preserving isometries have finite index. -/
theorem finiteIndex_orientationPreserving : orientationPreserving.FiniteIndex := by
  have hsurj : Function.Surjective fun b : Bool =>
      ((if b then 1 else reflection : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
        (UpperHalfSpace ≃ᵢ UpperHalfSpace) ⧸ orientationPreserving) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨A, e | e⟩ := exists_moebius_eq_or_eq_mul_reflection g⁻¹
    · exact ⟨true, QuotientGroup.eq.2 ⟨A⁻¹, by simp [← e]⟩⟩
    · refine ⟨false, QuotientGroup.eq.2 ⟨A⁻¹, ?_⟩⟩
      rw [map_inv, eq_comm]
      simp only [Bool.false_eq_true, if_false]
      rw [← inv_inv g, e, mul_inv_rev, inv_eq_of_mul_eq_one_right reflection_mul_reflection,
        ← mul_assoc, reflection_mul_reflection, one_mul]
  have : Finite ((UpperHalfSpace ≃ᵢ UpperHalfSpace) ⧸ orientationPreserving) :=
    Finite.of_surjective _ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The matrices over a finitely generated group of isometries form a finitely generated group. -/
theorem fg_comap_moebius {H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hH : H.FG) :
    (H.comap moebius).FG := by
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).2 hH
  have := finiteIndex_orientationPreserving
  have hpos : (H ⊓ orientationPreserving).FG := by
    have h := (Group.fg_iff_subgroup_fg _).1
      (Subgroup.fg_of_index_ne_zero (orientationPreserving.subgroupOf H))
    rw [inf_comm, ← Subgroup.subgroupOf_map_subtype]
    obtain ⟨T, hT⟩ := h
    exact (Subgroup.fg_iff _).2 ⟨H.subtype '' T, by rw [← MonoidHom.map_closure, hT],
      T.finite_toSet.image _⟩
  obtain ⟨S, hS⟩ := hpos
  have hSop : ∀ g ∈ S, ∃ A : SL(2, ℂ), moebius A = g := fun g hg => by
    have : g ∈ H ⊓ orientationPreserving := hS ▸ Subgroup.subset_closure hg
    exact this.2
  choose! f hf using hSop
  have hker : moebius.ker.FG := by
    refine (Subgroup.fg_iff _).2 ⟨(moebius.ker : Set SL(2, ℂ)), Subgroup.closure_eq _, ?_⟩
    refine ((finite_singleton (-1 : SL(2, ℂ))).insert 1).subset fun A hA => ?_
    rcases (moebius_eq_one_iff A).1 (MonoidHom.mem_ker.1 hA) with h | h <;> simp [h]
  have hmap : (Subgroup.closure (f '' S)).map moebius = H ⊓ orientationPreserving := by
    rw [MonoidHom.map_closure, ← hS]
    congr 1
    rw [← image_comp]
    exact (image_congr fun g hg => hf g hg).trans (image_id _)
  have : H.comap moebius = Subgroup.closure (f '' S) ⊔ moebius.ker := by
    rw [← Subgroup.comap_map_eq, hmap]
    exact le_antisymm (fun A hA => ⟨hA, A, rfl⟩) fun A hA => hA.1
  rw [this]
  exact ((Subgroup.fg_iff _).2 ⟨f '' S, rfl, S.finite_toSet.image f⟩).sup hker

/-- The complement of a point of the sphere is connected. -/
theorem isPreconnected_compl_singleton (p : OnePoint ℂ) : IsPreconnected ({p}ᶜ : Set (OnePoint ℂ)) := by
  have h : IsPreconnected ({∞}ᶜ : Set (OnePoint ℂ)) := by
    rw [OnePoint.compl_infty, ← image_univ]
    exact isPreconnected_univ.image _ OnePoint.continuous_coe.continuousOn
  induction p using OnePoint.rec with
  | infty => exact h
  | coe z =>
    let M : SL(2, ℂ) := ⟨!![z, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
    have hM : sphereMap (moebius M) ∞ = (z : OnePoint ℂ) := by
      rw [sphereMap_moebius, moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
      show (if (M 1 0 : ℂ) = 0 then ∞ else ((M 0 0 / M 1 0 : ℂ) : OnePoint ℂ)) = (z : OnePoint ℂ)
      simp [M]
    have e : sphereMap (moebius M) '' {∞}ᶜ = {(z : OnePoint ℂ)}ᶜ := by
      rw [image_compl_eq ⟨fun a b hab => ?_, fun y => ⟨_, sphereMap_apply_inv _ y⟩⟩,
        image_singleton, hM]
      simpa [sphereMap_inv_apply] using congrArg (sphereMap (moebius M)⁻¹) hab
    rw [← e]
    exact h.image _ (continuous_sphereMap _).continuousOn

/-- The frontier of an open set of the sphere with exterior points has more than one point. -/
theorem frontier_nontrivial {U : Set (OnePoint ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hext : (closure U)ᶜ.Nonempty) : (frontier U).Nontrivial := by
  by_contra h
  rw [not_nontrivial_iff] at h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hext
  have hcover : ∀ S : Set (OnePoint ℂ), Disjoint S (frontier U) → IsPreconnected S →
      x ∈ S → y ∈ S → False := fun S hS hSc hxS hyS => by
    obtain ⟨z, -, hzU, hzV⟩ := hSc U (closure U)ᶜ hU isClosed_closure.isOpen_compl
      (fun z hz => (em (z ∈ U)).imp_right fun hzU hzcl =>
        hS.notMem_of_mem_left hz (by rw [hU.frontier_eq]; exact ⟨hzcl, hzU⟩))
      ⟨x, hxS, hx⟩ ⟨y, hyS, hy⟩
    exact hzV (subset_closure hzU)
  rcases (frontier U).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · exact hcover univ (by simp [he]) isPreconnected_univ trivial trivial
  · have hp' := h.eq_singleton_of_mem hp
    refine hcover {p}ᶜ (by rw [hp']; exact disjoint_compl_left) (isPreconnected_compl_singleton p)
      (fun e => ?_) (fun e => hy (frontier_subset_closure (e ▸ hp)))
    rw [hU.frontier_eq] at hp
    exact hp.2 (e ▸ hx)

namespace RightAngledWalls

variable {ι : Type*} {P : RightAngledWalls ι} {K A : Set ι}
  {π πA : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **The group of a class is finitely generated** when its symmetries are and the orthogonal kept
planes are finitely many up to them. -/
theorem fg_tileStab (hπA : πA.FG) (K₀ : Finset ι) (hK₀ : ↑K₀ ⊆ P.orthogonalPlanes K A)
    (horb : ∀ k ∈ P.orthogonalPlanes K A, ∃ a ∈ πA, ∃ k' ∈ K₀,
      ∀ p, (P.wall k).value (a p) = (P.wall k').value p) :
    (P.tileStab K A πA).FG := by
  obtain ⟨S, hS⟩ := hπA
  have e : P.tileStab K A πA =
      πA ⊔ Subgroup.closure ((fun k => (P.wall k).refl) '' (K₀ : Set ι)) := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [restrict_group, Subgroup.closure_le]
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨a, ha, k', hk', hval⟩ := horb k hk
      show (P.wall k).refl ∈ _
      rw [← Wall.conj_refl hval]
      exact mul_mem (mul_mem (Subgroup.mem_sup_left ha)
        (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨k', hk', rfl⟩)))
        (Subgroup.mem_sup_left (inv_mem ha))
    · rw [Subgroup.closure_le]
      rintro _ ⟨k, hk, rfl⟩
      exact Subgroup.mem_sup_right (P.refl_mem_restrict_group (hK₀ hk))
  rw [e]
  exact Subgroup.FG.sup ⟨S, hS⟩ ((Subgroup.fg_iff _).2 ⟨_, rfl, K₀.finite_toSet.image _⟩)

/-- The matrices of the group of a class contain `-1`. -/
theorem neg_one_mem_comap_tileStab : (-1 : SL(2, ℂ)) ∈ (P.tileStab K A πA).comap moebius := by
  show moebius (-1) ∈ P.tileStab K A πA
  rw [(moebius_eq_one_iff _).2 (.inr rfl)]
  exact Subgroup.one_mem (P.tileStab K A πA)

/-- They map the filled domain onto itself. -/
theorem moebiusAtInfinity_image_filledDomain {γ : SL(2, ℂ)}
    (hγ : γ ∈ (P.tileStab K A πA).comap moebius) :
    moebiusAtInfinity γ '' P.filledDomain K A πA = P.filledDomain K A πA := by
  rw [show moebiusAtInfinity γ = sphereMap (moebius γ) from funext fun w =>
    (sphereMap_moebius γ w).symm]
  exact sphereMap_image_filledDomain hγ

/-- A filled domain of a class with a plane is not empty. -/
theorem nonempty_filledDomain (hne : A.Nonempty) : (P.filledDomain K A πA).Nonempty := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨x, hx⟩ := (P.wall i).nonempty_cap P.base
  exact ⟨x, tileDomain_subset_filledDomain
    (caps_subset_tileDomain (mem_iUnion₂.2 ⟨i, hi, hx⟩))⟩

namespace IsForgottenClass

variable (hA : P.IsForgottenClass π K A πA)
include hA

/-- **The filled domain has exterior points** if the group of the tile is larger than that of the
class. -/
theorem nonempty_compl_closure (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π) (hne : A.Nonempty)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ π ⊔ (P.restrict K).group)
    (hg' : g ∉ P.tileStab K A πA) : (closure (P.filledDomain K A πA))ᶜ.Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_filledDomain (P := P) (K := K) (πA := πA) hne
  refine ⟨sphereMap g x, fun hcl => hg' (hA.mem_tileStab_of_filled hP hπ hK hg ?_)⟩
  refine mem_closure_iff.1 hcl _ ?_ (mem_image_of_mem _ hx)
  rw [sphereMap_image_eq_preimage]
  exact isOpen_filledDomain.preimage (continuous_sphereMap _)

end IsForgottenClass

end RightAngledWalls

end Hyperbolic
