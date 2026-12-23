/-
The developing map of a regular gluing.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.SplittingMap
import Canon.Lemmas.FurtherNotions.RegularGluing.Group

/-!
# The developing map of a regular gluing

Each point of hyperbolic space lies in a tetrahedron at the end of a path of crossings, and so over
a point of the glued space.  Points lie over the same point when an isometry of a closed path joins
them.

## Main definitions

* `FurtherNotions.RegularGluing.LiesOver`: a point of hyperbolic space over one of a tetrahedron.

## Main results

* `FurtherNotions.RegularGluing.IsRegular.exists_liesOver`: each point lies over one.
* `FurtherNotions.RegularGluing.IsRegular.interiorPoint_eq`: the point of the glued space is determined.
* `FurtherNotions.RegularGluing.exists_mem_group`: points over the same point lie in one orbit.
-/

noncomputable section

open Equiv Hyperbolic TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
open FurtherTheorems.FigureEight (form coord coord_injective form_coord sum_coord_pos exists_pos_pos)

namespace FurtherNotions.RegularGluing

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N} {t₀ t t' : T.Tet}
  {p p' : Hyperbolic.UpperHalfSpace} {x x' : OpenTruncated}

/-- The point `p` of hyperbolic space **lies over** the point `x` of the tetrahedron `t`, when the
coordinates at the end of a path are the weights of `x`, up to a multiple. -/
def LiesOver (t₀ : T.Tet) (p : Hyperbolic.UpperHalfSpace) (t : T.Tet) (x : OpenTruncated) : Prop :=
  ∃ L, IsPath T t₀ L t ∧ ∃ c : ℝ, 0 < c ∧ L (weight x) = c • coord p

/-- Points with proportional coordinates are equal. -/
theorem eq_of_coord_eq_smul {c : ℝ} (hc : 0 < c) (h : coord p = c • coord p') : p = p' := by
  have h2 := form_coord p
  have h3 : form (c • coord p') = c ^ 2 * form (coord p') := by
    simp only [form, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, h3, form_coord] at h2
  have h4 : c = 1 := by nlinarith
  exact coord_injective (by rw [h, h4, one_smul])

/-- The group moves points over the same point. -/
theorem LiesOver.of_mem_group {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ group t₀) (hp : LiesOver t₀ p t x) : LiesOver t₀ (g p) t x := by
  obtain ⟨L, hL, hg⟩ := hg
  obtain ⟨L', hL', c, hc, e⟩ := hp
  exact ⟨L * L', hL.trans hL', c, hc, by rw [Module.End.mul_apply, e, map_smul, hg]⟩

/-- A path joins points of tetrahedra that are glued. -/
theorem exists_path_of_eqvGen {q q' : T.Tet × OpenTruncated}
    (hq : Relation.EqvGen (OpenStep T) q q') :
    ∃ L, IsPath T q.1 L q'.1 ∧ L (weight q'.2) = weight q.2 := by
  induction hq with
  | rel q q' h =>
    obtain ⟨f, h1, h2, h3, h4⟩ := h
    have hp := (IsPath.refl (T := T) (t := (T.side (f, false)).1)).step (T.side (f, false)).2
    rw [T.neighbourSide_side_false, one_mul] at hp
    rw [h1, h3]
    refine ⟨_, hp, ?_⟩
    rw [h4, crossMap, T.gluingPerm_side_false, Module.End.mul_apply]
    have h5 : reorder (T.perm f) (weight (permTruncated (T.perm f) q.2)) = weight q.2 :=
      funext fun j => by rw [reorder_apply, Function.comp_apply, weight_permTruncated,
        Equiv.symm_apply_apply]
    have h6 := (weight_eq_zero_iff q.2 _).2 h2
    rw [h5]
    refine funext fun j => ?_
    rw [chamberMap_simple, h6]
    split_ifs with hj
    · rw [hj, h6, neg_zero]
    · rw [add_zero]
  | refl => exact ⟨1, .refl, rfl⟩
  | symm q q' _ ih =>
    obtain ⟨L, hL, e⟩ := ih
    obtain ⟨L', -, h2, hL'⟩ := hL.symm
    exact ⟨L', hL', by rw [← e, ← Module.End.mul_apply, h2, Module.End.one_apply]⟩
  | trans q q' q'' _ _ ih ih' =>
    obtain ⟨L, hL, e⟩ := ih
    obtain ⟨L', hL', e'⟩ := ih'
    exact ⟨L * L', hL.trans hL', by rw [Module.End.mul_apply, e', e]⟩

/-- **The fibres of the developing map** are the orbits. -/
theorem exists_mem_group (hI : ∀ t a, T.ideal t a) (hp : LiesOver t₀ p t x)
    (hp' : LiesOver t₀ p' t' x') (e : interiorPoint hI t x = interiorPoint hI t' x') :
    ∃ g ∈ group t₀, g p' = p := by
  obtain ⟨L, hL, c, hc, h⟩ := hp
  obtain ⟨L', hL', c', hc', h'⟩ := hp'
  obtain ⟨M, hM, hMx⟩ := exists_path_of_eqvGen ((interiorPoint_eq_iff hI).1 e)
  obtain ⟨K, hK1, hK2, hK⟩ := hL'.symm
  have hP := hL.trans (hM.trans hK)
  obtain ⟨g, hg⟩ := hP.exists_isometry
  have h2 : K (coord p') = c'⁻¹ • weight x' := by
    have h3 : (K * L') (weight x') = c' • K (coord p') := by
      rw [Module.End.mul_apply, h', map_smul]
    rw [hK2, Module.End.one_apply] at h3
    rw [h3, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]
  refine ⟨g, ⟨_, hP, hg⟩, eq_of_coord_eq_smul (c := c'⁻¹ * c) (by positivity) ?_⟩
  rw [hg, Module.End.mul_apply, Module.End.mul_apply, h2, map_smul, map_smul, hMx, h, smul_smul]

namespace IsRegular

variable (h : IsRegular T)
include h

/-- **Each point lies over a point** of a tetrahedron. -/
theorem exists_liesOver (t₀ : T.Tet) (p : Hyperbolic.UpperHalfSpace) :
    ∃ t x, LiesOver t₀ p t x := by
  have hf : 0 < form (coord p) := by rw [form_coord]; norm_num
  obtain ⟨t, L, y, hL, hy, e⟩ := h.exists_path t₀ (sum_coord_pos p) hf
  obtain ⟨a, b, hab, ha, hb⟩ := exists_pos_pos hy (by rwa [← hL.form_apply, e])
  obtain ⟨x, c, hc, hx⟩ := exists_weight_eq hy hab ha hb
  exact ⟨t, x, L, hL, c, hc, by rw [show weight x = c • y from funext hx, map_smul, e]⟩

/-- **The developing map is well defined.** -/
theorem interiorPoint_eq (hp : LiesOver t₀ p t x) (hp' : LiesOver t₀ p t' x') :
    interiorPoint h.oriented.1 t x = interiorPoint h.oriented.1 t' x' := by
  obtain ⟨L, hL, c, hc, e⟩ := hp
  obtain ⟨L', hL', c', hc', e'⟩ := hp'
  obtain ⟨w, π, hw, rfl⟩ := h.exists_chamber hL
  obtain ⟨w', π', hw', rfl⟩ := h.exists_chamber hL'
  have e1 : chamberMap w (weight x ∘ π) = c • coord p := e
  have e2 : chamberMap w' (weight x' ∘ π') = c' • coord p := e'
  have e3 : chamberMap (w⁻¹ * w') ((c * c'⁻¹) • weight x' ∘ π') = weight x ∘ π := by
    rw [map_smul, map_mul, Module.End.mul_apply, e2, map_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc'.ne', mul_one, ← map_smul, ← e1, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply]
  have hr : 0 < c * c'⁻¹ := by positivity
  obtain ⟨h1, h2⟩ := bonds.eq_self_of_nonneg (x := (c * c'⁻¹) • weight x' ∘ π')
    (fun j => mul_nonneg hr.le (weight_nonneg x' _))
    (le_of_le_of_eq (fun j => weight_nonneg x (π j)) e3.symm)
  have h3 : permTruncated π.symm x = permTruncated π'.symm x' :=
    eq_of_weight_eq_mul hr.le fun i => congrFun (e3.symm.trans h1) i
  have h4 := h.apply_action (F := fun q => interiorPoint h.oriented.1 q.1
    (permTruncated q.2 (permTruncated π.symm x))) (fun i hi q => ?_) h2 (t', π')
  · rw [← hw', ← Perm.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one, hw, hw'] at h4
    have hc : ∀ (σ : Perm (Fin 4)) (y : OpenTruncated),
        permTruncated σ (permTruncated σ.symm y) = y := fun σ y =>
      Subtype.ext (funext fun j => congrArg y.1 (σ.apply_symm_apply j))
    dsimp only at h4
    rwa [hc, h3, hc] at h4
  · have hx : (permTruncated q.2 (permTruncated π.symm x)).1 (q.2 i) = 0 := by
      rw [permTruncated_apply, Equiv.symm_apply_apply, h3, ← weight_eq_zero_iff]
      exact (mul_eq_zero.1 hi).resolve_left hr.ne'
    exact ((interiorPoint_eq_iff _).2 (eqvGen_neighbour hx)).symm

end IsRegular

end FurtherNotions.RegularGluing

end
