/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.ComplementCyclicCovering
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Covering.QuotientPullback
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Infinite cyclic coverings of the exterior of a tube

Let `T` be a tube around a link `L`.  The retraction of the complement of `L` onto the exterior
of `T` is constant along the radial deformation of the complement.  Hence the pull-back of a
path connected covering of the exterior along the retraction is a path connected covering of the
complement, of which the given covering is a retract.  This transfers vanishing statements for
the homology of the infinite cyclic coverings of the complement to those of the exterior.

## Main results

* `Knot.Tube.exteriorRetraction_shrinkHomotopy`: the retraction is constant along the
  deformation.
* `Knot.Tube.subsingleton_obj_cyclicCovering_exterior`: a functor from spaces to abelian groups
  that vanishes on the path connected infinite cyclic coverings of the complement vanishes on
  those of the exterior.
* `Knot.Tube.subsingleton_singularHomology_cyclicCovering_exterior`: the path connected infinite
  cyclic coverings of the exterior of a tube around a knot in the 3-sphere have no homology in
  degrees at least two.
-/

open CategoryTheory
open scoped Manifold

universe u v

/-- A functor from spaces to modules that vanishes on a space vanishes on its retracts. -/
theorem TopCat.subsingleton_obj_of_retract {R : Type*} [Ring R] {E E' : Type u}
    [TopologicalSpace E] [TopologicalSpace E'] (F : TopCat.{u} ⥤ ModuleCat.{v} R)
    (j : C(E, E')) (π : C(E', E)) (h : ∀ e, π (j e) = e)
    (hE' : Subsingleton (F.obj (TopCat.of E'))) : Subsingleton (F.obj (TopCat.of E)) := by
  have hcomp : TopCat.ofHom j ≫ TopCat.ofHom π = 𝟙 (TopCat.of E) := by
    ext e
    exact h e
  have hF : F.map (TopCat.ofHom j) ≫ F.map (TopCat.ofHom π) = 𝟙 _ := by
    rw [← F.map_comp, hcomp, F.map_id]
  have : IsSplitMono (F.map (TopCat.ofHom j)) := ⟨⟨⟨F.map (TopCat.ofHom π), hF⟩⟩⟩
  exact ModuleCat.isZero_iff_subsingleton.1
    (Limits.IsZero.of_mono (F.map (TopCat.ofHom j)) (ModuleCat.isZero_iff_subsingleton.2 hE'))

namespace Knot.Tube

section Retraction

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The retraction onto the exterior is constant along the shrinking deformation. -/
theorem exteriorRetraction_shrinkHomotopy (T : Knot.Tube L) (s : unitInterval)
    (x : ↥L.complement) :
    T.exteriorRetraction (T.shrinkHomotopy (s, x)) = T.exteriorRetraction x := by
  refine Subtype.ext ?_
  show T.shrink 1 (T.shrink s x) = T.shrink 1 x
  by_cases h : ∃ i, ∃ p : ℝ × ℂ, T i p = (x : M)
  · obtain ⟨i, ⟨t, w⟩, hx⟩ := h
    have hw : w ≠ 0 := by
      rintro rfl
      exact (L.mem_complement _).1 x.2 i t ((T.core i t).symm.trans hx)
    have e : radial (fun r => max r 1) (radial (fun r => max r (s : ℝ)) w) =
        radial (fun r => max r 1) w := by
      rw [radial_radial (ρ := fun r => max r (s : ℝ)) (σ := fun r => max r 1) hw
        (lt_max_of_lt_left (norm_pos_iff.2 hw))]
      show (max (max ‖w‖ (s : ℝ)) 1 / ‖w‖) • w = (max ‖w‖ 1 / ‖w‖) • w
      rw [max_assoc, max_eq_right s.2.2]
    rw [← hx, shrink_apply, shrink_apply, shrink_apply, e]
  · rw [T.shrink_of_forall_ne s fun i p hp => h ⟨i, p, hp⟩]

end Retraction

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- **Transfer from the complement of a link to the exterior of a tube.**  A functor from spaces
to abelian groups that vanishes on every path connected infinite cyclic covering of the
complement of a link vanishes on every path connected infinite cyclic covering of the exterior
of a tube around the link: such a covering is a retract of its pull-back along the retraction of
the complement onto the exterior, and the pull-back is a path connected infinite cyclic covering
of the complement. -/
theorem subsingleton_obj_cyclicCovering_exterior (T : Knot.Tube L)
    (F : TopCat.{0} ⥤ ModuleCat.{0} ℤ)
    (hF : ∀ (E' : Type) [TopologicalSpace E'] [PathConnectedSpace E'] [AddAction ℤ E']
      (q' : E' → ↥L.complement), IsAddQuotientCoveringMap q' ℤ →
        Subsingleton (F.obj (TopCat.of E')))
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] [AddAction ℤ E] {q : E → ↥T.exterior}
    (hq : IsAddQuotientCoveringMap q ℤ) : Subsingleton (F.obj (TopCat.of E)) := by
  have hqc : Continuous q := hq.continuous
  let := hq.pullbackAddAction T.exteriorRetraction
  have hq' := hq.pullback T.exteriorRetraction.continuous
  have hpc : PathConnectedSpace
      {p : ↥L.complement × E // T.exteriorRetraction p.1 = q p.2} :=
    pathConnectedSpace_pullback_of_deformation hqc T.exteriorRetraction T.exteriorInclusion
      T.shrinkHomotopy T.exteriorRetraction_exteriorInclusion
      (fun s c => T.exteriorRetraction_shrinkHomotopy s c)
      (fun c => Subtype.ext (T.shrink_zero c)) (fun c => rfl)
  let j : C(E, {p : ↥L.complement × E // T.exteriorRetraction p.1 = q p.2}) :=
    ⟨fun e => ⟨(T.exteriorInclusion (q e), e), T.exteriorRetraction_exteriorInclusion (q e)⟩,
      Continuous.subtype_mk ((T.exteriorInclusion.continuous.comp hqc).prodMk continuous_id) _⟩
  let π : C({p : ↥L.complement × E // T.exteriorRetraction p.1 = q p.2}, E) :=
    ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
  exact TopCat.subsingleton_obj_of_retract F j π (fun e => rfl) (hF _ _ hq')

end Knot.Tube

open Metric in
/-- **The path connected infinite cyclic coverings of the exterior of a knot in the 3-sphere
have no homology in degrees at least two.** -/
theorem Knot.Tube.subsingleton_singularHomology_cyclicCovering_exterior
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (N : Knot.Tube K)
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] [AddAction ℤ E]
    {q : E → ↥N.exterior} (hq : IsAddQuotientCoveringMap q ℤ) (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) :=
  N.subsingleton_obj_cyclicCovering_exterior _
    (fun _ _ _ _ _ hq' => K.subsingleton_singularHomology_cyclicCovering_complement hq' k hk) hq
