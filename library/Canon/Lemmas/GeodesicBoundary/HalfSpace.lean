/-
A half-space as an orbit space.
-/
import Canon.Hyperbolic.GeodesicBoundary
import Canon.Lemmas.Hyperbolic.HalfSpaceRegions

/-!
# A half-space as an orbit space

The half-space `Re z ≤ 0` of hyperbolic 3-space is the simplest complete hyperbolic manifold with
totally geodesic boundary: it is the orbit space of itself under the trivial group.

* `ComparisonTheorems.GeodesicBoundary.exists_structure_halfSpace`: this structure.
-/

open Set Hyperbolic

namespace ComparisonTheorems.GeodesicBoundary

/-- The half-space `Re z ≤ 0` is the orbit space of itself under the trivial group. -/
theorem exists_structure_halfSpace :
    ∃ T : GeodesicBoundaryStructure {p : UpperHalfSpace | p.z.re ≤ 0},
      T.domain = {p | p.z.re ≤ 0} := by
  have hlt : {p : UpperHalfSpace | p.z.re < 0} ⊆ interior {p | p.z.re ≤ 0} :=
    interior_maximal (fun p hp => le_of_lt (α := ℝ) hp)
      (isOpen_lt (Complex.continuous_re.comp UpperHalfSpace.continuous_fst_coord) continuous_const)
  refine ⟨{
    domain := {p | p.z.re ≤ 0}
    isClosed :=
      isClosed_le (Complex.continuous_re.comp UpperHalfSpace.continuous_fst_coord) continuous_const
    interior_nonempty := ⟨UpperHalfSpace.mk (-1) 1 one_pos, hlt (show (-1 : ℂ).re < 0 by norm_num)⟩
    convex := fun _ hp _ hq _ h => UpperHalfSpace.re_le_of_dist_add_eq hp hq h
    frontier_nonempty := ⟨UpperHalfSpace.mk 0 1 one_pos, by
      rw [UpperHalfSpace.frontier_re_le]
      exact Complex.zero_re⟩
    exists_plane := fun p hp => by
      rw [UpperHalfSpace.frontier_re_le] at hp ⊢
      exact ⟨1, ⟨p, hp, rfl⟩, fun q hq => by obtain ⟨a, ha, rfl⟩ := hq; exact ha⟩
    Γ := ⊥
    image_domain := fun g hg => by
      rw [Subgroup.mem_bot.1 hg]
      exact image_id _
    free := fun g hg _ _ => Subgroup.mem_bot.1 hg
    properlyDiscontinuous := fun _ _ =>
      (finite_singleton (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace)).subset
        fun g hg => Subgroup.mem_bot.1 hg.1
    homeomorph :=
      { toFun := fun x => Quot.mk _ x
        invFun := Quot.lift id (by
          rintro x y ⟨g, hg, h⟩
          rw [Subgroup.mem_bot.1 hg] at h
          exact Subtype.ext h)
        left_inv := fun _ => rfl
        right_inv := fun q => Quot.inductionOn q fun _ => rfl
        continuous_toFun := continuous_quot_mk
        continuous_invFun := continuous_quot_lift _ continuous_id } }, rfl⟩

end ComparisonTheorems.GeodesicBoundary
