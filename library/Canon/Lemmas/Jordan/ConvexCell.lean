/-
Compact convex sets of the plane are closed Jordan domains.
-/
import Canon.Lemmas.Jordan.Annulus

/-!
# Convex cells

A compact convex subset of the plane with nonempty interior is a closed Jordan domain: its
boundary is a Jordan curve, whose inside is the interior of the set.  Such sets often arise as
sublevel sets of continuous convex functions, whose interior and boundary are given by the strict
inequality and by the equation.

* `Jordan.isJordanCurve_frontier_of_convex`, `Jordan.inside_frontier_of_convex`,
  `Jordan.cell_frontier_of_convex`: the boundary of a compact convex set with nonempty interior
  is a Jordan curve, its inside is the interior of the set and its cell is the set.
* `Jordan.interior_sublevel_of_convexOn`, `Jordan.frontier_sublevel_of_convexOn`: the interior
  and the boundary of the sublevel set `{g ≤ 0}` of a continuous convex function `g` on the plane
  that takes a negative value.
-/

open Set Metric Topology

namespace Jordan

/-- The boundary of a compact convex set with nonempty interior is a Jordan curve. -/
theorem isJordanCurve_frontier_of_convex {A : Set ℂ} (hA : Convex ℝ A) (hAc : IsCompact A)
    (hAi : (interior A).Nonempty) : IsJordanCurve (frontier A) := by
  obtain ⟨h, -, -, h3⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hA hAi hAc.isBounded
  refine ⟨fun ζ : Circle => h.symm (ζ : ℂ), h.symm.continuous.comp continuous_subtype_val,
    h.symm.injective.comp Circle.coe_injective, ?_⟩
  have hr : range (fun ζ : Circle => (ζ : ℂ)) = sphere 0 1 := Subtype.range_coe
  rw [range_comp' h.symm (fun ζ : Circle => (ζ : ℂ)), hr, ← h3, ← image_comp]
  simp

/-- The inside of the boundary of a compact convex set with nonempty interior is its
interior. -/
theorem inside_frontier_of_convex {A : Set ℂ} (hA : Convex ℝ A) (hAc : IsCompact A)
    (hAi : (interior A).Nonempty) : inside (frontier A) = interior A :=
  (isJordanCurve_frontier_of_convex hA hAc hAi).inside_eq_of_frontier_subset isOpen_interior
    ⟨hAi, hA.interior.isPreconnected⟩ (hAc.isBounded.subset interior_subset)
    frontier_interior_subset disjoint_interior_frontier

/-- The closed Jordan domain of the boundary of a compact convex set with nonempty interior is
the set. -/
theorem cell_frontier_of_convex {A : Set ℂ} (hA : Convex ℝ A) (hAc : IsCompact A)
    (hAi : (interior A).Nonempty) : cell (frontier A) = A := by
  rw [cell, inside_frontier_of_convex hA hAc hAi, ← closure_eq_interior_union_frontier,
    hAc.isClosed.closure_eq]

/-- The interior of a sublevel set of a continuous convex function that takes a negative
value. -/
theorem interior_sublevel_of_convexOn {g : ℂ → ℝ} (hg : ConvexOn ℝ univ g) (hc : Continuous g)
    {z₀ : ℂ} (h₀ : g z₀ < 0) : interior {z | g z ≤ 0} = {z | g z < 0} := by
  refine Subset.antisymm (fun z hz => ?_)
    (interior_maximal (fun z (hz : g z < 0) => hz.le) (isOpen_lt hc continuous_const))
  -- a point beyond `z` on the ray from `z₀` lies in the sublevel set
  have hcont : Continuous fun t : ℝ => z + t • (z - z₀) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, z + t • (z - z₀) ∈ {z | g z ≤ 0} := by
    refine hcont.continuousAt.eventually (p := fun w => w ∈ {z | g z ≤ 0}) ?_
    simp only [zero_smul, add_zero]
    exact mem_interior_iff_mem_nhds.1 hz
  obtain ⟨t, htw, ht⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have ht0 : (0 : ℝ) < t := ht
  have ht1 : (0 : ℝ) < 1 + t := by linarith
  -- `z` is a convex combination of that point and of `z₀`
  have hz' : z = (1 / (1 + t)) • (z + t • (z - z₀)) + (t / (1 + t)) • z₀ := by
    simp only [Complex.real_smul]
    push_cast
    have : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast ht1.ne'
    field_simp
    ring
  have hle := hg.2 (mem_univ (z + t • (z - z₀))) (mem_univ z₀)
    (by positivity : (0 : ℝ) ≤ 1 / (1 + t)) (by positivity : (0 : ℝ) ≤ t / (1 + t))
    (by field_simp)
  rw [← hz'] at hle
  have h1 : (1 / (1 + t)) • g (z + t • (z - z₀)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) htw
  have h2 : (t / (1 + t)) • g z₀ < 0 := mul_neg_of_pos_of_neg (by positivity) h₀
  show g z < 0
  linarith

/-- The boundary of a sublevel set of a continuous convex function that takes a negative
value. -/
theorem frontier_sublevel_of_convexOn {g : ℂ → ℝ} (hg : ConvexOn ℝ univ g) (hc : Continuous g)
    {z₀ : ℂ} (h₀ : g z₀ < 0) : frontier {z | g z ≤ 0} = {z | g z = 0} := by
  rw [frontier, (isClosed_le hc continuous_const).closure_eq,
    interior_sublevel_of_convexOn hg hc h₀]
  ext z
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end Jordan
