import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalCover

/-!
# Graded maps read in a subgroup

A graded map of the interval into a group with values in a subgroup is graded as a map into the
subgroup.

* `GarsideBaxter.Polyhedron.IsGradedMap.codRestrict`: the map into a subgroup.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {w : W} {φ : W → G} {deg : G → ℤ}

open scoped Classical in
/-- A map to a group read in a subgroup, the identity outside of it. -/
noncomputable def toSubgroup (H : Subgroup G) (φ : W → G) (u : W) : H :=
  if h : φ u ∈ H then ⟨φ u, h⟩ else 1

omit [Group W] in
/-- On values in the subgroup the map is unchanged. -/
theorem coe_toSubgroup {H : Subgroup G} {u : W} (h : φ u ∈ H) :
    (toSubgroup H φ u : G) = φ u := by
  simp [toSubgroup, h]

/-- A graded map with values in a subgroup is graded there. -/
theorem IsGradedMap.codRestrict (hφ : IsGradedMap cs w φ deg) {H : Subgroup G}
    (hH : ∀ u ∈ reflectionInterval cs w, φ u ∈ H) :
    IsGradedMap cs w (toSubgroup H φ) fun g : H => deg g where
  map_mul a ha b hb hab hl := Subtype.ext <| by
    simp only [Subgroup.coe_mul, coe_toSubgroup (hH _ hab), coe_toSubgroup (hH a ha),
      coe_toSubgroup (hH b hb), hφ.map_mul a ha b hb hab hl]
  injOn a ha b hb h := hφ.injOn ha hb <| by
    rw [← coe_toSubgroup (hH a ha), ← coe_toSubgroup (hH b hb), h]
  deg_mul g h := hφ.deg_mul g h
  deg_map a ha := by simp only [coe_toSubgroup (hH a ha), hφ.deg_map a ha]

end GarsideBaxter.Polyhedron
