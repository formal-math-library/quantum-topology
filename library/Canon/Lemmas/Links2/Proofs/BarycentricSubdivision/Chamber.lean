/-
Sorted coordinates in a tetrahedron and the barycentric subdivision.
-/
import Canon.Lemmas.Links2.BarycentricSubdivision.Coordinate
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricCoordinates
import Canon.Published2.BarycentricSubdivision.Realization

/-!
# Sorted coordinates in a tetrahedron

The points of a tetrahedron with decreasing barycentric coordinates form one simplex of the
barycentric subdivision.  For them `Canon.BarycentricChamber` changes between the coordinates in the
tetrahedron and those at the barycentres of the faces `{0}`, `{0, 1}`, `{0, 1, 2}` and
`{0, 1, 2, 3}`.

## Main statements

* `Published2.Links.BarycentricSubdivision.ofSubdivision_chamberWeights`: from the subdivision to
  the tetrahedron.
* `Published2.Links.BarycentricSubdivision.isSorted_iff_mem_simplex`: the simplex.
* `Published2.Links.BarycentricSubdivision.toSubdivision_eq_iff`: from the tetrahedron to the
  subdivision.
-/

noncomputable section

open Canon.BarycentricChamber Finset Published2.BarycentricSubdivision

namespace Published2.Links.BarycentricSubdivision

/-- The point with the coordinates `z` in the tetrahedron. -/
def point (z : Fin 4 → ℝ) : Fin 4 →₀ ℝ := Finsupp.equivFunOnFinite.symm z

/-- The point with the coordinates `x` at the barycentres of the faces `{0}`, `{0, 1}`, `{0, 1, 2}`
and `{0, 1, 2, 3}`. -/
def chamberWeights : (Fin 4 → ℝ) →ₗ[ℝ] Finset (Fin 4) →₀ ℝ :=
  ∑ j, Finsupp.lsingle (Iic j) ∘ₗ LinearMap.proj j

/-- The weights as a sum. -/
theorem chamberWeights_apply (x : Fin 4 → ℝ) :
    chamberWeights x = ∑ j, Finsupp.single (Iic j) (x j) := by
  simp [chamberWeights]

/-- Different numbers give different faces. -/
theorem Iic_inj {i j : Fin 4} : Iic i = Iic j ↔ i = j :=
  (by decide : ∀ i j : Fin 4, Iic i = Iic j ↔ i = j) i j

/-- The value at one of these faces. -/
theorem chamberWeights_Iic (x : Fin 4 → ℝ) (j : Fin 4) : chamberWeights x (Iic j) = x j := by
  simp [chamberWeights_apply, Finsupp.single_apply, Iic_inj]

/-- The value at any other face is zero. -/
theorem exists_of_chamberWeights_ne_zero {x : Fin 4 → ℝ} {s : Finset (Fin 4)}
    (h : chamberWeights x s ≠ 0) : ∃ j, Iic j = s := by
  by_contra! hs
  exact h (by simp [chamberWeights_apply, hs])

/-- **The changes of coordinates from the barycentres to the tetrahedron agree**, for all weights of
the four barycentres. -/
theorem ofSubdivision_chamberWeights (x : Fin 4 → ℝ) :
    ofSubdivision (chamberWeights x) = point (ofCentred x) := by
  have hc : ∀ j : Fin 4, ((Iic j).card : ℝ) = j.1 + 1 := fun j => by
    rw [Fin.card_Iic]
    push_cast
    rfl
  ext i
  rw [chamberWeights_apply, map_sum, Finsupp.finsetSum_apply, Fin.sum_univ_four]
  simp only [ofSubdivision, Finsupp.linearCombination_single, Finsupp.smul_apply,
    Finsupp.indicator_apply, mem_Iic, hc]
  fin_cases i <;> simp [point, ofCentred] <;> ring

/-- The simplex of the subdivision consists of the combinations of its corners. -/
theorem simplex_eq_image :
    simplex (univ.image Iic) = (ofSubdivision ∘ₗ chamberWeights) '' stdSimplex ℝ (Fin 4) := by
  rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, simplex, coe_image, coe_univ,
    Set.image_univ, ← Set.range_comp, ← Set.range_comp]
  refine congrArg (fun f => convexHull ℝ (Set.range f)) (funext fun j => ?_)
  refine congrArg ofSubdivision (Eq.symm ?_)
  rw [chamberWeights_apply, sum_eq_single j]
  · simp
  · intro i _ h
    simp [h.symm]
  · simp

/-- **Sorted coordinates** are those of the points in the simplex of the barycentric subdivision
with the barycentres of the faces `{0}`, `{0, 1}`, `{0, 1, 2}` and `{0, 1, 2, 3}` as corners. -/
theorem isSorted_iff_mem_simplex (z : Fin 4 → ℝ) :
    IsSorted z ↔ point z ∈ simplex (univ.image Iic) := by
  rw [simplex_eq_image]
  constructor
  · intro h
    refine ⟨toCentred z, toCentred_mem h, ?_⟩
    rw [LinearMap.comp_apply, ofSubdivision_chamberWeights, ofCentred_toCentred]
  · rintro ⟨x, hx, h⟩
    rw [LinearMap.comp_apply, ofSubdivision_chamberWeights] at h
    rw [← Finsupp.equivFunOnFinite.symm.injective h]
    exact isSorted_ofCentred hx

/-- Weights of the four barycentres as coordinates with respect to the subdivision. -/
theorem isCoordinates_chamberWeights {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    IsCoordinates ⊤ (point (ofCentred x)) (chamberWeights x) := by
  have hne : ∀ s ∈ (chamberWeights x).support, ∃ j, Iic j = s := fun s hs =>
    exists_of_chamberWeights_ne_zero (Finsupp.mem_support_iff.1 hs)
  have hsum : ∑ s ∈ (chamberWeights x).support, chamberWeights x s = 1 := by
    have h := Finsupp.linearCombination_apply ℝ (v := fun _ => (1 : ℝ)) (chamberWeights x)
    rw [Finsupp.sum, chamberWeights_apply, map_sum] at h
    simpa [hx.2, chamberWeights_apply] using h.symm
  refine ⟨⟨?_, fun s hs => ?_, fun s hs t ht _ => ?_⟩, fun s => ?_, hsum, ?_⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at hsum
    exact zero_ne_one hsum
  · obtain ⟨j, rfl⟩ := hne s hs
    exact nonempty_Iic
  · obtain ⟨i, rfl⟩ := hne s hs
    obtain ⟨j, rfl⟩ := hne t ht
    exact (le_total i j).imp Iic_subset_Iic.2 Iic_subset_Iic.2
  · by_cases h : chamberWeights x s = 0
    · exact h.ge
    · obtain ⟨j, rfl⟩ := exists_of_chamberWeights_ne_zero h
      rw [chamberWeights_Iic]
      exact hx.1 j
  · rw [← ofSubdivision_chamberWeights, ofSubdivision, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine sum_congr rfl fun s hs => congrArg _ (Finsupp.ext fun v => ?_)
    obtain ⟨j, rfl⟩ := hne s hs
    rw [centroid_single_apply nonempty_Iic, Finsupp.indicator_apply]
    rfl

/-- **The changes of coordinates from the tetrahedron to the barycentres agree** at a point of the
tetrahedron exactly when its coordinates are sorted. -/
theorem toSubdivision_eq_iff {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) :
    toSubdivision ⊤ (point z) = chamberWeights (toCentred z) ↔ IsSorted z := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_isCoordinates_iff.2 <|
      (Geometry.SimplicialComplex.mem_space_onFinsupp (⊤ : PreAbstractSimplicialComplex (Fin 4))
        (point z)).2 ⟨univ, univ_nonempty, hz.1, hz.2, fun i hi => absurd (mem_univ i) hi⟩
    have h0 : ∀ j, 0 ≤ toCentred z j := fun j => by
      rw [← chamberWeights_Iic (toCentred z), ← h]
      exact (hc.nonneg _).trans_eq (hc.coordinate_eq _).symm
    rw [← ofCentred_toCentred z]
    refine isSorted_ofCentred ⟨h0, ?_⟩
    rw [← hz.2, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [toCentred]
    ring
  · intro h
    have := isCoordinates_chamberWeights (toCentred_mem h)
    rw [ofCentred_toCentred] at this
    exact Finsupp.ext this.coordinate_eq

end Published2.Links.BarycentricSubdivision
