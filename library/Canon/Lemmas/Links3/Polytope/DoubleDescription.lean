import Canon.Lemmas.Links3.Polytope.Face
import Canon.Published3.Polytope.DoubleDescription

/-!
# Double descriptions of polytopes

The points of a double description are the vertices of the polytope, and the incidences tell which
of them lie in a face.

## Main results

* `Published3.extremePoints_solutionSet`: the vertices of the polytope.
* `Published3.faceVertices_eq_image`: the vertices of a face.
-/

namespace Published3

open Set

variable {E ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : AffineSubspace ℝ E}
  {ℓ : ι → E →ᵃ[ℝ] ℝ} {v : J → E} {T : J → Set ι}

/-- The solutions are the part of the affine space that lies in all half-spaces. -/
theorem solutionSet_eq_inter [Finite ι] : solutionSet A ℓ = (A : Set E) ∩ ⋂ i, ℓ i ⁻¹' Ici 0 := by
  ext x
  simp [solutionSet]

/-- The solutions of linear inequalities are a convex set. -/
theorem convex_solutionSet [Finite ι] : Convex ℝ (solutionSet A ℓ) := by
  rw [solutionSet_eq_inter]
  exact A.convex.inter (convex_iInter fun i => (convex_Ici 0).affine_preimage (ℓ i))

/-- The points of a double description are the vertices of the polytope. -/
theorem extremePoints_solutionSet [Finite ι] [Finite J] (h : IsDoubleDescription A ℓ v T) :
    (solutionSet A ℓ).extremePoints ℝ = range v := by
  rw [← h.convexHull_range, extremePoints_convexHull_range h.convexIndependent]

/-- The vertices of the face on which the forms in `S` vanish are the vertices whose incidences
contain `S`. -/
theorem faceVertices_eq_image [Finite ι] [Finite J] (h : IsDoubleDescription A ℓ v T) (S : Set ι) :
    faceVertices A ℓ S = v '' {j | S ⊆ T j} := by
  have hex : IsExtreme ℝ (solutionSet A ℓ) {x | x ∈ solutionSet A ℓ ∧ ∀ i ∈ S, ℓ i x = 0} := by
    refine ⟨fun x hx => hx.1, fun x hx y hy z hz hzxy => ⟨hx, fun i hi => ?_⟩⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzxy
    have h0 := hz.2 i hi
    have h1 : ℓ i (a • x + b • y) = a * ℓ i x + b * ℓ i y := Convex.combo_affine_apply hab
    rw [h1] at h0
    have h2 := mul_nonneg hb.le (hy.2 i)
    have h3 := mul_nonneg ha.le (hx.2 i)
    exact (mul_eq_zero.1 (by linarith)).resolve_left ha.ne'
  rw [faceVertices, hex.extremePoints_eq, extremePoints_solutionSet h]
  ext x
  constructor
  · rintro ⟨hx, j, rfl⟩
    exact ⟨j, fun i hi => (h.mem_iff i j).2 (hx.2 i hi), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨?_, fun i hi => (h.mem_iff i j).1 (hj hi)⟩, j, rfl⟩
    rw [← h.convexHull_range]
    exact subset_convexHull ℝ _ ⟨j, rfl⟩

end Published3
