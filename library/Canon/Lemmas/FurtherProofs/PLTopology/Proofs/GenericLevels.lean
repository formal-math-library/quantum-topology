import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LevelProduct
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SmallSphere

/-!
# Generic levels of a piecewise-affine function

All but finitely many values of a piecewise-affine function on a compact polyhedron are regular:
near the points of such a level the polyhedron is the product of the level with a line, and the
function is the height.  Given finitely many other polyhedra, these are products with the same line
too, again with finitely many exceptions.

## Main results

* `PLTopology.exists_finite_isGermIso_level`: all but finitely many values are regular.
-/

open Set Filter Topology Canon Canon.Ends Geometry.SimplicialComplex HandleCalculus

namespace PLTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a level of a piecewise-affine function on a compact polyhedron, with finitely many
exceptions, the polyhedron is the product of the level and a line and the function is the height.
The projection to the level preserves given polyhedra. -/
theorem exists_finite_isGermIso_level {P : Set E} (hP : IsCompactPolyhedron P) {h : E → ℝ}
    (hh : IsPiecewiseAffineOn h P) {𝓢 : Set (Set E)} (h𝓢 : 𝓢.Finite)
    (hS : ∀ S ∈ 𝓢, IsCompactPolyhedron S) : ∃ T : Set ℝ, T.Finite ∧ ∀ x ∈ P, h x ∉ T → ∃ u : E,
      IsGermIso (fun y ↦ (y - (h y - h x) • u, h y - h x)) (fun p ↦ p.1 + p.2 • u) P x
        ({y ∈ P | h y = h x} ×ˢ univ) (x, 0) ∧
          ∀ S ∈ 𝓢, ∀ᶠ y in 𝓝[P] x, y ∈ S ↔ y - (h y - h x) • u ∈ S := by
  classical
  obtain ⟨K₀, hK₀, rfl⟩ := hP
  obtain ⟨K₁, hK₁, hsub₁, haff₁⟩ := exists_subdivision_affineOn hK₀ hh
  choose! C hC hCS using hS
  obtain ⟨K, hK, hsub, -, hcell⟩ := exists_subdivision hK₁ ∅ (h𝓢.biUnion fun S hS ↦ hC S hS)
  have haff : ∀ s ∈ K.faces, ∃ g : E →ᴬ[ℝ] ℝ, EqOn h g (convexHull ℝ (s : Set E)) := fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hsub.exists_face s hs
    obtain ⟨g, hg⟩ := haff₁ t ht
    exact ⟨g, hg.mono (convexHull_min hst (convex_convexHull ℝ _))⟩
  have hmem : ∀ S ∈ 𝓢, ∀ s ∈ K.faces, ∀ y ∈ openFace s, ∀ z ∈ openFace s, y ∈ S → z ∈ S := by
    intro S hS s hs y hy z hz hyS
    rw [← hCS S hS] at hyS ⊢
    exact hcell _ (subset_biUnion_of_mem hS) s hs (.inr ⟨y, hy, hyS⟩)
      (openFace_subset_convexHull s hz)
  rw [← hsub₁.space_eq, ← hsub.space_eq] at hh ⊢
  have hvert : K.vertices.Finite := (hK.biUnion fun s _ ↦ s.finite_toSet).subset fun v hv ↦
    mem_biUnion hv (by simp)
  refine ⟨h '' K.vertices, hvert.image h, fun x hx hxS ↦ ?_⟩
  obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace K hx
  obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hσ
  have hv : ∀ v ∈ σ, h v ∈ h '' K.vertices := fun v hv ↦ mem_image_of_mem h
    (K.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ σ, h a ≠ h b := by
    by_contra! hconst
    obtain ⟨g, hg⟩ := haff σ hσ
    obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.1 (openFace_subset_convexHull σ hxσ)
    refine hxS ?_
    rw [hg (openFace_subset_convexHull σ hxσ), ← hwx, affine_sum_smul g hw1,
      Finset.sum_congr rfl fun v hv ↦ by
        rw [← hg (subset_convexHull ℝ _ hv), ← hconst v hv], ← Finset.sum_smul, hw1, one_smul]
    exact hv a ha
  obtain ⟨u, hu, hface⟩ := exists_isGermIso_level hK hh haff hσ hxσ ha hb hab
  refine ⟨u, hu, fun S hS ↦ hface.mono ?_⟩
  rintro y ⟨t, ht, hy, hy'⟩
  exact ⟨hmem S hS t ht y hy _ hy', hmem S hS t ht _ hy' y hy⟩

end PLTopology
