/-
Extending a subdivision of the end of a collapse over the whole complex.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Horn
import Canon.Lemmas.HandleCalculus.Collapse.Staircase
import Canon.Lemmas.HandleCalculus.Collapse.Union

/-!
# Extending subdivisions along collapses

Every subdivision of the end of a collapse extends to a subdivision of the start which collapses
onto it: over the horn of each elementary collapse the new simplices are staircases in the
direction from the apex to the centre of the free face.

* `HandleCalculus.exists_extension_step`: one elementary collapse.
* `HandleCalculus.exists_extension`: a collapse.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every subdivision of the end of an elementary collapse extends to a subdivision of the start
that collapses onto it. -/
theorem exists_extension_step {S L R : SimplicialComplex ℝ E}
    (h : IsElementaryCollapse S L) (hR : R.faces.Finite) (hsp : R.space = L.space)
    (href : ∀ s ∈ R.faces, ∃ t ∈ L.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    ∃ S' : SimplicialComplex ℝ E, S'.faces.Finite ∧ S'.space = S.space ∧
      (∀ s ∈ S'.faces, ∃ t ∈ S.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
      R.faces ⊆ S'.faces ∧ Relation.ReflTransGen IsElementaryCollapse S' R := by
  classical
  obtain ⟨σ, d, ℓ, -, hσ, hLS, -, hSsp, hd, hℓ, hsweep, -⟩ := exists_horn h
  let H : SimplicialComplex ℝ E := restrictFaces R
    (fun s => convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E))
    fun s t hts hs => (convexHull_mono (Finset.coe_subset.2 hts)).trans hs
  have hH : H.space = L.space ∩ convexHull ℝ (σ : Set E) := by
    rw [← hsp]
    exact space_restrictFaces_convexHull hσ hLS href
  obtain ⟨A, B, hA, hAsp, -, hlow, -, hBf, -, hAB⟩ := exists_staircase H ⊥
    (hR.subset fun s hs => hs.1) (Set.empty_subset _) d (fun _ => 0) ℓ
    (fun _ _ => ⟨AffineMap.const ℝ E 0, fun _ _ => rfl⟩) (fun _ _ => ⟨ℓ, fun _ _ => rfl⟩)
    (fun z hz => hℓ z (hH ▸ vertices_subset_space hz)) (hH ▸ hd)
  have hBH : B = H := by
    refine SimplicialComplex.ext (Set.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩)
    · rcases hBf u hu with ⟨z, hz, he⟩ | ⟨z, hz, -⟩
      · have e : u = z := Finset.coe_injective (by simpa using he)
        exact e ▸ hz
      · exact absurd hz (Set.notMem_empty z)
    · obtain ⟨w, hw, he⟩ := hlow u hu
      have e : w = u := Finset.coe_injective (by simpa using he)
      exact e ▸ hw
  subst hBH
  have hAσ : A.space = convexHull ℝ (σ : Set E) := by rw [hAsp, hH, hsweep]
  obtain ⟨S', hS'f, hS'sp⟩ := exists_union (A := A) (B := R) (C := H)
    (faces_subset_of_reflTransGen hAB) (fun s hs => hs.1)
    (by rw [hAσ, hsp, hH, inter_comm])
  refine ⟨S', hS'f ▸ hA.union hR, ?_, fun s hs => ?_, hS'f ▸ Set.subset_union_right,
    reflTransGen_union hAB S' hS'f
      (fun s hs => ⟨hs.2, (A.convexHull_subset_space hs.1).trans hAσ.le⟩) fun s hs => hs.1⟩
  · rw [hS'sp, hAσ, hsp, hSsp, union_comm]
  · rcases (hS'f ▸ hs : s ∈ A.faces ∪ R.faces) with h | h
    · exact ⟨σ, hσ, (A.convexHull_subset_space h).trans hAσ.le⟩
    · obtain ⟨w, hw, hsw⟩ := href s h
      exact ⟨w, hLS hw, hsw⟩

/-- Every subdivision of the end of a collapse extends to a subdivision of the start that
collapses onto it. -/
theorem exists_extension {S L : SimplicialComplex ℝ E}
    (h : Relation.ReflTransGen IsElementaryCollapse S L) :
    ∀ R : SimplicialComplex ℝ E, R.faces.Finite → R.space = L.space →
    (∀ s ∈ R.faces, ∃ t ∈ L.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) →
    ∃ S' : SimplicialComplex ℝ E, S'.faces.Finite ∧ S'.space = S.space ∧
      (∀ s ∈ S'.faces, ∃ t ∈ S.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
      R.faces ⊆ S'.faces ∧ Relation.ReflTransGen IsElementaryCollapse S' R := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun R hR hsp href => ⟨R, hR, hsp, href, subset_rfl, Relation.ReflTransGen.refl⟩
  | head hstep _ ih =>
    intro R hR hsp href
    obtain ⟨R₁, hR₁, hsp₁, href₁, hsub₁, hcol₁⟩ := ih R hR hsp href
    obtain ⟨S', hS', hsp', href', hsub', hcol'⟩ := exists_extension_step hstep hR₁ hsp₁ href₁
    exact ⟨S', hS', hsp', href', hsub₁.trans hsub', hcol'.trans hcol₁⟩

end HandleCalculus
