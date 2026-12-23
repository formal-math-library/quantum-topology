/-
Uniqueness of tubular neighbourhoods of a link, with the homotopy classes of the curves on the
boundary tori.
-/
import Canon.Lemmas.Knot.TubeUniqueRadial
import Canon.Lemmas.Knot.TubeRadialHomotopy
import Canon.Lemmas.Knot.TubeSolidImage

/-!
# Uniqueness of tubes and the curves on the boundary tori

Two tubes `T` and `T'` of a link in a Hausdorff 3-manifold differ by a homeomorphism of the
manifold that fixes the link (`Knot.Tube.exists_homeomorph_image_eq`).  The homeomorphism is a
composition of radial maps along the two tubes, and a radial map moves every curve off the link
by a homotopy.  Hence the homeomorphism can be chosen so that it moves the closed curves of the
boundary tori of `T` by homotopies in the complement of the link: it does not change their
classes there.  This is what makes the slope of a curve on the boundary torus of a knot
independent of the tube.

## Main statement

* `Knot.Tube.exists_homeomorph_image_eq_homotopic`: uniqueness of tubes, with the homotopy
  statement.
-/

open scoped Manifold
open Set Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **Uniqueness of tubes, with the homotopy classes of the boundary curves.**  For two tubes
`T` and `T'` of a link in a Hausdorff 3-manifold there is a homeomorphism `h` of the manifold
that fixes the link pointwise, carries the solid tori, the neighbourhoods, the exterior and the
boundary tori of `T` onto those of `T'`, and moves every closed curve `c` of the `i`-th boundary
torus of `T` by a homotopy: `h ∘ c` is homotopic to `c` in the complement of the `i`-th
component. -/
theorem exists_homeomorph_image_eq_homotopic [T2Space M] (T T' : Tube L) :
    ∃ h : M ≃ₜ M, (∀ i t, h (L i t) = L i t) ∧
      (∀ i, h '' (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
        T' i '' (univ ×ˢ closedBall (0 : ℂ) 1)) ∧
      h '' T.closedTube = T'.closedTube ∧ h '' T.openTube = T'.openTube ∧
      h '' T.exterior = T'.exterior ∧ (∀ i, h '' T.boundaryTorus i = T'.boundaryTorus i) ∧
      ∀ (i : Fin n) (c c' : C(Circle, ↥(Set.range (L i))ᶜ)),
        (∀ z, (c z : M) ∈ T.boundaryTorus i) → (∀ z, (c' z : M) = h (c z)) →
          c'.Homotopic c := by
  obtain ⟨A, B, C, a, r, hA, hB, hC, -, -, hAim, hBim, hCim⟩ := exists_homeomorph_isRadial T T'
  have hCs : T'.IsRadial C.symm := hC.symm
  have hsolid : ∀ i, ((A.trans B).trans C.symm) '' (T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) =
      T' i '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
    intro i
    have h1 : ⇑((A.trans B).trans C.symm) = C.symm ∘ B ∘ A := rfl
    rw [h1, image_comp, image_comp, hAim, hBim, ← hCim, ← image_comp, C.symm_comp_self, image_id]
  obtain ⟨hcl, hop, hext, hbd⟩ := image_eq_of_image_solidTorus_eq _ hsolid
  refine ⟨(A.trans B).trans C.symm, fun i t => ?_, hsolid, hcl, hop, hext, hbd,
    fun i c c' hc hc' => ?_⟩
  · show C.symm (B (A (L i t))) = L i t
    rw [hA.apply_link, hB.apply_link, hCs.apply_link]
  · -- the curve after the first and after the second radial map
    have hmemA : ∀ z, A (c z) ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) (a i)) := by
      intro z
      rw [← hAim i]
      obtain ⟨p, ⟨-, hp⟩, hpz⟩ := hc z
      exact mem_image_of_mem A ⟨p, ⟨mem_univ _, sphere_subset_closedBall hp⟩, hpz⟩
    have hmemB : ∀ z, B (A (c z)) ∈ Set.range (T' i) := by
      intro z
      have h1 : B (A (c z)) ∈ T' i '' (univ ×ˢ closedBall (0 : ℂ) (r i)) := by
        rw [← hBim i]
        exact mem_image_of_mem B (hmemA z)
      exact image_subset_range _ _ h1
    have hnot1 : ∀ z, A (c z) ∉ Set.range (L i) := fun z hz =>
      (c z).2 ((hA.apply_mem_range_link_iff i _).1 hz)
    have hnot2 : ∀ z, B (A (c z)) ∉ Set.range (L i) := fun z hz =>
      hnot1 z ((hB.apply_mem_range_link_iff i _).1 hz)
    let c₁ : C(Circle, ↥(Set.range (L i))ᶜ) := ⟨fun z => ⟨A (c z), hnot1 z⟩,
      Continuous.subtype_mk (A.continuous.comp (continuous_subtype_val.comp c.continuous)) _⟩
    let c₂ : C(Circle, ↥(Set.range (L i))ᶜ) := ⟨fun z => ⟨B (A (c z)), hnot2 z⟩,
      Continuous.subtype_mk
        (B.continuous.comp (A.continuous.comp (continuous_subtype_val.comp c.continuous))) _⟩
    have e1 : c₁.Homotopic c := hA.homotopic_comp A.continuous i c c₁
      (fun z => by obtain ⟨p, -, hp⟩ := hc z; exact ⟨p, hp⟩) fun _ => rfl
    have e2 : c₂.Homotopic c₁ := hB.homotopic_comp B.continuous i c₁ c₂
      (fun z => (hB.apply_mem_range_iff i _).1 (hmemB z)) fun _ => rfl
    have e3 : c'.Homotopic c₂ := hCs.homotopic_comp C.symm.continuous i c₂ c' hmemB
      fun z => by rw [hc' z]; rfl
    exact (e3.trans e2).trans e1

end Knot.Tube
