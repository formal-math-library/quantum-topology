/-
The cappings of a compact surface in the proofs about quantum representations.
-/
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Lemmas.Links2.Subsurface.Capping
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Published2.Subsurface.Extension

/-!
# Cappings of compact surfaces

A capping of the proofs places a compact surface in a surface without boundary as the complement of
the open unit discs in disjoint smooth planes.  The official notion of capping is topological.  The
cappings of the proofs are the official ones by smooth maps with disjoint planes in which every
boundary circle gets a disc, and the homeomorphisms are extended over the discs in the same way.

## Main results

* `Published2.Links.QuantumRep.isCapping`, `exists_capping_iff`: which official cappings arise.
* `Published2.Links.QuantumRep.preimage_frontier`: the boundary is the frontier.
* `Published2.Links.QuantumRep.extendHomeomorph_eq_extendHom`: the extension of homeomorphisms.
-/

noncomputable section

open Set Function Metric Topology Published2.Surface
open scoped Manifold ContDiff

namespace Published2.Links.QuantumRep

variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {n : ℕ}

/-- The complex line as the Euclidean plane. -/
def plane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The plane takes a ball about the origin to the ball of the same radius. -/
theorem image_plane_ball : plane '' ball 0 1 = ball 0 1 := by rw [plane.image_ball, map_zero]

theorem image_plane_sphere : plane '' sphere 0 1 = sphere 0 1 := by
  rw [plane.image_sphere, map_zero]

/-- Every boundary circle is capped. -/
theorem iUnion_cappedCircle (c : QuantumRep.Capping S X n) :
    ⋃ i, cappedCircle c.map (fun i => c.disc i ∘ plane) i = (𝓡∂ 2).boundary S := by
  simp only [cappedCircle, image_comp, image_plane_sphere]
  rw [← preimage_iUnion, ← c.image_boundary, preimage_image_eq _ c.injective_map]

omit [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- The circles along which the discs are glued lie in the surface. -/
theorem image_sphere_subset {e : S → X} {D : Fin n → ℂ → X} (h : IsCapping e D) (i : Fin n) :
    D i '' sphere 0 1 ⊆ range e := by
  rintro _ ⟨z, hz, rfl⟩
  rw [h.range_eq, mem_compl_iff, mem_iUnion]
  rintro ⟨j, w, hw, hwz⟩
  obtain rfl | hij := eq_or_ne i j
  · obtain rfl := (h.isOpenEmbedding i).injective hwz
    exact (mem_ball.1 hw).ne hz
  · exact disjoint_left.1 (h.disjoint hij) (mem_image_of_mem _ (sphere_subset_closedBall hz))
      (hwz ▸ mem_image_of_mem _ (ball_subset_closedBall hw))

variable [CompactSpace S] [T2Space X]

/-- **Cappings.**  A capping of the proofs is an official capping. -/
theorem isCapping (c : QuantumRep.Capping S X n) :
    IsCapping c.map fun i => c.disc i ∘ plane where
  isClosedEmbedding := c.isClosedEmbedding_map
  isOpenEmbedding i := by
    refine IsOpenEmbedding.comp ?_ plane.toHomeomorph.isOpenEmbedding
    exact .of_continuous_injective_isOpenMap (c.contMDiff_disc i).continuous (c.injective_disc i)
      (Manifold.isOpenMap_of_bijective_mfderiv ((c.contMDiff_disc i).of_le (by simp))
        (c.bijective_mfderiv_disc i))
  disjoint i j hij := by
    refine (c.disjoint hij).mono ?_ ?_ <;>
    · rw [image_comp]
      exact image_subset_range _ _
  locallyFinite := locallyFinite_of_finite _
  range_eq := by
    rw [c.range_map]
    simp only [image_comp, image_plane_ball]

/-- **The cappings of the proofs**, for a compact surface `S` and a Hausdorff surface `X` without
boundary, are exactly the official cappings by smooth immersions with disjoint planes in which every
boundary circle gets a disc. -/
theorem exists_capping_iff {e : S → X} {D : Fin n → ℂ → X} :
    (∃ c : QuantumRep.Capping S X n, c.map = e ∧ ∀ i, c.disc i ∘ plane = D i) ↔
      IsCapping e D ∧ ⋃ i, cappedCircle e D i = (𝓡∂ 2).boundary S ∧
        (ContMDiff (𝓡∂ 2) (𝓡 2) ∞ e ∧ ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) e x)) ∧
        (∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (D i ∘ plane.symm) ∧
          ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) (D i ∘ plane.symm) z)) ∧
        Pairwise fun i j => Disjoint (range (D i)) (range (D j)) := by
  constructor
  · rintro ⟨c, rfl, h⟩
    obtain rfl : (fun i => c.disc i ∘ plane) = D := funext h
    have hD : ∀ i, (c.disc i ∘ plane) ∘ plane.symm = c.disc i := fun i => by
      rw [comp_assoc, plane.self_comp_symm, comp_id]
    refine ⟨isCapping c, iUnion_cappedCircle c, ⟨c.contMDiff_map, c.bijective_mfderiv_map⟩,
      fun i => ?_, fun i j hij => ?_⟩
    · rw [hD]
      exact ⟨c.contMDiff_disc i, c.bijective_mfderiv_disc i⟩
    · show Disjoint (range (c.disc i ∘ plane)) (range (c.disc j ∘ plane))
      rw [plane.surjective.range_comp, plane.surjective.range_comp]
      exact c.disjoint hij
  · rintro ⟨h, hb, ⟨he, he'⟩, hD, hd⟩
    have hball : ∀ i, (D i ∘ plane.symm) '' ball 0 1 = D i '' ball 0 1 := fun i => by
      rw [image_comp, plane.symm.image_ball, map_zero]
    have hsphere : ∀ i, (D i ∘ plane.symm) '' sphere 0 1 = D i '' sphere 0 1 := fun i => by
      rw [image_comp, plane.symm.image_sphere, map_zero]
    refine ⟨{ map := e
              disc := fun i => D i ∘ plane.symm
              contMDiff_map := he
              injective_map := h.isClosedEmbedding.injective
              bijective_mfderiv_map := he'
              contMDiff_disc := fun i => (hD i).1
              injective_disc := fun i => (h.isOpenEmbedding i).injective.comp plane.symm.injective
              bijective_mfderiv_disc := fun i => (hD i).2
              disjoint := fun i j hij => ?_
              range_map := ?_
              image_boundary := ?_ }, rfl, fun i => ?_⟩
    · show Disjoint (range (D i ∘ plane.symm)) (range (D j ∘ plane.symm))
      rw [plane.symm.surjective.range_comp, plane.symm.surjective.range_comp]
      exact hd hij
    · simp only [hball, h.range_eq]
    · simp only [hsphere]
      rw [← hb]
      simp only [cappedCircle]
      rw [← preimage_iUnion, image_preimage_eq_of_subset]
      exact iUnion_subset (image_sphere_subset h)
    · rw [comp_assoc, plane.symm_comp_self, comp_id]

/-- The boundary of the surface is its frontier in the capped surface. -/
theorem preimage_frontier (c : QuantumRep.Capping S X n) :
    c.map ⁻¹' frontier (range c.map) = (𝓡∂ 2).boundary S :=
  (isCapping c).preimage_frontier.trans (iUnion_cappedCircle c)

/-- **The extension of homeomorphisms** over the discs by the identity is the official one, which
induces the extension of mapping classes. -/
theorem extendHomeomorph_eq_extendHom (c : QuantumRep.Capping S X n)
    (f : Homeomorph.fixing ((𝓡∂ 2).boundary S)) :
    Subsurface.extendHomeomorph c.isClosedEmbedding_map ⟨f, (preimage_frontier c).symm ▸ f.2⟩ =
      c.extendHom f :=
  rfl

end Published2.Links.QuantumRep
