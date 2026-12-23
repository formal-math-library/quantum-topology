/-
The mirror image of a tame link of the 3-sphere is tame.
-/
import Canon.Knot.TameLink
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.TrefoilMirror

/-!
# The mirror image of a tame link

* `Knot.IsTameLink.mirror`: the image of a tame link under the reflection
  `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere is tame.  The reflection of the sphere
  corresponds, under the inverse stereographic projection, to a reflection of 3-space, which
  carries polygonal links to polygonal links.
-/

namespace Knot

/-- The image of a tame link under the reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the
3-sphere is tame. -/
theorem IsTameLink.mirror {l : ℕ}
    {L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsTameLink L) :
    IsTameLink fun i t => sphereReflect (L i t) := by
  obtain ⟨hc, hp, hi, P, ⟨K, hK, hKd, rfl⟩, φ, hφc, hφ0, hφ1⟩ := h
  refine ⟨fun i => sphereReflect.continuous.comp (hc i),
    fun i t => congrArg sphereReflect (hp i t),
    fun i j s t hst => hi i j s t (sphereReflect.injective hst),
    ⋃ i, mirrorMap '' K i, ⟨fun i => mirrorMap '' K i, fun i => ?_, fun i j hij => ?_, rfl⟩,
    fun t => (sphereReflect.symm.trans (φ t)).trans sphereReflect, ?_, ?_, ?_⟩
  · exact (hK i).map mirrorMap.toLinearEquiv.toLinearMap.toAffineMap mirrorMap.injective
  · exact (Set.disjoint_image_iff mirrorMap.injective).2 (hKd hij)
  · exact sphereReflect.continuous.comp
      (hφc.comp (continuous_fst.prodMk (sphereReflect.symm.continuous.comp continuous_snd)))
  · ext x
    simp [hφ0]
  · have e1 : (⋃ i, Set.range fun t => sphereReflect (L i t)) =
        sphereReflect '' ⋃ i, Set.range (L i) := by
      rw [Set.image_iUnion]
      exact Set.iUnion_congr fun i => Set.range_comp sphereReflect (L i)
    have e2 : stereoInv '' (⋃ i, mirrorMap '' K i) = sphereReflect '' (stereoInv '' ⋃ i, K i) := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨_, ⟨i, x, hx, rfl⟩, rfl⟩
        exact ⟨stereoInv x, ⟨x, ⟨i, hx⟩, rfl⟩, sphereReflect_stereoInv x⟩
      · rintro ⟨_, ⟨x, ⟨i, hx⟩, rfl⟩, rfl⟩
        exact ⟨mirrorMap x, ⟨i, x, hx, rfl⟩, (sphereReflect_stereoInv x).symm⟩
    rw [e1, e2, ← hφ1]
    ext y
    simp only [Set.mem_image, Homeomorph.trans_apply]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨φ 1 x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨sphereReflect x, ⟨x, hx, rfl⟩, by simp⟩

end Knot
