import Canon.Lemmas.Skein.LensSpace.Swap
import Canon.Lemmas.Skein.LensSpace.TorusChart
import Canon.Published2.SolidTori.Core

/-!
# The solid tori of a lens space and their cores

A lens space is a quotient of the three-sphere, and the two circles `w = 0` and `z = 0` of the
sphere map to the cores of its two solid tori. This file parametrises both solid tori by `S¹ × D²`
and shows that the images of the two circles are the core circles `S¹ × {0}` in the official sense.

## Main definition

* `Published2.Links.LensSpace.firstTorus`: the parametrised solid torus.

## Main results

* `Published2.Links.LensSpace.core_firstTorus`, `Published2.Links.LensSpace.core_secondTorus`.
* `Published2.Links.LensSpace.isEmbedding_firstTorus` and
  `Published2.Links.LensSpace.range_firstTorus`: the parametrisation is an embedding onto the solid
  torus.
-/

open Metric Set Function Skein.Lens
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.LensSpace

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The first solid torus of the lens space `L(p, q)`, parametrised by `S¹ × D²`. The point `(l, ξ)`
goes to the image of the point of the sphere in the direction of `(a, a ^ q ξ)`, where
`a ^ p = l`. -/
def firstTorus (p : ℕ) (q : ℤ) (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (x : Circle × closedBall (0 : ℂ) 1) : M :=
  tubeChart p q π ((x.1, (x.2 : ℂ).re), (x.2 : ℂ).im)

variable {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The parametrisation of the solid torus is an embedding. -/
theorem isEmbedding_firstTorus [T2Space M] (h : IsCover p q o π) (hp : p ≠ 0) :
    Topology.IsEmbedding (firstTorus p q π) := by
  refine (Continuous.isClosedEmbedding ((h.contMDiff_tubeChart hp).continuous.comp
    (by fun_prop)) ?_).isEmbedding
  rintro ⟨l, ξ⟩ ⟨l', ξ'⟩ hx
  have h1 := h.injective_tubeChart hp hx
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h1.1.1 (Subtype.ext (Complex.ext h1.1.2 h1.2))

/-- The parametrised solid torus is the image of the part `|w| ≤ |z|` of the sphere. -/
theorem range_firstTorus (h : IsCover p q o π) (hp : p ≠ 0) :
    range (firstTorus p q π) = solidA π := by
  ext y
  constructor
  · rintro ⟨⟨l, ξ⟩, rfl⟩
    exact (h.tubeChart_mem_solidA_iff _).2 (mem_closedBall_zero_iff.1 ξ.2)
  · intro hy
    have hB : y ∈ (coreB π)ᶜ := by
      obtain ⟨x, hx, rfl⟩ := hy
      intro hB
      have h0 := (h.mem_coreB_iff x).1 hB
      have hx' : ‖sndC (x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖fstC (x : EuclideanSpace ℝ (Fin 4))‖ := hx
      have hn := norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
      rw [h0, norm_zero] at hx'
      rw [h0, le_antisymm hx' (norm_nonneg _), norm_zero, mem_sphere_zero_iff_norm.1 x.2] at hn
      norm_num at hn
    rw [← h.range_tubeChart hp] at hB
    obtain ⟨x, rfl⟩ := hB
    exact ⟨(x.1.1, ⟨⟨x.1.2, x.2⟩,
      mem_closedBall_zero_iff.2 ((h.tubeChart_mem_solidA_iff x).1 hy)⟩), rfl⟩

/-- **The image of the circle `w = 0` is the core of the first solid torus.** -/
theorem core_firstTorus (h : IsCover p q o π) (hp : p ≠ 0) :
    SolidTori.core (firstTorus p q π) = coreA π := by
  rw [← h.image_tubeChart_core hp]
  ext y
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨((l, 0), 0), rfl, rfl⟩
  · rintro ⟨⟨⟨l, v⟩, u⟩, hx, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    exact ⟨l, rfl⟩

/-- **The image of the circle `z = 0` is the core of the second solid torus**, which is the first
one after the two complex coordinates are exchanged. The integer `-a` is an inverse of `q`
modulo `p`. -/
theorem core_secondTorus (h : IsCover p q o π) (hp : p ≠ 0) {a b : ℤ} (hdet : a * q - b * p = -1) :
    SolidTori.core (firstTorus p (-a) (π ∘ swap)) = coreB π := by
  rw [core_firstTorus (h.comp_swap hdet) hp, coreA_comp_swap]

end Published2.Links.LensSpace
