/-
In a 3-manifold the core of every embedded solid torus is a tame knot.
-/
import Canon.Knot.Tame
import Canon.Lemmas.Knot.SolidTorusOpen

/-!
# Tame knots from embedded solid tori

A subset `K` of the `3`-sphere is tame (`Knot.IsTame`) when it has a tube, that is when it is the
core of an embedded solid torus that is a neighbourhood of `K`.  The second condition is
automatic in the sphere and in the solid torus, by invariance of domain
(`Knot.range_mem_nhdsSet_image_core`), so that tameness is the existence of an embedding of the
solid torus with core `K`.

## Main results

* `Knot.IsTame.of_isEmbedding`, `Knot.isTame_iff_exists_isEmbedding`: in the `3`-sphere.
* `Knot.exists_isTube_of_isEmbedding_solidTorus`,
  `Knot.exists_isTube_solidTorus_iff_exists_isEmbedding`: in the solid torus.
-/

open Set Metric Topology

namespace Knot

/-- In the `3`-sphere, the image of the core circle under an embedding of the solid torus is
tame. -/
theorem IsTame.of_isEmbedding {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : IsEmbedding ν) (hK : ν '' {p | (p.2 : ℂ) = 0} = K) : IsTame K :=
  ⟨ν, hν, hK, hK ▸ range_mem_nhdsSet_image_core_of_chartedSpace hν.continuous hν.injective⟩

/-- A subset of the `3`-sphere is tame exactly when some embedding of the solid torus maps the
core circle onto it. -/
theorem isTame_iff_exists_isEmbedding (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsTame K ↔ ∃ ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = K :=
  ⟨fun ⟨ν, hν, hK, _⟩ => ⟨ν, hν, hK⟩, fun ⟨_, hν, hK⟩ => IsTame.of_isEmbedding hν hK⟩

/-- In the solid torus, the image of the core circle under an embedding of the solid torus into
itself has a tube. -/
theorem exists_isTube_of_isEmbedding_solidTorus {K : Set (Circle × closedBall (0 : ℂ) 1)}
    {ν : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1} (hν : IsEmbedding ν)
    (hK : ν '' {p | (p.2 : ℂ) = 0} = K) : ∃ ν, IsTube K ν :=
  ⟨ν, hν, hK, hK ▸ range_mem_nhdsSet_image_core_solidTorus hν.continuous hν.injective⟩

/-- A subset of the solid torus has a tube exactly when some embedding of the solid torus into
itself maps the core circle onto it. -/
theorem exists_isTube_solidTorus_iff_exists_isEmbedding
    (K : Set (Circle × closedBall (0 : ℂ) 1)) :
    (∃ ν, IsTube K ν) ↔ ∃ ν : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1,
      IsEmbedding ν ∧ ν '' {p | (p.2 : ℂ) = 0} = K :=
  ⟨fun ⟨ν, hν, hK, _⟩ => ⟨ν, hν, hK⟩,
    fun ⟨_, hν, hK⟩ => exists_isTube_of_isEmbedding_solidTorus hν hK⟩

end Knot
