/-
The standard Heegaard diagram of a lens space up to the choice of the parametrisations.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.LensCollar
import Canon.Lemmas.Manifold3.AttachingCirclesArcMove

/-!
# The Heegaard diagram of a lens space

On the two sides of the Heegaard torus of a lens space two circles bound: one on which the second
complex coordinate of the sphere is constant and one on which the first is.  They form a Heegaard
diagram, with any parametrisations.

## Main results

* `FloerAnalysis.LensDiagram.isHeegaardDiagram_of_range`: the diagram.
-/

open scoped Manifold ContDiff
open Set Function Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.LensDiagram

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {p : ℕ} {q s : ℤ} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}

/-- Rotated points of the Clifford torus. -/
theorem rot_sphereTorusPoint (a b u v : Circle) :
    ComplexSphere.rot a b (LensTorus.sphereTorusPoint u v) =
      LensTorus.sphereTorusPoint (a * u) (b * v) := by
  refine ComplexSphere.ext ?_ ?_
  · simp [LensTorus.sphereTorusPoint, mul_div_assoc]
  · simp [LensTorus.sphereTorusPoint, mul_div_assoc]

/-- **The Heegaard diagram of a lens space.**  Two circles with the point sets `(u, 1)` and
`(c, u)` form a Heegaard diagram. -/
theorem isHeegaardDiagram_of_range [T2Space M] (h : IsLensSpaceProjection (𝓡 3) p q f) (hp : 0 < p)
    {a b : Fin 1 → Circle → M} (ha : ∀ i, Topology.IsEmbedding (a i))
    (hb : ∀ i, Topology.IsEmbedding (b i))
    (har : ∀ i, range (a i) = range fun u => f (LensTorus.sphereTorusPoint u 1)) {c : Circle}
    (hbr : ∀ i, range (b i) = range fun u => f (LensTorus.sphereTorusPoint c u)) :
    IsHeegaardDiagram 1 (lowerBody f) (upperBody f) a b := by
  have : NeZero p := ⟨hp.ne'⟩
  have : T2Space (LensSpace p q) := LensTorus.t2Space_lensSpace
  obtain ⟨e, he⟩ := (h.comp_rot c 1).exists_homeomorph_lensSpace
  have hd := (LensTorus.isHeegaardDiagram (h.isCoprime hp)).image e
  have himg : ∀ X : Set (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      (∀ x, ComplexSphere.rot c 1 x ∈ X ↔ x ∈ X) → e '' (LensSpace.mk p q '' X) = f '' X :=
    fun X hX => by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨_, (hX x).2 hx, (he x).symm⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨x, rfl⟩ := (ComplexSphere.rot c 1).surjective x
        exact ⟨_, ⟨x, (hX x).1 hx, rfl⟩, he x⟩
  have h1 : e '' LensTorus.lowerPiece p q = lowerBody f := himg _ fun x => by
    simp only [mem_ofPred_eq, ComplexSphere.rot_zero, ComplexSphere.rot_one, norm_mul,
      Circle.norm_coe, one_mul]
  have h2 : e '' LensTorus.upperPiece p q = upperBody f := himg _ fun x => by
    simp only [mem_ofPred_eq, ComplexSphere.rot_zero, ComplexSphere.rot_one, norm_mul,
      Circle.norm_coe, one_mul]
  rw [h1, h2] at hd
  obtain ⟨hs, hda, hdb⟩ := isHeegaardDiagram_iff.1 hd
  refine isHeegaardDiagram_iff.2 ⟨hs, hda.of_range_eq ha fun i => ?_,
    hdb.of_range_eq hb fun i => ?_⟩
  · have : ∀ u, (e ∘ LensTorus.lower p q i) u = f (LensTorus.sphereTorusPoint (c * u) 1) :=
      fun u => (he _).trans (congrArg f (by rw [rot_sphereTorusPoint, one_mul]))
    rw [har, funext this]
    exact ((Equiv.mulLeft c).surjective.range_comp
      fun u => f (LensTorus.sphereTorusPoint u 1)).symm
  · have : ∀ u, (e ∘ LensTorus.upper p q i) u = f (LensTorus.sphereTorusPoint c u) :=
      fun u => (he _).trans (congrArg f (by rw [rot_sphereTorusPoint, one_mul, mul_one]))
    rw [hbr, funext this]

end FloerAnalysis.LensDiagram

end
