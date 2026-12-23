/-
The element with coloured points, on a graph without points.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.Closed
import Canon.Lemmas.FurtherTheory.GraphLike.FlatBands
import Canon.Lemmas.FurtherTheory.GraphPoints.Basic

/-!
# The element with coloured points, on a graph without points

For a banded graph without univalent vertices the relative skein module of its neighbourhood maps
to the skein algebra of the surface by forgetting the neighbourhood, and the map carries the
element with coloured points, none in number, to the element of the coloured graph: flat bands
are isotopic to the bands standing over their cores.

## Main results

* `FurtherTheory.isColouredSkein_of_isColouredRelSkein`.
* `FurtherTheory.exists_absolute_isColouredSkein`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheory

open Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : StripGraph F nV nE}
  {o : Manifold.Orientation (𝓡 2) F} {A : ℂˣ}

/-- A flat framing of a system of curves is isotopic to the vertical bands over it. -/
theorem exists_upright_of_isRelFramingOf {N : Set (F × ℝ)} {ξ : Fin 0 → ℝ → F × ℝ}
    {Z : Set (F × ℝ)} {C : Set F} {h : ℝ} (hZ : Z ⊆ univ ×ˢ {h})
    (hZC : IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ Z (C ×ˢ {h})) :
    ∃ K V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (K : Set (F × ℝ)) = Z ∧
      (V : Set (F × ℝ)) = C ×ˢ Icc (-1) 1 ∧ K.IsotopicB V := by
  obtain ⟨-, n, m, b, a, hp, rfl, hC⟩ := hZC
  have := isEmpty_rectangles hp
  have hflat : ∀ i s t, |t| ≤ 1 → (b i (s, t)).2 = h := fun i s t ht =>
    (hZ (Or.inl ⟨i, s, t, ht, rfl⟩)).2
  let K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨bandSet b, n, b, hp.1, rfl⟩
  obtain ⟨V, hV, hiso⟩ := exists_isotopic_upright K hp.1 rfl hflat
  refine ⟨K, V, (union_arcSet_eq hp).symm, ?_, hiso⟩
  rw [hV]
  congr 1
  ext x
  have hx : x ∈ C ↔ (x, h) ∈ C ×ˢ {h} := by simp
  rw [hx, hC]
  refine ⟨fun ⟨i, s, he⟩ => Or.inl ⟨i, s, Prod.ext he (hflat i s 0 (by simp))⟩, ?_⟩
  rintro (⟨i, s, he⟩ | ⟨j, -⟩)
  · exact ⟨i, s, congrArg Prod.fst he⟩
  · exact isEmptyElim j

/-- The map sends the class of every relative link to the class of that framed link. -/
def IsAbsolute {ξ : Fin 0 → ℝ → F × ℝ}
    (Φ : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A →ₗ[ℂ]
      SkeinAlgebra o ℂ A) : Prop :=
  ∀ (L : Set (F × ℝ)) (L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
    IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L →
      (L' : Set (F × ℝ)) = L →
        Φ (RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A L) =
          SkeinModule.mk (thickenedOrientation o) ℂ A L'

variable {ξ : Fin 0 → ℝ → F × ℝ}
  {Φ : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A →ₗ[ℂ]
    SkeinAlgebra o ℂ A}

/-- Without univalent vertices the relative skein of a coloured graph becomes its skein. -/
theorem isColouredSkein_of_isColouredRelSkein (hv : ∀ v, (G.halfEdges v).card ≠ 1)
    (hΦ : IsAbsolute Φ) {colour : Fin nE → ℕ}
    {y : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hy : G.IsColouredRelSkein o A colour ξ y) : G.IsColouredSkein o A colour (Φ y) := by
  obtain ⟨-, L, hL, rfl⟩ := hy
  choose hflat C hC hLC using hL
  choose K V hK hV hiso using fun D => exists_upright_of_isRelFramingOf (hflat D) (hLC D)
  refine ⟨V, fun D => ⟨C D, (GraphPoints.isTangleState_iff_isState hv _ _ _).1 (hC D), hV D⟩, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_smul, hΦ _ (K D) (hLC D).1 (hK D), SkeinModule.mk_eq_of_isotopic _ _ _ (hiso D)]

/-- The map to absolute skeins exists and carries the elements to the element of the coloured
graph. -/
theorem exists_absolute_isColouredSkein (hv : ∀ v, (G.halfEdges v).card ≠ 1)
    (colour : Fin nE → ℕ) (ξ : Fin 0 → ℝ → F × ℝ) :
    ∃ Φ : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A →ₗ[ℂ]
        SkeinAlgebra o ℂ A,
      IsAbsolute Φ ∧ ∀ y, G.IsColouredRelSkein o A colour ξ y →
        G.IsColouredSkein o A colour (Φ y) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_absolute (thickenedOrientation o)
    (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A
  exact ⟨Φ, hΦ, fun y hy => isColouredSkein_of_isColouredRelSkein hv hΦ hy⟩

end FurtherTheory

end
