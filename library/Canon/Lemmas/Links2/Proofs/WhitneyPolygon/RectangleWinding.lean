import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.Rectangle
import Canon.Published2.WhitneyPolygon.Index

/-!
# The winding of a class of rectangles is its multiplicity

The proofs attach to a class of rectangles in a symmetric product the number of times that a
representative winds about the divisor of a point `p` of the surface.  The official multiplicity of
a class of Whitney polygons is the intersection number of a transverse representative with that
divisor.  For a point off the curves the two numbers agree.

## Main results

* `hasRectangleWinding_iff_isPolygonMultiplicity`: the winding is the official multiplicity.
-/

open Metric Set FloerAnalysis HeegaardFloer Published2

namespace Published2.Links.WhitneyPolygon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Set S} {p : S} {x y z v : SymmetricProductSpace S d}

/-- A class of rectangles between four tori in a symmetric product winds `N` times about the divisor
of a point `p` off the curves exactly when the class, as an official class of Whitney polygons with
four sides, has the multiplicity `N` at `p`. -/
theorem hasRectangleWinding_iff_isPolygonMultiplicity (hpa : ∀ i, p ∉ a i) (hpb : ∀ i, p ∉ b i)
    (hpc : ∀ i, p ∉ c i) (hpe : ∀ i, p ∉ e i)
    (R : RectangleClass (torus a) (torus b) (torus c) (torus e) x y z v) (N : ℤ) :
    HasRectangleWinding p R N ↔ IsPolygonMultiplicity p
      (rectangleClassEquiv (torus a) (torus b) (torus c) (torus e) x y z v R) N := by
  have key {n : ℤ} (h : IsPolygonMultiplicity p
      (rectangleClassEquiv (torus a) (torus b) (torus c) (torus e) x y z v R) n) :
      HasRectangleWinding p R n := by
    obtain ⟨u, hu, he, hn⟩ := h
    refine ⟨u, (boundaryIn_rectangleBoundary_iff _ _ _ u).2 hu,
      (rectangleClassEquiv (torus a) (torus b) (torus c) (torus e) x y z v).injective he,
      hasDiscWinding_of_hasMultiplicity SymmetricProductSpace.isQuotientMap_mk
        SymmetricProductSpace.mk_eq_mk_iff hn⟩
  refine ⟨fun h => ?_, key⟩
  obtain ⟨n, hn⟩ : ∃ n, IsPolygonMultiplicity p
      (rectangleClassEquiv (torus a) (torus b) (torus c) (torus e) x y z v R) n := by
    induction R using Quot.ind with
    | mk u =>
      obtain ⟨u, hu⟩ := u
      have hoff (ζ : closedBall (0 : ℂ) 1) (hζ : ‖(ζ : ℂ)‖ = 1) :
          p ∉ SymmetricProductSpace.points (u ζ) := by
        obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := hu ζ hζ
        rcases le_total 0 (ζ : ℂ).re with hr | hr
        · exact notMem_points_of_mem_torus hpa (h5 hr)
        · rcases le_total (ζ : ℂ).im (-1 / 2) with hl | hl
          · exact notMem_points_of_mem_torus hpb (h6 hr hl)
          · rcases le_total (ζ : ℂ).im (1 / 2) with hm | hm
            · exact notMem_points_of_mem_torus hpc (h7 hr hl hm)
            · exact notMem_points_of_mem_torus hpe (h8 hr hm)
      obtain ⟨w, ⟨H⟩, n, hn⟩ := CLS.exists_homotopicRel_hasMultiplicity u hoff
      have hW (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
          (hf : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → f ζ = u ζ) :=
        (boundaryIn_rectangleBoundary_iff (l := -1 / 2) (m := 1 / 2) (by norm_num) (by norm_num)
          (by norm_num) f).1 fun ζ hζ => by
            rw [hf ζ hζ]
            exact hu ζ hζ
      exact ⟨n, w, hW w fun ζ hζ => (H.fst_eq_snd hζ).symm, (Quot.sound
        ⟨{ toHomotopy := H.toHomotopy
           prop' := fun t => hW _ fun ζ hζ => H.eq_fst t hζ }⟩).symm, hn⟩
  rwa [(existsUnique_hasRectangleWinding hpa hpb hpc hpe R).unique h (key hn)]

end Published2.Links.WhitneyPolygon
