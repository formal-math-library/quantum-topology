/-
A strip that is cut out transversally has one index.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# The index of a strip

## Main results

* `EmbeddedKahler.IsCutOutWithIndex.index_eq`: the index of a strip that is cut out is determined.
* `EmbeddedKahler.rigidStrips_eq_empty`: without strips of index one there are no rigid strips.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

namespace EmbeddedKahler

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The index of a disc that is cut out** is determined. -/
theorem IsCutOutWithIndex.index_eq {φ : WhitneyClass Tα Tβ x y}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {k l : ℕ} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : IsCutOutWithIndex J φ u k) (h' : IsCutOutWithIndex J φ u l) : k = l := by
  obtain ⟨r, b, hr, hm, hl, hb0, rfl, hb⟩ := h
  obtain ⟨r', b', hr', hm', hl', hb0', rfl, hb'⟩ := h'
  have h1 := isFraming_transport (isSmoothlyOver_of_isOver hr) (isSmoothlyOver_of_isOver hr')
    (c := 0) (fun p hp => by simpa using (hm' p hp).trans (hm p hp).symm) hJ hl hl' hb
  have h2 := SingularInstanton.Border.IsFraming.index_eq (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) (isLinearMap_operator r' J) h1 hb'
  have h3 : b.n + b'.m = b'.n + b.m := h2
  omega

/-- Where every disc is cut out with another index than one there are no rigid strips. -/
theorem rigidStrips_eq_empty (h : ∀ φ : WhitneyClass Tα Tβ x y,
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ, ∃ n ≠ 1, IsCutOutWithIndex J φ u n) :
    rigidStrips J Tα Tβ x y = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨φ, hO, u, huO, hu⟩ => by
    obtain ⟨-, hm⟩ := GLUB.eq_setOf_isTranslate hO huO
    obtain ⟨n, hn, h'⟩ := h φ u hm
    exact hn (h'.index_eq hm.1 hu)

end EmbeddedKahler
