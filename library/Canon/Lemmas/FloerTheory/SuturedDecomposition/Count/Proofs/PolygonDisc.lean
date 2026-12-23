/-
The holomorphic disc of a polygon lies over its closed polygon.
-/
import Canon.Lemmas.FloerApplications.Based.NICE.CellsNiceDomain
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CountAtProduct
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# The disc of a polygon

An empty bigon or square of a based diagram has a holomorphic disc at the complex structure.  Its
tuples consist of points of the closed polygon and of the common points of the two generators, so
they lie in the closure of the part of the domain off the curves and among the points of the
first generator.

## Main results

* `FarFloer.Sutured.exists_polygonDisc_points`: the disc with this support.
-/

open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.NICE
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

/-- The closed disc of a chart is in the closure of where a function that is one on the open disc
off a dense open set is not zero. -/
theorem image_closedBall_subset_closure {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (B : DiscChart S) {O : Set S} (hd : Dense O) {f : S → ℤ}
    (hf : ∀ q ∈ O, q ∈ B.param '' ball 0 1 → f q = 1) :
    B.param '' closedBall 0 1 ⊆ closure {q | q ∈ O ∧ f q ≠ 0} := by
  have hball : B.param '' ball 0 1 ⊆ closure {q | q ∈ O ∧ f q ≠ 0} :=
    (hd.open_subset_closure_inter B.isOpen_image).trans
      (closure_mono fun q hq => ⟨hq.2, by simp [hf q hq.2 hq.1]⟩)
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact (image_closure_subset_closure_image B.continuous_param).trans
    (closure_minimal hball isClosed_closure)

variable {P : Based.BasedDiagram}

/-- **The disc of a polygon**: it lies over the closed polygon and the fixed points. -/
theorem exists_polygonDisc_points {x y : P.Generator} {f : P.Surface → ℤ}
    (h : IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 2 x.1 y.1 f) :
    ∃ (ψ : WhitneyClass (torus (range ∘ P.lower)) (torus (range ∘ P.upper)) x.1 y.1)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.Surface P.d)),
      IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ f ∧
      u ∈ moduliSpace 𝓘(ℝ, Fin P.d → ℂ)
        (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
        (torus (range ∘ P.lower)) (torus (range ∘ P.upper)) x.1 y.1 ψ ∧
      ∀ z, ∀ p ∈ points (u z),
        p ∈ closure {q | q ∈ offCurves (range ∘ P.lower) (range ∘ P.upper) ∧ f q ≠ 0} ∨
          p ∈ points x.1 := by
  have hc := isClosed_circles (Based.Cells.cellPair P)
  have hd := pairwise_disjoint_circles (Based.Cells.cellPair P)
  have hdense := (Based.Cells.cellPair P).dense_off
  rcases h with h | h
  · obtain ⟨M, h₁, h₀⟩ := (Based.Cells.cellPair P).exists_bigonModel_of_isEmptyPolygon h x.2 y.2
    obtain ⟨u, hW, hu, hdom, -, g, hg, hpts⟩ := exists_singleton_bigon M (hc false) (hc true)
      (hd false) (hd true) hdense h₁ h₀
    refine ⟨_, u, hdom, ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hW, rfl, hu⟩,
      fun z p hp => ?_⟩
    rw [hpts, Multiset.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl (image_closedBall_subset_closure M.chart hdense h₁
        (mem_image_of_mem _ (mem_closedBall_zero_iff.2
          (hg.norm_le M.lt M.lt' (mem_closedBall_zero_iff.1 z.2)))))
    · exact Or.inr (M.points_eq ▸ Multiset.mem_cons_of_mem hp)
  · obtain ⟨M, h₁, h₀⟩ := (Based.Cells.cellPair P).exists_squareModel_of_isEmptyPolygon h x.2 y.2
    obtain ⟨u, hW, hu, hdom, -, s, q, hsq, hpts⟩ := exists_singleton_square M (hc false)
      (hc true) (hd false) (hd true) hdense h₁ h₀
    refine ⟨_, u, hdom, ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hW, rfl, hu⟩,
      fun z p hp => ?_⟩
    obtain ⟨ζ, η, hζ, hη, hs, hq, -⟩ := M.corners.exists_add_mul_eq
      (hsq.isDiscMap.norm_le M.corners.prod_lt.1 M.corners.prod_lt.2
        (mem_closedBall_zero_iff.1 z.2))
    rw [hpts z ζ η (hs.trans (hsq.sum_eq z z.2).symm) hq, Multiset.mem_cons, Multiset.mem_cons]
      at hp
    rcases hp with rfl | rfl | hp
    · exact Or.inl (image_closedBall_subset_closure M.chart hdense h₁
        (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hζ)))
    · exact Or.inl (image_closedBall_subset_closure M.chart hdense h₁
        (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hη)))
    · exact Or.inr (M.points_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hp))

end FarFloer.Sutured

end
