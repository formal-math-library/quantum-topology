import Canon.Lemmas.Links2.Proofs.WRT.ColouredTreeVector
import Canon.Lemmas.Links2.Proofs.WRT.GraphLikeElement

/-!
# Graph-like vectors of combs

The proofs give a vector `Canon.BHMVPlanar.graphVector` to every coloured comb, a lollipop tree with
its loops in a row.  It is the graph-like vector of the coloured tree of the bracketing
`((∘ ∘) ∘) ⋯ ∘`.  For genus two, where this is the only bracketing, the official graph-like elements
of every lollipop tree, `WRT.IsGraphLikeElement`, have these vectors, divided by the power of
`1 - A²` that their definition prescribes.

## Main results

* `Published2.Links.Lollipop.graphVector_eq_treeGraphVector`: combs are coloured trees.
* `Published2.Links.Lollipop.exists_transferVector_eq_graphVector`: the official graph-like elements
  of genus two.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Published2.Links.Lollipop

open Canon.BHMVPlanar (LollipopPath TreeColouring planarRegion transferVector graphVector
  lollipopVector treeGraphVector treeVector)

variable {m n : ℕ} {A : ℂˣ} {δ : ℂ}

/-- **Graph-like vectors of combs are those of coloured trees.**  For every coloured comb `x` of
`n + 1` loops the vector `graphVector` is the vector `treeGraphVector` of the coloured tree `y` of
the bracketing `((∘ ∘) ∘) ⋯ ∘` with the same colours. -/
theorem graphVector_eq_treeGraphVector (hm : 1 ≤ m)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
    (hδ0 : δ ≠ 0) {x : LollipopPath (2 * m - 1) m (n + 1)} {y : TreeColouring (row n) m (n + 1)}
    (h1 : y.1.1 = x.1.1) (h2 : y.1.2 = rowTree x.colours x.sticks n) :
    graphVector A hδ0 x = treeGraphVector A hδ0 y := by
  have hs (t : Fin (n + 1)) : y.1.2.leafColour t = x.1.2.1 t := by
    rw [h2, leafColour_rowTree _ _ _ _ (Nat.le_of_lt_succ t.isLt), LollipopPath.sticks,
      dif_pos t.isLt]
  have hh : y.halfLoops = x.halve.1.1 := funext fun t => Fin.ext (congrArg (· / 2) (hs t))
  have hv : lollipopVector A hδ0 x.halve = treeVector A hδ0 y.halfLoops y.1.2 := by
    rw [lollipopVector_eq_treeVector hm hA hδ hδ0, hh, h2]
    rfl
  rw [graphVector, treeGraphVector, hv]
  simp only [h1, hs]

/-- **Graph-like elements of genus two have the vectors of coloured combs.**  Let `G` be an official
lollipop tree of genus two without univalent vertices in the oriented surface `F`, let `p = 2 m + 1`
and let `A` be a primitive `2 p`-th root of unity.  There are an orientation preserving
diffeomorphism `ψ` of `F` onto the planar region with two holes and a bijection `E` of the official
small colourings with the coloured combs of the proofs, with the same colours of loops and sticks up
to the order `π`, such that for every small colouring `σ` the official graph-like element of `σ`,
carried to the standard handlebody by `ψ`, is the vector `graphVector` of the comb `E σ` divided by
`(1 - A²) ^ e`, where `e` is the exponent of the comb. -/
theorem exists_transferVector_eq_graphVector {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ}
    {G : Skein.StripGraph F nV nE} {loop : Fin 2 → Fin nE} (o : Manifold.Orientation (𝓡 2) F)
    (hG : WRT.IsLollipopTree G loop) (hc : ∀ v, (G.halfEdges v).card ≠ 1) (hm : 1 ≤ m)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
    (hδ0 : δ ≠ 0) :
    ∃ (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion 2)
      (hψ : Canon.IsOrientationPreserving o.toOther
        (Canon.Skein.Torus.planeManifoldOrientation.restrict (planarRegion 2)) ψ)
      (π : Fin 2 ≃ Fin 2)
      (E : WRT.lollipopColourings G loop (2 * m + 1) ≃ LollipopPath (2 * m - 1) m 2),
      (∀ σ, (∀ t, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t))) ∧
        ∀ t, ((E σ).1.2.1 t : ℕ) = WRT.stickColour G loop σ.1 (π t)) ∧
      ∀ (σ : WRT.lollipopColourings G loop (2 * m + 1))
        (y : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A),
        WRT.IsGraphLikeElement G loop o A σ.1 y →
          transferVector ψ o hψ A y =
            ((1 - (A : ℂ) ^ 2) ^ (E σ).exponent)⁻¹ • graphVector A hδ0 (E σ) := by
  obtain ⟨ψ, hψ, τ, π, E, hτ, hE, h⟩ :=
    exists_transferVector_eq_treeGraphVector o hG hc hm hA hδ hδ0
  obtain rfl := eq_row_of_size_eq_two hτ
  obtain ⟨P, hP⟩ := exists_lollipopPath_equiv m 1
  have hs (x : LollipopPath (2 * m - 1) m 2) (t : Fin 2) : (P x).1.2.leafColour t = x.1.2.1 t := by
    rw [(hP x).2, leafColour_rowTree _ _ _ _ (Nat.le_of_lt_succ t.isLt), LollipopPath.sticks,
      dif_pos t.isLt]
  refine ⟨ψ, hψ, π, E.trans P.symm, fun σ => ?_, fun σ y hy => ?_⟩ <;>
    obtain ⟨h1, h2⟩ := hP (P.symm (E σ)) <;> have h3 := hs (P.symm (E σ)) <;>
    rw [P.apply_symm_apply] at h1 h2 h3
  · exact ⟨fun t => (congrArg (fun f => (f t : ℕ)) h1).symm.trans ((hE σ).1 t),
      fun t => (h3 t).symm.trans ((hE σ).2 t)⟩
  · have he : (E σ).exponent = (P.symm (E σ)).exponent := by
      rw [TreeColouring.exponent, LollipopPath.exponent, LollipopPath.stickLevel]
      simp only [h1, h3]
    rw [h σ y hy, ← graphVector_eq_treeGraphVector hm hA hδ hδ0 h1 h2, he]
    rfl

end Published2.Links.Lollipop

end
