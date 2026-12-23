/-
The marked region of a product cobordism of webs.
-/
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion
import Canon.Lemmas.FurtherProofs.Webs.ProductCobordism

/-!
# The marked region of a product cobordism

In the product of the line with the data of a web the lines lie in strata.  So the strata of all
points have ends.

## Main result

* `InstantonWeb.FloerData.isMarkedRegion_product`: the whole product is a marked region.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis.WebProductCylinder FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.FloerData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {S U w : Set M} {a : FloerData (𝓡 3) S U w}
  {l r : CollarPerturbation a.atlas U w}

/-- **The product cobordism** reaches its ends everywhere. -/
theorem isMarkedRegion_product : (a.product l r).IsMarkedRegion univ where
  isClosed := isClosed_univ
  mem_of_lt _ := mem_univ _
  subset := subset_univ _
  exists_motion t := by
    refine ⟨fun q => (q.2.1 + q.1 * (t - q.2.1), q.2.2), by fun_prop, fun q hq => ?_, fun p _ => ?_⟩
    · simpa using hq.2
    · simp
  exists_lt {p V} t _ hV hp := by
    have : Nonempty M := ⟨p.2⟩
    have h := (productEnd a.metric none).isPiece isOpen_univ
    have hV' : IsClopenOnStrata (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (h.map ⁻¹' V) :=
      hV.preimage fun x => by
        obtain ⟨-, -, e, -, -, he, -⟩ := h.exists_isLift (mem_univ x.1) x.2
        exact ⟨e, he⟩
    exact ⟨(|t| + 1, p.2), (hV'.mem_iff p.2 p.1 (|t| + 1)).1 hp,
      ((le_abs_self t).trans_lt (lt_add_one _)).trans_le (le_abs_self _)⟩

end InstantonWeb.FloerData
