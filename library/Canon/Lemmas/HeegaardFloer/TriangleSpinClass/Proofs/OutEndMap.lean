/-
The lower handlebody at the outgoing end of the trace of a framed link.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.LinkTriple

/-!
# The outgoing end near the lower handlebody

Off the handles the outgoing end of the trace of a framed link is the top of the cylinder, read by a
smooth map that keeps orientations.

## Main result

* `FloerTheory.CobordismDegree.IsLinkBordism.exists_endMap`: the map.
-/

open Set Metric Filter Topology Function
open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass
open FloerTheory.NegativeDefinite.TraceSquare (Plane)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree.IsLinkBordism

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {n : ℕ}
  {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin n → Plane × Plane → W.carrier}

/-- **The identification of the ends off the tubes.**  An open part of the outgoing end is carried
to the incoming one, keeping orientations, so that the two are one in the top of the cylinder; it
contains all points that lie there over a point off the tubes. -/
theorem exists_endMap (hS : IsLinkBordism S W c h) :
    ∃ (i : N.carrier → M.carrier) (U : Set N.carrier), IsOpen U ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ i U ∧
      (∀ y ∈ U, N.orientation.PreservesAt M.orientation i y) ∧
      (∀ y ∈ U, W.outEnd y = c (i y, 1)) ∧
      ∀ y x, (∀ a, x ∉ range (S a).toFun) → W.outEnd y = c (x, 1) → y ∈ U ∧ i y = x := by
  obtain ⟨g, i, U, -, -, hU, his, hio, -, -, hsurj, hout, -⟩ := hS.exists_beltCharts
  have hcl : IsClosed (⋃ a, range (S a).toFun) := isClosed_iUnion_of_finite fun a => by
    obtain ⟨F, hF, hFS, -⟩ := (S a).exists_extension'
    refine (isCompact_range ?_).isClosed
    exact (hF.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      continuous_snd))).congr hFS
  refine ⟨i, U ∩ i ⁻¹' (⋃ a, range (S a).toFun)ᶜ,
    his.continuousOn.isOpen_inter_preimage hU hcl.isOpen_compl, his.mono inter_subset_left,
    fun y hy => hio y hy.1, fun y hy => hout y hy.1 fun a ha => hy.2 (mem_iUnion.2 ⟨a, ha⟩),
    fun y x hx hy => ?_⟩
  obtain ⟨y', hy', rfl⟩ := hsurj x fun a ⟨u, hu⟩ => hx a ⟨_, hu⟩
  obtain rfl : y = y' :=
    W.isClosedEmbedding_outCollar_zero.injective (hy.trans (hout y' hy' hx).symm)
  exact ⟨⟨hy', fun hn => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hn
    exact hx a ha⟩, rfl⟩

end FloerTheory.CobordismDegree.IsLinkBordism

end
