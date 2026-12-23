/-
Split paths of data of glued diagrams.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData

/-!
# Split paths of glued diagrams

For marks that are those of some data of the glued diagram and of the capped pieces, and a right
path that is good for these, there is a split path with switch in any given open set about the
left tuples where it has to switch, and it is a path of data with these marks.  So the condition
of a unit cycle at such marks is never empty.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isScaledSplit_gluedBased`: split paths of data exist.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing FarFloer.Based
open FloerTheory.BorderedUniqueness.Cap SymmetricProductSpace

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- **Split paths exist.**  For marks `M` of some data of the glued diagram and of the capped
pieces, a good right path and an open set with the switch set there are data with marks `M` and a
path of them that is split over the right path with switch in the set. -/
theorem exists_isScaledSplit_gluedBased {M : Set (GluedSurface L H)}
    (A : AnalyticData (gluedBased L H)) (hA : A.marked = M)
    {D₁ : (i : Fin 2) → AnalyticData (cappedBased L H i)} (hD₁ : (D₁ 0).marked = M)
    {J₁ : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hJ : IsGoodRight L H D₁ J₁)
    {U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)} (hU : IsOpen U)
    (hMU : switchSet L H M ⊆ U) :
    ∃ (D : AnalyticData (gluedBased L H))
      (P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)),
      D.marked = M ∧ D.IsPath P ∧
        IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J₁ U P := by
  have hsp := isSplitPiece_cappedBased L H 0
  obtain ⟨U₀, W₀, hU₀, hW₀, hCU, hKW, hd⟩ :=
    SeparatedNhds.of_isCompact_isCompact hsp.isCompact_left hsp.isCompact
      (hsp.disjoint.symm.mono_right fun x hx => show x ∈ rightPart L H from hsp.subset_source hx)
  -- the metric of the capped data
  obtain ⟨-, -, hVo, hVd, hVB, -, hg⟩ := (D₁ 0).isData
  obtain ⟨hBf, hBoff, hAo, hAd, hAB, hAT, -⟩ := A.isData
  let A' : AnalyticData ((gluedBased L H).recount (n := L.genus + H.genus) rfl) :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := (D₁ 0).metric
      isData := ⟨hBf, hBoff, hAo, hAd, hAB, hAT, hg⟩
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := A.disjoint_closure
      w_mem := A.w_mem }
  obtain ⟨D, P, hm, -, -, hP, hs⟩ := exists_isScaledSplit_isPath (D := gluedBased L H) rfl A' hU₀
    hW₀ hd hsp.isCompact_left hCU hsp.isCompact hKW hVo hVd
    (fun y _ ⟨a, ha, hm⟩ => by
      obtain ⟨r, rfl⟩ := mk_surjective y
      obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
      exact hVB ⟨r, ⟨k, hD₁ ▸ (hA ▸ hm : r k ∈ M)⟩, rfl⟩)
    (hJ.2 0).1 hJ.1 hU
    (fun x ⟨p, hp, hpx⟩ => hMU (Or.inr fun hn => hp (by
      rw [← hpx, points_mk, Multiset.coe_nodup, List.nodup_ofFn] at hn
      exact hn)))
    fun x ⟨a, ha, hm⟩ => hMU (Or.inl ⟨a, ha, hm.imp (fun h => hA ▸ h) id⟩)
  exact ⟨D, P, hm.trans hA, hP, hs⟩

end FloerTheory.BorderedUniqueness

end
