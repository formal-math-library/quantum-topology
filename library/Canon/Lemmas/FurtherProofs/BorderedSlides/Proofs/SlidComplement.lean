/-
The complement of the β-circles after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidStage

/-!
# The complement after a slide

When the surface is connected off the β-circles of a system, it stays so after a slide of one of
them.

## Main results

* `FurtherProofs.BorderedSlides.isPreconnected_compl_slidSystem`: it stays connected.
-/

open scoped Manifold ContDiff Topology
open Set Function BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] cappedFrame

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {m n : ℕ} {X : CurveSystem (Capped C H) m n}
  {o : Canon.ManifoldOrientation (𝓡 2) (Capped C H)}

/-- **Off the β-circles the surface stays connected** when one of them is slid. -/
theorem isPreconnected_compl_slidSystem (site : X.SlideSite o) (hT : X.IsTransverse o)
    (hd : Pairwise (Disjoint on X.beta)) (hB : ∀ i, IsCompact (X.beta i))
    (hc : IsPreconnected (X.betaUnion)ᶜ) {q : Capped C H}
    (hq : q ∉ site.map '' bridgeDomain site.width) (hq' : q ∉ X.betaUnion) :
    IsPreconnected (site.slidSystem.betaUnion)ᶜ := by
  -- the same system with one base point
  let Y : CurveSystem (Capped C H) m 1 := ⟨X.alpha, X.beta, fun _ => q⟩
  let site' : Y.SlideSite o := { site with base_notMem := fun _ => hq }
  obtain ⟨δ, hδ, hδ', L, Φ, -, hL, -, hΦ, -⟩ :=
    Sutured.Nice.exists_parallelPush (F := cappedFrame C H) site' hT hd
  have hpar : (site'.parallelSystem δ).betaUnion = Φ.map 1 '' X.betaUnion := by
    simp only [betaUnion, image_iUnion]
    exact iUnion_congr fun i => (hΦ i).symm
  have hfix : Φ.map 1 q = q := Φ.map_eq_self 1 _ fun h => hq (hL h)
  have hcompl : ((site'.parallelSystem δ).betaUnion)ᶜ = Φ.map 1 '' (X.betaUnion)ᶜ :=
    (congrArg compl hpar).trans (image_compl_eq (Φ.map 1).bijective).symm
  have hq₁ : q ∈ ((site'.parallelSystem δ).betaUnion)ᶜ := hcompl.symm.subset ⟨q, hq', hfix⟩
  have hconn : IsPreconnected ((site'.parallelSystem δ).betaUnion)ᶜ :=
    hcompl ▸ hc.image _ (Φ.map 1).continuous.continuousOn
  have huniq := site'.existsUnique_base_slidSystem hd hB hδ hδ' (fun _ => hq₁) fun z hz =>
    ⟨0, hconn.subset_connectedComponentIn hz Subset.rfl hq₁, fun l _ => Subsingleton.elim l 0⟩
  refine isPreconnected_of_forall q fun z hz => ?_
  obtain ⟨_, hl, -⟩ := huniq z hz
  exact ⟨_, connectedComponentIn_subset _ _, hl, mem_connectedComponentIn hz,
    isPreconnected_connectedComponentIn⟩

end FurtherProofs.BorderedSlides

end
