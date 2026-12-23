/-
Data, paths regular both ways and the split path at the complex structure.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.RegularPaths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData

/-!
# Paths at which unit cycles are read

Paths regular in both readings are generic; marks in every region carry data of a based diagram;
the complex structure is a scaled split path over the complex structure.

## Main results

* `FloerTheory.BorderedUniqueness.exists_data_marked`: data with given marks.
* `FloerTheory.BorderedUniqueness.isScaledSplit_complexStructurePath`: the split path.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis FarFloer.Based SymmetricProductSpace

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **Data with given marks.** -/
theorem exists_data_marked (D : BasedDiagram) {M : Set D.Surface} (hM : M.Finite)
    (hoff : M ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hw : ∀ m, D.w m ∈ M)
    (hmeet : MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) M) :
    ∃ A : AnalyticData D, A.marked = M := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := D.Surface)
  obtain ⟨V, hJ, hV⟩ := exists_isNearlySymmetric_disjoint_closure (a := range ∘ D.lower)
    (b := range ∘ D.upper) (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2)
    D.lower_disjoint D.upper_disjoint hM (disjoint_left.2 fun p hp hp' => by
      have h := hoff hp
      rw [iUnion_union_distrib] at hp'
      exact h hp') g hg
  exact ⟨⟨⟨M, V, g, hJ.elim fun _ h => h.1, hmeet⟩, hV, hw⟩, rfl⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {dL dR : ℕ}

/-- **The complex structure is a scaled split path** over the complex structure, for every open
set `N` with the left tuples that have a repeated point or a point outside the interior of `C`. -/
theorem isScaledSplit_complexStructurePath [T2Space S] [CompactSpace S] {U W C K : Set S}
    (hU : IsOpen U) (hW : IsOpen W) (hd : Disjoint U W) (hCU : C ⊆ U) (hKW : K ⊆ W)
    {N : Set (SymmetricProductSpace S dL)} (hN : IsOpen N)
    (hCN : {x : SymmetricProductSpace S dL |
      x ∈ SymmetricProductSpace.mk '' {p : Fin dL → S | ¬ Function.Injective p} ∨
        ∃ p ∈ points x, p ∈ (∅ : Set S) ∨ p ∉ interior C} ⊆ N) :
    IsScaledSplit C K (complexStructurePath (SymmetricProductSpace S dR)) N
      (complexStructurePath (SymmetricProductSpace S (dL + dR))) := by
  have : CompactSpace (SymmetricProductSpace S dL) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨χ, h0, h1, hI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (I := 𝓘(ℝ, Fin dL → ℂ)) (n := ⊤) (isClosed_setOf_switch isClosed_empty _ isOpen_interior)
    hN.isClosed_compl (disjoint_compl_right.mono_left hCN)
  refine ⟨χ, χ.contMDiff, hI, fun x ⟨p, hp, hpC⟩ => h0.self_of_nhdsSet x (Or.inr ⟨p, hp,
    Or.inr fun h => hpC (interior_subset h)⟩), fun x hx => h1.self_of_nhdsSet x hx, fun s _ =>
    ⟨fun q hq v τ => ?_, fun _ _ _ => rfl⟩⟩
  rw [show Scaling.modelMap (complexStructurePath (SymmetricProductSpace S dR) s q.2) =
    Scaling.mulI (Fin dR → ℂ) from rfl, Scaling.scaleToI_mulI]
  exact (appendDeriv_smul_I hU hW hd
    ((Stab.mem_blockChart_source hU hW hd).2
      ⟨fun x hx => hCU (hq.1 x hx), fun x hx => hKW (hq.2 x hx)⟩) v τ).symm

end FloerTheory.BorderedUniqueness

end
