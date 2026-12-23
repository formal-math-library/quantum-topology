import Canon.Lemmas.FloerAnalysis.SURG.Plus.Algebra
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.PlusBound
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BDC.Proofs.CodeHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.TotalHat
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.UnknotCharacterisation.Proofs.LensLSpace

/-!
# The hat rank of a lens space on every diagram

The hat homology does not depend on the diagram and on the standard diagram of `L(p, q)` it has
dimension `p`.  So at generic paths the part of multiplicity zero of the counts of any admissible
diagram with analytic data has homology of dimension at most `p`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.holdsForGenericPath_finrank_hat_lensSpace`: the
  bound. -/

open scoped Manifold ContDiff

open Set Module HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.Surgery.Plus

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

/-- The kernel of an endomorphism is at most as large as its homology and its range together. -/
theorem finrank_ker_le_differentialHomology {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (δ : V →ₗ[ZMod 2] V) :
    finrank (ZMod 2) (LinearMap.ker δ) ≤
      finrank (ZMod 2) (differentialHomology δ) + finrank (ZMod 2) (LinearMap.range δ) := by
  rw [← Submodule.finrank_quotient_add_finrank
    ((LinearMap.range δ).comap (LinearMap.ker δ).subtype)]
  refine Nat.add_le_add le_rfl ?_
  exact LinearMap.finrank_le_finrank_of_injective
    (f := ((LinearMap.ker δ).subtype.comp
      ((LinearMap.range δ).comap (LinearMap.ker δ).subtype).subtype).codRestrict
        (LinearMap.range δ) fun z => z.2)
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.range δ => (z : V)) h))

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [CompactSpace M] [ConnectedSpace M] in
/-- The hat differential of a diagram is the part of multiplicity zero of its counts. -/
theorem hatDifferential_eq_hatMap (D : AnalyticDiagram o) (J : D.StructurePath) :
    (Finsupp.linearCombination (ZMod 2) fun x : D.Generator =>
      ∑ᶠ y : D.Generator, Finsupp.single y
        (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J
          (x : D.SymProduct) (y : D.SymProduct) fun φ =>
          (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
            φ μ → μ = 1) ∧
            ∀ p ∈ range (fun _ : Fin 1 => D.basepoint), ∀ n,
              HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ n
                ↔ n = 0)) =
      hatMap (NegativeDefinite.totalCount D J) := by
  classical
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have := Fintype.ofFinite D.Generator
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
    one_smul]
  rw [hatMap_single (a := NegativeDefinite.totalCount D J) (fun x y n hn => if_pos hn) x y,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, Finset.sum_eq_single y (fun z _ hz => by
      rw [Finsupp.single_apply, if_neg hz]) (fun h => absurd (Finset.mem_univ y) h),
    Finsupp.single_eq_same]
  simp only [NegativeDefinite.totalCount, levelCount, lt_self_iff_false, if_false]
  exact HatDifferential.diskCount_congr fun φ _ => by simp

/-- **The hat rank of a lens space** at generic paths of any admissible diagram. -/
theorem holdsForGenericPath_finrank_hat_lensSpace {p : ℕ} (hp : 0 < p) {q : ℤ}
    (hq : IsCoprime (p : ℤ) q) (e : Manifold3.LensSpace p q ≃ₜ M)
    (hM : Manifold3.firstHomologyOrder M = p) (D : AnalyticDiagram o) (hD : D.IsAdmissible) :
    D.HoldsForGenericPath fun J =>
      finrank (ZMod 2) (LinearMap.ker (hatMap (NegativeDefinite.totalCount D J))) ≤
        p + finrank (ZMod 2) (LinearMap.range (hatMap (NegativeDefinite.totalCount D J))) := by
  obtain ⟨-, V, _, _, hV, hrank⟩ := Knot.isLSpace_lensSpace_of_homeomorph hp hq e
  obtain ⟨W, _, _, hW⟩ := INV.exists_isHomologyOfDiagrams (o := o) BDC.moveInputs
    (BDC.areJoinedByAdmissibleMoves M o)
  obtain ⟨eW⟩ := BDC.nonempty_linearEquiv_of_isHomologyOfDiagrams BDC.moveInputs
    BDC.countsPolygons_of_nice (fun _ hd => CodeCells.indexOneDomainsArePolygons hd) o hV hW
  obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ :=
    FlavourLevels.holdsForGenericPath_totalHat BDC.moveInputs (V := W) hW D hD
  refine ⟨U, hUo, hU, G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨f⟩ := hGP J hJ
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hfr : finrank (ZMod 2) (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => D.basepoint) J.1) = p := by
    rw [(f.trans eW.symm).finrank_eq, hrank, hM]
  have hd : hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
      J.1 = differentialHomology (hatMap (NegativeDefinite.totalCount D J.1)) :=
    congrArg differentialHomology (hatDifferential_eq_hatMap D J.1)
  have := finrank_ker_le_differentialHomology (hatMap (NegativeDefinite.totalCount D J.1))
  rw [← hd, hfr] at this
  exact this

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
