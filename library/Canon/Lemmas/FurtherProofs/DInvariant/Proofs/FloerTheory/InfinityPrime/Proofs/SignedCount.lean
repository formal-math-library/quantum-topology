import Canon.Lemmas.FloerAnalysis.Flavours.DataGenericPath
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Count

/-!
# The count from signed discs

At a regular path of a diagram of a rational homology sphere the integral coefficients are the
sums of the signs of the discs of index one.  So near the complex structure the signed counts of
the discs at generic paths of the data have, modulo every prime, the folded excess of the
manifold.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.holdsForGenericPath_coefficients_eq`: the
  coefficients.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_nhds_primeCount_data`: the number from
  the data.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.GradedTower FloerAnalysis.Degeneration

open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The coefficients between all generators are sums of signs of discs at generic paths. -/
theorem holdsForGenericPath_coefficients_eq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) (or : D.Orientations) :
    D.HoldsForGenericPath fun J => ∀ (x y : (univ : Set D.Generator)) n,
      integralCoefficients or J univ x y n = DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun a b (t : Disc D.lower D.upper J a b) =>
          CoherentOrientation.diskSign or (x := a) (y := b) J t.1.1 t.2.1)
        D.basepoint x.1 y.1 n := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  refine AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_isRegular D hd) fun J hJ => ?_
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hnn : ∀ (a b : D.Generator) (s : Disc D.lower D.upper J a b) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint s.1.1 n → 0 ≤ n := by
    rintro a b ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ.1 hu
      ((pointed D hd).w_notMem (0 : Fin 1)) hn
  rintro ⟨x, -⟩ ⟨y, -⟩ n
  obtain ⟨t, hx, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
  by_cases hy : y ∈ D.spinGenerators t
  · have hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators t) := by
      refine AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible
        ((RationalGrading.isAdmissibleFor hY D .plus t).2 fun h => ?_)
        (AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators t)))
      exact absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num)
    exact integralHomology_count_eq_weightCount or J hnn hz ((data D hd).finite_levelDisc
      (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 rfl (0 : Fin 1) hw hanti hx hy n)
  · have hE : IsEmpty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) (y : D.SymProduct)) :=
      ⟨fun φ => hy ((SpinClass.mem_spinGenerators_iff_joined D hx).2 ⟨φ⟩)⟩
    rw [integralCoefficients_eq_zero_of_isEmpty or J (x := ⟨x, trivial⟩) (y := ⟨y, trivial⟩) n hE]
    have : IsEmpty (DiscLevels.Counted (A := Disc D.lower D.upper J) (fun _ _ t : _ => t.1.1)
        D.basepoint x y n) := ⟨fun s => hE.false s.1.1.1⟩
    exact (finsum_of_isEmpty _).symm

/-- **The number from the data**: near the complex structure the signed discs at generic paths
have the folded excess of the manifold modulo every prime. -/
theorem exists_nhds_primeCount_data (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hn : ∃ n, HasPrimeCount o n) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (hd : 0 < D.genus + 1 - 1) (or : D.Orientations) :
    ∃ U ∈ 𝓝 (complexStructurePath D.SymProduct),
      (data D hd).HoldsForGenericPath fun J => J ∈ U → ∀ q : ℕ, q.Prime →
        (finrank (ZMod q) (LinearMap.ker (foldedDifferential fun (x y : D.Generator) k =>
            ((DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
              (fun a b (t : Disc D.lower D.upper J a b) =>
                CoherentOrientation.diskSign or (x := a) (y := b) J t.1.1 t.2.1)
              D.basepoint x y k : ℤ) : ZMod q))) : ℤ) =
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun (x y : D.Generator) k =>
            ((DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
              (fun a b (t : Disc D.lower D.upper J a b) =>
                CoherentOrientation.diskSign or (x := a) (y := b) J t.1.1 t.2.1)
              D.basepoint x y k : ℤ) : ZMod q))) +
            primeCount q { carrier := Y, orientation := o } := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨U, hU, hP⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram D hd
    (AnalyticDiagram.holdsForGenericPath_and (holdsForGenericPath_primeCount hn D hg or)
      (holdsForGenericPath_coefficients_eq hY D hg or))
  refine ⟨U, hU, ?_⟩
  obtain ⟨S, hS, hSd, hSP⟩ := hP
  refine ⟨S, hS, hSd, fun J hJ hJU q hq => ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hcount, heq⟩ := hSP J hJ hJU
  let E : (Σ _ : Unit, D.Generator) ≃ (univ : Set D.Generator) :=
    (Equiv.uniqueSigma (fun _ : Unit => D.Generator)).trans (Equiv.Set.univ D.Generator).symm
  obtain ⟨hk, hr⟩ := LargeSurgery.finrank_folded_sigma (K := ZMod q)
    (c := fun (x y : (univ : Set D.Generator)) k =>
      (integralCoefficients or J.1 univ x y k : ZMod q))
    (cc := fun (_ : Unit) (x y : D.Generator) k =>
      ((DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun a b (t : Disc D.lower D.upper J.1 a b) =>
          CoherentOrientation.diskSign or (x := a) (y := b) J.1 t.1.1 t.2.1)
        D.basepoint x y k : ℤ) : ZMod q))
    E (fun _ x y k => congrArg Int.cast (heq _ _ k))
    fun i j _ _ _ hne => absurd (Subsingleton.elim i j) hne
  have h := hcount q hq
  rw [hk, hr, Fintype.sum_unique, Fintype.sum_unique] at h
  exact h

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
