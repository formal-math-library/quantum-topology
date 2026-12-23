import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Count

/-!
# One tower modulo a prime in each structure

Each structure of a rational homology sphere has an odd number of generators, so at least one
tower modulo each prime.  There are as many structures as elements of the first homology, so this
bounds the number of towers below, and when the bound is attained each structure has exactly one.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.firstHomologyOrder_le_primeCount`: the lower
  bound.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.holdsForGenericPath_finrank_eq_one`: one tower
  in each structure.
-/

open scoped Manifold ContDiff Polynomial

open Set Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open _root_.FloerTheory

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **At least one tower in a structure**: its generators are odd in number. -/
theorem one_le_classDimension (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) (or : D.Orientations) {m : ℕ → ℤ}
    (hm : D.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime →
      (finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y k =>
          (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q))) : ℤ) =
        finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y k =>
          (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q))) + m q)
    {q : ℕ} (hq : q.Prime) : 1 ≤ m q := by
  have : Fact q.Prime := ⟨hq⟩
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨J, hJm, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hm
      (CorrectionTerm.holdsForGenericPath_signedLevels hY hg t))
  obtain ⟨x₀, hx₀⟩ := SpinClass.spinGenerators_nonempty D hY hg t
  have hodd : Odd (Nat.card (D.spinGenerators t)) := by
    rw [Nat.card_coe_set_eq, show D.spinGenerators t = {y : D.Generator |
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x₀ : D.SymProduct) y)} from
      Set.ext fun y => SpinClass.mem_spinGenerators_iff_joined D hx₀]
    exact CrossingRing.odd_ncard_joined hY D hg x₀
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  have H := isGradedBy_integralCoefficients or J (hM _)
    (RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators t))
  have hlt := LargeSurgery.lt_finrank_ker_of_odd
    (fun (x y : D.spinGenerators t) k =>
      (integralCoefficients or J (D.spinGenerators t) x y k : ZMod q)) (fun v => by
    obtain ⟨u, rfl⟩ := reduceModulo_surjective q v
    rw [foldedDifferential_reduceModulo H, foldedDifferential_reduceModulo H,
      foldedDifferential_foldedDifferential H (hJ or).1, map_zero]) hodd
  have := hJm q hq
  omega

variable [ConnectedSpace Y]

/-- **At least one tower for each element of the first homology**, modulo every prime. -/
theorem firstHomologyOrder_le_primeCount (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hstep : ∀ t, ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } .infinity t A B →
        HaveMatchedHomologies A B .infinity t)
    {q : ℕ} (hq : q.Prime) :
    (Manifold3.firstHomologyOrder Y : ℤ) ≤ primeCount q { carrier := Y, orientation := o } := by
  obtain ⟨hfin, hcard⟩ := NegativeDefinite.finite_and_natCard_vectorFieldClass o hY
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) Y)
  choose m hm using fun t => exists_classDimensions (t := t) hY (hstep t)
  obtain ⟨D, hg, -⟩ := exists_analyticDiagram_genus_pos o
  obtain ⟨or⟩ := D.nonempty_orientations
  have hn := exists_hasPrimeCount hY hstep
  rw [primeCount, dif_pos hn, hasPrimeCount_unique hn.choose_spec (hasPrimeCount_sum hm) D hg hq,
    ← hcard, Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_ones]
  push_cast
  exact Finset.sum_le_sum fun t _ => one_le_classDimension hY D hg or (hm t D hg or) hq

/-- **One tower in each structure** modulo the primes with as many towers as elements of the first
homology, on one generic path for all of them. -/
theorem holdsForGenericPath_finrank_eq_one (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hstep : ∀ t, ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } .infinity t A B →
        HaveMatchedHomologies A B .infinity t)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (or : D.Orientations) :
    D.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime →
      primeCount q { carrier := Y, orientation := o } = Manifold3.firstHomologyOrder Y →
        finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y k =>
            (integralCoefficients or J (D.spinGenerators s) x y k : ZMod q))) =
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y k =>
            (integralCoefficients or J (D.spinGenerators s) x y k : ZMod q))) + 1 := by
  obtain ⟨hfin, hcard⟩ := NegativeDefinite.finite_and_natCard_vectorFieldClass o hY
  have := Fintype.ofFinite (Manifold.VectorFieldClass (𝓡 3) Y)
  choose m hm using fun t => exists_classDimensions (t := t) hY (hstep t)
  have hn := exists_hasPrimeCount hY hstep
  refine AnalyticDiagram.holdsForGenericPath_mono (hm s D hg or) fun J hJ q hq hcount => ?_
  rw [primeCount, dif_pos hn, hasPrimeCount_unique hn.choose_spec (hasPrimeCount_sum hm) D hg hq,
    ← hcard, Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_ones] at hcount
  push_cast at hcount
  have hone := (Finset.sum_eq_sum_iff_of_le fun t _ =>
    one_le_classDimension hY D hg or (hm t D hg or) hq).1 hcount.symm s (Finset.mem_univ s)
  have := hJ q hq
  omega

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
