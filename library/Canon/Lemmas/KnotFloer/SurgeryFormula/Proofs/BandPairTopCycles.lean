/-
The top of a band pair is a cycle of the twisted sums.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandPairTorsion
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.ISO.CornerBands
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductTipSums
import Canon.Lemmas.KnotFloer.SurgeryFormula.SweepMoves

/-!
# The cycle at the top of a band pair

In a band pair with one basepoint the degree from the top to any generator is not negative, so a
disc of index one from the top has multiplicity zero at the basepoint.  If the two points of the
labels lie in one region its label is zero as well, so the twisted sums from the top are the
entries of the hat differential, which vanishes for generic paths, under every bound at once.

## Main results

* `KnotFloer.SurgeryFormula.holdsForGenericPath_cycle_of_isBandPair`: the cycle.
* `KnotFloer.SurgeryFormula.holdsForGenericPath_cycle_of_graphs`: for two families of graphs that
  cross twice in positive bands, the tuple of the crossings where the difference rises.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Weighted
  HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBandFamily IsBandPair IsPositiveAt IsTwoCrossing)
open FloerAnalysis.Degeneration (exponent_apply)

noncomputable section

namespace FloerAnalysis.MinusTriangle

/-- The counts of discs of multiplicity zero are the entries of the hat differential. -/
private theorem levelCount_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} [Subsingleton (Fin k)] {a b : Fin d → Set S}
    [Finite ↥(torus a ∩ torus b)] (w : Fin k → S) (i₀ : Fin k)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : ↥(torus a ∩ torus b)) :
    hatFloerDifferential SymmetricProductSpace.mk a b w w J (Finsupp.single x 1) y =
      levelCount SymmetricProductSpace.mk a b (w i₀) J x.1 y.1 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := ‹_›
  rw [levelCount, if_neg (lt_irrefl 0)]
  exact (HatDifferential.single_apply x y).trans (HatDifferential.diskCount_congr fun _ _ =>
    and_congr_right fun _ => ⟨fun h => h i₀, fun h i => Subsingleton.elim i₀ i ▸ h⟩)

end FloerAnalysis.MinusTriangle

namespace KnotFloer.SurgeryFormula

variable {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The top of a band pair is a cycle** of the twisted sums for generic paths. -/
theorem holdsForGenericPath_cycle_of_isBandPair (h : IsBandPair D G) (hk : D.k = 1)
    {θ : D.Generator} (hθ : θ.1 = SymmetricProductSpace.mk fun i => G i (0, 0)) {i₀ : Fin D.k}
    {w : Fin 3 → D.Surface} (h0 : w 0 = D.w i₀) {R : Set D.Surface} (hR : IsPreconnected R)
    (hRC : R ⊆ (circleSet D.lower ∪ circleSet D.upper)ᶜ) (h1 : w 1 ∈ R) (h2 : w 2 ∈ R)
    (A : AnalyticData D) :
    A.HoldsForGenericPath fun (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) =>
      ∀ N m : ℕ, ∀ y, discSum (twistedValue N m) D.lower D.upper w J θ y = 0 := by
  classical
  obtain ⟨P, hP⟩ := h.exists_pairRealisation
  have hsub : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨G₁, hG₁, hd₁, hP₁⟩ := BDC.countsPolygons_of_nice D A P.isNiceDiagram
  obtain ⟨G₂, hG₂, hd₂, hP₂⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved D
    (INV.isAdmissible_of_pairRealisation P) A
  have := A.baireSpace_nearlySymmetricPaths
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂, Dense.inter_of_Gδ hG₁ hG₂ hd₁ hd₂, fun J hJ N m y => ?_⟩
  obtain ⟨hfin, horb, -, -⟩ := hP₂ J hJ.2
  have hhat := h.hatDifferential_eq_zero
    (CodeCells.indexOneDomainsArePolygons P.isNiceDiagram) (hP₁ J hJ.1)
  obtain rfl : θ = P.generator fun _ => true := Subtype.ext (hθ.trans
    (congrArg SymmetricProductSpace.mk (funext fun k => ((hP (k, true)).1).symm)))
  obtain ⟨y, rfl⟩ := P.bijective_generator.surjective y
  have hoff : ∀ r, w r ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun r => by
    fin_cases r
    exacts [h0 ▸ D.w_notMem i₀, hRC h1, hRC h2]
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  refine discSum_eq_zero_of_forall D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (z := D.w i₀) (D.w_notMem i₀) (fun t => ?_)
    (finite_levelDisc_zero i₀ (hfin _) (horb _ _)) ?_
  · obtain ⟨f, hf⟩ := exists_isDomain t.1.1
    obtain ⟨V, hV, -⟩ := t.2.2
    have hn : 0 ≤ f (D.w i₀) := GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData J.2.1 hV
      (D.w_notMem i₀) ((hf _ (D.w_notMem i₀) _).2 rfl)
    have hdeg := BDC.eq_sum_choiceDiff_of_hasDegreeDifference P hk
      (x := fun _ => true) (y := y) (m := maslovDifference 1 fun i => f (D.w i))
      ⟨t.1.1, 1, fun i => f (D.w i), t.1.2, fun i => (hf _ (D.w_notMem i) _).2 rfl, rfl⟩
    have hsum : 0 ≤ ∑ i, Isotopy.choiceDiff (fun _ => true) y i :=
      Finset.sum_nonneg fun i _ => by cases hy : y i <;> simp [Isotopy.choiceDiff, hy]
    rw [← hdeg, maslovDifference, Fintype.sum_subsingleton _ i₀] at hsum
    have hf0 : f (D.w i₀) = 0 := by omega
    refine ⟨(hf _ (D.w_notMem i₀) _).2 hf0.symm, ?_⟩
    have he := fun r => exponent_apply hoff ((hf _ (hoff r) _).2 rfl)
    have hlab : f (w 1) = f (w 2) :=
      (hf _ (hoff 2) _).1 ((isClassMultiplicity_iff_of_isPreconnected D.isCurveFamily_lower
        D.isCurveFamily_upper hR hRC h1 h2 t.1.1 _).1 ((hf _ (hoff 1) _).2 rfl))
    show weight (twistedValue N m) (Degeneration.exponent D.lower D.upper w t.1.1) = 1
    rw [weight_twistedValue, he 0, he 1, he 2, hlab, h0, hf0]
    simp [AddMonoidAlgebra.one_def]
  · exact (MinusTriangle.levelCount_zero D.w i₀ J.1 _ _).symm.trans
      (DFunLike.congr_fun (LinearMap.congr_fun hhat (Finsupp.single _ 1)) _)

/-- **Graphs that cross twice**: for two families of graphs in positive bands off the basepoint
the tuple of the crossings where the difference rises is a cycle of the twisted sums. -/
theorem holdsForGenericPath_cycle_of_graphs (hk : D.k = 1) (hG : IsBandFamily (range D.w) G)
    (hpos : ∀ i, IsPositiveAt (G i) 0) {f g : Fin D.d → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hfp : ∀ i, Periodic (f i) (2 * π))
    (hgp : ∀ i, Periodic (g i) (2 * π)) (hfb : ∀ i s, |f i s| < 1) (hgb : ∀ i s, |g i s| < 1)
    {a b : Fin D.d → ℝ} (hab : ∀ i, IsTwoCrossing (fun s => g i s - f i s) (a i) (b i))
    (hl : ∀ i, range (D.lower i) = range fun s => G i (s, f i s))
    (hu : ∀ i, range (D.upper i) = range fun s => G i (s, g i s))
    {θ : D.Generator} (hθ : θ.1 = SymmetricProductSpace.mk fun i => G i (a i, f i (a i)))
    {i₀ : Fin D.k} {w : Fin 3 → D.Surface} (h0 : w 0 = D.w i₀) {R : Set D.Surface}
    (hR : IsPreconnected R) (hRC : R ⊆ (circleSet D.lower ∪ circleSet D.upper)ᶜ) (h1 : w 1 ∈ R)
    (h2 : w 2 ∈ R) (A : AnalyticData D) :
    A.HoldsForGenericPath fun (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) =>
      ∀ N m : ℕ, ∀ y, discSum (twistedValue N m) D.lower D.upper w J θ y = 0 := by
  obtain ⟨G', hG', hcor⟩ :=
    Isotopy.exists_isBandPair_corner hG hpos hf hg hfp hgp hfb hgb hab hl hu
  exact holdsForGenericPath_cycle_of_isBandPair hG' hk
    (hθ.trans (congrArg SymmetricProductSpace.mk (funext fun i => (hcor i).symm))) h0 hR hRC h1 h2 A

end KnotFloer.SurgeryFormula

end
