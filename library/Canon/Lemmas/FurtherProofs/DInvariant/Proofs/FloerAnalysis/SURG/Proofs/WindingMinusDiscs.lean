import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.IndexBound
import Canon.Lemmas.FloerAnalysis.SURG.WindingThetaGrading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.WindingFinite

/-!
# The discs that the minus differentials of a winding triple count

Let the diagram of the surgery and that of the knot have no periodic domains.  With the winding
family and the cores, whose diagram is admissible, all three pairs then have a grading `μ - 2 n`,
so at paths regular for the minus complexes their discs of index one are finitely many.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.finite_minus_discs`: the field
  `finite_discs` of the counts of a level. -/

noncomputable section

open Set HeegaardFloer

open scoped Manifold ContDiff ENNReal

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} (Δ : MultiAnalyticData (F.tripleW a b))

/-- A periodic domain of the surgered diagram that avoids `w` avoids `z`. -/
theorem periodic_null_wPoint
    (hnull : ∀ f : S → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet F.lower)
      (Manifold3.circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.winding a b), f q = 0)
    (f : S → ℤ) (hf : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet F.lower)
      (Manifold3.circleSet (F.winding a b)) (range (F.tripleW a b).w) f) :
    ∀ q ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.winding a b), f q = 0 := by
  refine hnull f ⟨hf.1, ?_, hf.2.2⟩
  rintro _ ⟨i, rfl⟩
  have hz : F.zPoint ∈
      (Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.winding a b))ᶜ :=
    fun h => h.elim (F.notMem_lower (by norm_num)) (F.notMem_winding a b (by norm_num))
  exact (DomainBoundary.eq_on_regions_of_isPeriodicDomain hf F.zPoint hz F.wPoint
    (F.mem_connectedComponentIn_zPoint a b)).symm.trans (hf.2.1 _ (mem_range_self ⟨0, one_pos⟩))

variable {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d,
    TangentSpace 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) x}

include Δ in
/-- **The discs of index one of the three pairs are finitely many** at regular paths. -/
theorem finite_minus_discs {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hregab : ((F.tripleW a b).pair 0 1 (by decide)).IsMinusRegular p Jab)
    (hregbc : ((F.tripleW a b).pair 1 2 (by decide)).IsMinusRegular p Jbc)
    (hregac : ((F.tripleW a b).pair 0 2 (by decide)).IsMinusRegular p Jac)
    (hnullY : ∀ f : S → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet F.lower)
      (Manifold3.circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet (F.winding a b), f q = 0)
    (hnullK : ∀ f : S → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet F.lower)
      (Manifold3.circleSet F.core) (range fun _ : Fin 1 => F.wPoint) f →
        ∀ q ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet F.core, f q = 0) :
    (∀ x x' : (F.tripleW a b).Generator 0 1, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 0)
        (range ∘ (F.tripleW a b).curve 1) Jab x.1 x'.1)) ∧
    (∀ y y' : (F.tripleW a b).Generator 1 2, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 1)
        (range ∘ (F.tripleW a b).curve 2) Jbc y.1 y'.1)) ∧
    ∀ v v' : (F.tripleW a b).Generator 0 2, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 0)
        (range ∘ (F.tripleW a b).curve 2) Jac v.1 v'.1) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hs01 : Subsingleton (Fin ((F.tripleW a b).pair 0 1 h01).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hs12 : Subsingleton (Fin ((F.tripleW a b).pair 1 2 h12).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hs02 : Subsingleton (Fin ((F.tripleW a b).pair 0 2 h02).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hnull01 := periodic_null_wPoint (F := F) (a := a) (b := b) hnullY
  obtain ⟨Mab, hMab⟩ := ((F.tripleW a b).pair 0 1 h01).exists_grading_of_periodic_null
    ⟨0, one_pos⟩ hnull01
  obtain ⟨Mac, hMac⟩ := ((F.tripleW a b).pair 0 2 h02).exists_grading_of_periodic_null
    ⟨0, one_pos⟩ hnullK
  obtain ⟨Mbc, hMbc⟩ := F.exists_grading_thetaDiagram a b (t := -(1 / 4)) (by norm_num)
    (by norm_num)
  refine ⟨fun x x' => (Δ.pairData 0 1 h01).finite_indexOneDiscs_of_isMinusRegular hp hp' hab
      hregab ⟨0, one_pos⟩ hMab hnull01 x x', fun y y' => ?_,
    finite_knot_discs Δ hp hp' hac hregac hMac hnullK⟩
  exact (Δ.pairData 1 2 h12).finite_indexOneDiscs_of_sum hp hp' hbc hregbc
    (F.isAdmissible_thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num))
    (AnalyticData.maslovDifference_of_subsingleton ⟨0, one_pos⟩ hMbc) y y'

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame
