/-
The weighted disc sums at regular paths of admissible diagrams with one basepoint.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.ParityZero
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity

/-!
# The discs of bounded multiplicity at the basepoint

Let the weight of an exponent vanish when it exceeds `N` at the basepoint, as for the value `U` in
`F₂[U]/U^(N+1)` there.  At a regular path of an admissible diagram with one basepoint finitely
many discs of index one then have a non-zero weight, the pairs over the classes of index two are
evenly many away from the full loops, and the full loops are counted by the degeneration parity,
which vanishes.

## Main results

* `FloerAnalysis.AnalyticData.weightedDiscEnds`: the inputs of the weighted disc sums.
* `FloerAnalysis.MultiAnalyticData.IsGoodPath.weightedDiscEnds`: the same for good paths.
-/

open scoped Manifold ContDiff ENNReal
open Function Set HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **Weighted discs at a regular path**: when the weights of exponents greater than `N` at the
basepoint vanish, the inputs of the square of the weighted disc sums hold. -/
theorem AnalyticData.weightedDiscEnds [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram}
    (A : AnalyticData D) (I : MinusParity.SystemInputs) (hk : D.k = 1) (hadm : D.IsAdmissible)
    {J : D.target.Path D.d} (hJ : A.IsPath J) (hreg : D.IsMinusRegular 3 J)
    {Λ : Type*} [CommRing Λ] {l : ℕ} {u : Fin l → Λ} {w : Fin l → D.Surface}
    (hoff : ∀ i, w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (m : Fin D.k) {i₀ : Fin l} (hi₀ : w i₀ = D.w m) {N : ℕ}
    (hu : ∀ e, N < e i₀ → Weighted.weight u e = 0) :
    Weighted.DiscEnds u D.lower D.upper w J := by
  obtain ⟨L, v, hv⟩ := A.exists_range_eq_marked
  have hpar : ∀ x, Degeneration.parity D.lower D.upper J x = 0 :=
    fun x => MinusParity.parity_eq_zero I D hk A hJ hreg x
  have h := A.levelInputs_univ (by norm_num) ENNReal.ofNat_ne_top hJ hreg hk m hv hadm hpar
  have hpos : ∀ (x y : Degeneration.Gen D.lower D.upper)
      (t : Degeneration.Disc D.lower D.upper J x y) i n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) t.1.1 n → 0 ≤ n := by
    intro x y t i n hn
    obtain ⟨v', hv', -⟩ := t.2.2
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hv' (hoff i) hn
  refine ⟨hoff, fun x y => ?_, hpos, fun x z χ h2 _ hχ => ?_, fun x _ => hpar x⟩
  · have := fun n : ↥(Finset.Icc (0 : ℤ) N) => h.finite x (mem_univ _) y (mem_univ _) n
    refine (finite_range fun s : Σ n : ↥(Finset.Icc (0 : ℤ) N),
        DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n => s.2.1).subset fun t ht => ?_
    obtain ⟨n, hn, -⟩ := Degeneration.existsUnique_mult t.1.1 (hoff i₀)
    have he := Degeneration.exponent_apply hoff hn
    have h0 := hpos x y t i₀ n hn
    have hle : Degeneration.exponent D.lower D.upper w t.1.1 i₀ ≤ N :=
      le_of_not_gt fun hlt => ht (hu _ hlt)
    exact ⟨⟨⟨n, Finset.mem_Icc.2 ⟨h0, by omega⟩⟩, t, hi₀ ▸ hn⟩, rfl⟩
  · rw [Nat.card_congr (Degeneration.pairsOverEquiv χ)]
    exact h.even x z χ h2 hχ

namespace MultiAnalyticData

variable {n : ℕ} {M : MultiDiagram n} {Δ : MultiAnalyticData M} {i j : Fin n} {hij : i ≠ j}
  {P : M.PathOn}

/-- **Weighted discs at a good path** of an admissible diagram with one basepoint. -/
theorem IsGoodPath.weightedDiscEnds [Fact (1 ≤ (3 : ℝ≥0∞))] (I : MinusParity.SystemInputs)
    (hk : M.k = 1) (hadm : M.IsAdmissible) (h : Δ.IsGoodPath 3 i j hij P)
    {Λ : Type*} [CommRing Λ] {l : ℕ} {u : Fin l → Λ} {w : Fin l → M.Surface}
    (hoff : ∀ a, w a ∈ offCurves (range ∘ M.curve i) (range ∘ M.curve j))
    (m : Fin M.k) {i₀ : Fin l} (hi₀ : w i₀ = M.w m) {N : ℕ}
    (hu : ∀ e, N < e i₀ → Weighted.weight u e = 0) :
    Weighted.DiscEnds u (M.curve i) (M.curve j) w P :=
  (Δ.pairData i j hij).weightedDiscEnds I hk (hadm.pair hij) h.path h.toIsRegularPath.isMinusRegular
    hoff m hi₀ hu

end MultiAnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis

end
