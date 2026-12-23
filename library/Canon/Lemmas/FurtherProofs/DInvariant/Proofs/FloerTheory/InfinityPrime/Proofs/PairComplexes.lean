import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.MiddleClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Proofs.SignedDiscs

/-!
# The signed complexes of pairs of rational homology spheres

A pair of a multi-diagram with one basepoint that is a diagram of a rational homology sphere has
no periodic domains, one grading grades the signed counts of its discs in every field, and at a
regular path their folded differential squares to zero.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.periodicDomain_eq_zero_pair`: the periodic
  domains.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_isGradedBy_signedDiscs`: the grading.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.foldedDifferential_signedDiscs_sq`: the
  square.
-/

open scoped Manifold ContDiff ENNReal

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.GradedTower

open FloerTheory.TriangleLevels (signedDiscs)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

/-- Counts with zero convolution square have a folded differential that squares to zero. -/
theorem foldedDifferential_sq_of_convolve {R G : Type*} [CommRing R] [Finite G]
    {c : G → G → ℤ → R} {M : G → ℤ} (H : IsGradedBy c M)
    (hsq : ∀ x z n, FlavourLevels.convolve c c x z n = 0) (v : G →₀ R) :
    foldedDifferential c (foldedDifferential c v) = 0 := by
  classical
  have := Fintype.ofFinite G
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single x r =>
    have hone : ∀ a b, ∑ᶠ n, c a b n = c a b ((1 - M a + M b) / 2) := fun a b =>
      finsum_eq_single _ _ fun n hn => by
        by_contra h
        have := H.degree_eq a b n h
        omega
    refine Finsupp.ext fun z => ?_
    have hv : ∀ w : G →₀ R, foldedDifferential c w z = ∑ y, w y * ∑ᶠ n, c y z n := fun w => by
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb, add_mul, Finset.sum_add_distrib]
      | single a s => simp [foldedDifferential_single_apply, Finsupp.single_apply, ite_mul]
    rw [hv, Finsupp.zero_apply]
    simp only [foldedDifferential_single_apply, mul_assoc, ← Finset.mul_sum]
    refine mul_eq_zero_of_right r (Eq.trans ?_ (hsq x z ((2 - M x + M z) / 2)))
    rw [FlavourLevels.convolve, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hone, hone]
    set k := (1 - M x + M y) / 2
    set l := (1 - M y + M z) / 2
    set N := (2 - M x + M z) / 2
    by_cases h : c x y k = 0
    · rw [h, zero_mul]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      by_cases hi : c x y i = 0
      · rw [hi, zero_mul]
      · have := H.degree_eq x y i hi
        rw [show i = k by omega, h, zero_mul]
    have hk := H.degree_eq x y k h
    have hk0 : 0 ≤ k := not_lt.1 fun hn => h (H.eq_zero_of_neg x y k hn)
    rw [show l = N - k by omega]
    symm
    refine Finset.sum_eq_single k (fun i _ hi => ?_) fun hi => ?_
    · by_cases hz : c x y i = 0
      · rw [hz, zero_mul]
      · exact absurd (show i = k by have := H.degree_eq x y i hz; omega) hi
    · rw [H.eq_zero_of_neg y z (N - k) ?_, mul_zero]
      simp only [Finset.mem_Icc] at hi
      omega

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N} {hab : a ≠ b} {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  (hk : D.k = 1) (hD : (D.pair a b hab).IsDiagramOf o) (hY : IsRationalHomologySphere (𝓡 3) Y)

include hk hD hY

omit [CompactSpace Y] in
/-- **A pair that is a diagram of a rational homology sphere has no periodic domain but zero.** -/
theorem periodicDomain_eq_zero_pair {f : D.Surface → ℤ}
    (hf : IsPeriodicDomain univ (circleSet (D.curve a)) (circleSet (D.curve b)) (range D.w) f) :
    ∀ p ∉ circleSet (D.curve a) ∪ circleSet (D.curve b), f p = 0 := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  exact hD.eq_zero_of_forall_isNull hk (Diag.isNull_of_isRationalHomologySphere hY) hf

omit [CompactSpace Y] in
/-- **One grading grades the signed discs** of every system at every path of the data. -/
theorem exists_isGradedBy_signedDiscs (Δ : MultiAnalyticData D) (m : Fin D.k) :
    ∃ M : D.Generator a b → ℤ, ∀ (K : Type) [Field K] (J : D.PathOn),
      (Δ.pairData a b hab).IsPath J →
      ∀ os : CoherentOrientation {P : D.PathOn | (Δ.pairData a b hab).IsPath P}
        (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)),
      IsGradedBy (fun x y k => (signedDiscs os J (D.w m) x y k : K)) M := by
  have : Subsingleton (Fin (D.pair a b hab).k) := by
    show Subsingleton (Fin D.k)
    rw [hk]
    infer_instance
  obtain ⟨M, hM⟩ := (D.pair a b hab).exists_grading_of_periodic_null m fun f hf =>
    periodicDomain_eq_zero_pair hk hD hY hf
  exact ⟨M, fun K _ J hJ os => InfinityLarge.isGradedBy_cast_signedDiscs os J (D.w m) K
    (ι := id) (fun x y t n hn => FloerTheory.nonneg_of_disc (Δ.pairData a b hab) hJ m x y t n hn)
    fun x y φ μ n hμ hn => hM x y φ μ n hμ hn⟩

omit [CompactSpace Y] in
/-- **The signed folded differential squares to zero** at a regular path of an admissible pair. -/
theorem foldedDifferential_signedDiscs_sq [Fact (1 ≤ (3 : ℝ≥0∞))] (Δ : MultiAnalyticData D)
    (m : Fin D.k) (hadm : (D.pair a b hab).IsAdmissible) {J : D.PathOn}
    (hJ : Δ.IsRegularPath 3 a b hab J) (K : Type) [Field K]
    (os : CoherentOrientation {P : D.PathOn | (Δ.pairData a b hab).IsPath P}
      (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)))
    (v : D.Generator a b →₀ K) :
    foldedDifferential (fun x y k => (signedDiscs os J (D.w m) x y k : K))
      (foldedDifferential (fun x y k => (signedDiscs os J (D.w m) x y k : K)) v) = 0 := by
  have : Finite (D.Generator a b) := (D.pair a b hab).finite_generator
  obtain ⟨M, hM⟩ := exists_isGradedBy_signedDiscs hk hD hY Δ m
  refine foldedDifferential_sq_of_convolve (hM K J hJ.path os) (fun x z n => ?_) v
  have h := congrFun (congrFun (congrFun (convolve_signedDiscs_self_eq_zero
    (Δ.pairData a b hab) hk hJ.path m os hJ.isMinusRegular (fun _ h => h)
    (FlavourLevels.isClassClosed_univ _)
    (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ)) ⟨x, trivial⟩) ⟨z, trivial⟩) n
  rw [InfinityLarge.convolve_cast]
  refine (congrArg Int.cast (Eq.trans ?_ h)).trans Int.cast_zero
  simp only [FlavourLevels.convolve]
  exact finsum_eq_of_bijective (fun y => ⟨y, trivial⟩)
    (Equiv.Set.univ (D.Generator a b)).symm.bijective fun y => rfl

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
