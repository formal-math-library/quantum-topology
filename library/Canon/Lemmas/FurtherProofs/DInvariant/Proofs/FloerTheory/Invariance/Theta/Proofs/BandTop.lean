import Canon.Lemmas.FloerTheory.Invariance.Theta.Proofs.TopCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BDC.Proofs.BandPairTorsion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.INV.Proofs.SphereHomology

/-!
# The top of two waves as a signed cycle of every multiplicity

In a band pair with one basepoint the degree from the top to every generator is not negative, so
a class of index one from the top has multiplicity at most zero at the basepoint.  A system for
which the top is a cycle of the signed hat complex, chosen before the paths, thus makes it a cycle
of every multiplicity at good paths arbitrarily near the complex structure.  This is the input of
the signed Leibniz rule for the triangle maps of isotopies (Ozsváth and Szabó, Theorem 7.3, with
signs).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Theta.multiplicity_nonpos_of_isBandPair`: no class of
  positive multiplicity.
* `FurtherProofs.DInvariant.FloerTheory.Theta.exists_system_signedDiscs_eq_zero_of_waves`: the
  system and the paths.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.Degeneration

open FloerAnalysis.Isotopy (IsBandFamily IsBandPair bandCurve topPoint choiceDiff)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Theta

open _root_.FloerTheory _root_.FloerTheory.Theta

/-- In a band pair with one basepoint a class of index one from the tuple of the top corners has
multiplicity at most zero at the basepoint. -/
theorem multiplicity_nonpos_of_isBandPair {D : PointedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : IsBandPair D G) (hk : D.k = 1) {θ y : D.Generator}
    (hθ : θ.1 = SymmetricProductSpace.mk fun i => G i (0, 0)) (m : Fin D.k)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) θ.1 y.1} {n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n) : n ≤ 0 := by
  classical
  obtain ⟨R, hR⟩ := h.exists_pairRealisation
  obtain rfl : θ = R.generator fun _ => true := Subtype.ext (hθ.trans
    (congrArg SymmetricProductSpace.mk (funext fun k => ((hR (k, true)).1).symm)))
  obtain ⟨y, rfl⟩ := R.bijective_generator.surjective y
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hdeg := BDC.eq_sum_choiceDiff_of_hasDegreeDifference R hk
    (m := maslovDifference 1 fun _ => n)
    ⟨φ, 1, fun _ => n, hμ, fun i => Subsingleton.elim m i ▸ hn, rfl⟩
  have hsum : 0 ≤ ∑ i, choiceDiff (fun _ => true) y i := Finset.sum_nonneg fun i _ => by
    cases hy : y i <;> simp [choiceDiff, hy]
  rw [← hdeg, maslovDifference, Fintype.sum_subsingleton _ m] at hsum
  omega

variable {N : ℕ} {D : MultiDiagram N} {j l : Fin N} {p : ENNReal} [Fact (1 ≤ p)]

/-- **The top of two waves is a signed cycle of every multiplicity** for some system of their
pair, chosen before the paths, at good paths in every generic set and every neighbourhood of the
complex structure. -/
theorem exists_system_signedDiscs_eq_zero_of_waves (Δ : MultiAnalyticData D) (hk : D.k = 1)
    (m : Fin D.k) (hjl : j ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily (range D.w) G) {v v' : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hl : ∀ i, range (D.curve j i) = range (bandCurve G v i))
    (hu : ∀ i, range (D.curve l i) = range (bandCurve G v' i)) {θ : D.Generator j l}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) :
    ∃ obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)),
      ∀ Good, (Δ.pairData j l hjl).HoldsForGenericPath Good →
      ∀ O ∈ 𝓝 (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d)),
        ∃ P ∈ O, Δ.IsGoodPath p j l hjl P ∧ Good P ∧
          ∀ (y : D.Generator j l) (k : ℤ),
            TriangleLevels.signedDiscs obc P (D.w m) θ y k = 0 := by
  classical
  obtain ⟨G', hG', htop⟩ :=
    Isotopy.exists_isBandPair_wave (D := D.pair j l hjl) hG hv hv' hne hl hu
  obtain ⟨R, -⟩ := hG'.exists_pairRealisation
  have hadm : (D.pair j l hjl).IsAdmissible := INV.isAdmissible_of_pairRealisation R
  have : Subsingleton (Fin (D.pair j l hjl).k) := Fin.subsingleton_iff_le_one.2 hk.le
  obtain ⟨o, ho⟩ := FarFloer.Based.Isotopy.exists_system_topCycle
    (D := FarFloer.Signs.toBasedDiagram (D.pair j l hjl)) (G := G)
    hG hv hv' hne hl hu (FarFloer.Signs.toBasedData (Δ.pairData j l hjl))
    ⟨θ, mem_univ _⟩ hθ
  refine ⟨o, fun Good hGood O hO => ?_⟩
  obtain ⟨P, hPO, -, hP, hcyc⟩ := ho (fun P => Δ.IsGoodPath p j l hjl P ∧ Good P) (by
    obtain ⟨U, hU, hd, hUP⟩ := (Δ.pairData j l hjl).holdsForGenericPath_forall (ι := Bool)
      (P := fun b => cond b (Δ.IsGoodPath p j l hjl) Good)
      (Bool.forall_bool.2 ⟨hGood, Δ.holdsForGenericPath_isGoodPath hp hp' hjl hadm⟩)
    exact ⟨U, hU, hd, fun J hJ => ⟨hUP J hJ true, hUP J hJ false⟩⟩) O hO
  refine ⟨P, hPO, hP.1, hP.2, fun y k => ?_⟩
  obtain ⟨l', w, hw⟩ := (Δ.pairData j l hjl).exists_range_eq_marked
  have hhat : ∀ y : D.Generator j l, o.signedCount P θ y
      (FarFloer.Based.IsHatClass (FarFloer.Signs.toBasedDiagram (D.pair j l hjl)) θ y) = 0 :=
    fun y => by
      have h0 := DFunLike.congr_fun hcyc ⟨y, mem_univ y⟩
      rw [FarFloer.Based.hatSigned_single_apply, Finsupp.zero_apply] at h0
      exact h0
  exact weightCount_eq_zero_of_top (D := D.pair j l hjl) (A := Δ.pairData j l hjl) o m
    (fun y t n hn => multiplicity_nonpos_of_isBandPair hG' hk
      (hθ.trans (congrArg SymmetricProductSpace.mk (funext fun i => (htop i).symm))) m t.1.2 hn)
    (fun y t n hn => Δ.disc_nonneg_basepoint m hjl hP.1.path θ y t n hn)
    (fun y => (Δ.pairData j l hjl).finite_levelDisc hp hp' hP.1.path hP.1.isMinusRegular hk m hw
      (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ) (mem_univ θ) (mem_univ y) 0)
    hhat y k

end FurtherProofs.DInvariant.FloerTheory.Theta

end
