/-
The differential of `CF^∞` of a diagram of a rational homology sphere squares to zero.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ParityZero
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.HeegaardFloer.MinusSquareLevels
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading

/-!
# The square of the differential of `CF^∞`

On a diagram of a rational homology sphere periodic domains vanish and gradings exist, so at a
regular path the minus differential squares to zero once the degeneration parities vanish, which
is what `FloerAnalysis.MinusParity.SystemInputs` gives.  The levels follow the minus differential.

## Main result

* `HeegaardFloer.MinusSquare.holdsForGenericPath_levelDifferential_comp_self`: the square.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial ENNReal
open Set FloerAnalysis

namespace HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

namespace MinusSquare

omit [CompactSpace Y] in
/-- **`∂∞ ∂∞ = 0`** at a generic path, on generators that classes of disks do not leave. -/
theorem holdsForGenericPath_levelDifferential_comp_self (I : MinusParity.SystemInputs)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (G : Set D.Generator)
    (hG : ∀ x ∈ G, ∀ y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct)) → y ∈ G) :
    D.HoldsForGenericPath fun J =>
      levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
          Flavour.infinity.levels ∘ₗ
        levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
          Flavour.infinity.levels = 0 := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let P : DoublyPointed := ⟨AnalyticBridge.pointed D hd, ⟨0, Nat.one_pos⟩, rfl, D.basepoint⟩
  obtain ⟨S, hS, hdS, hgood⟩ :=
    P.holdsForGenericPath_isGood (AnalyticBridge.data D hd)
  refine AnalyticBridge.holdsForGenericPath_of_data D hd ⟨S, hS, hdS, fun J hJ => ?_⟩
  obtain ⟨hpath, hreg⟩ := hgood J hJ
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D hg Set.univ
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hM' : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) (y : D.SymProduct)) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n →
        μ - 2 * n = M x - M y := fun x y φ μ n hμ hn => by
    have h := hM Set.univ x trivial y trivial φ μ n hμ hn
    have h1 : (D.gradingIndeterminacy Set.univ : ℤ) ∣ μ - 2 * n - (M x - M y) :=
      Int.modEq_iff_dvd.1 h
    rw [h0, Nat.cast_zero, zero_dvd_iff] at h1
    omega
  have hpar : ∀ x : (AnalyticBridge.pointed D hd).Generator,
      Degeneration.parity (AnalyticBridge.pointed D hd).lower (AnalyticBridge.pointed D hd).upper
        J.1 x = 0 :=
    MinusParity.parity_eq_zero I _ rfl (AnalyticBridge.data D hd) hpath hreg
  have : Subsingleton (Fin P.D.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hsq := P.differential_comp_self_eq_zero (AnalyticBridge.data D hd) (p := 3) (by norm_num)
    (by norm_num) hpath hreg hM' (RationalGrading.periodic_null hY D hd) hpar
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := AnalyticBridge.finite_generator D
  refine levelDifferential_comp_self (fun x y => ?_) G (fun x hx y n hne => hG x hx y ?_) hsq
  · exact (GradedTower.isGradedBy_levelCount (D := D) J.1 (hM Set.univ) h0).finite ⟨x, trivial⟩
      ⟨y, trivial⟩
  · by_contra hno
    refine hne ?_
    simp only [levelCount]
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => (hno ⟨φ⟩).elim

end MinusSquare

end HeegaardFloer
