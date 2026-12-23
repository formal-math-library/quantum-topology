import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularMember

/-!
# Regular paths of almost complex structures

A path of almost complex structures has regular discs when the linearised equation in a chart along
each of its non-constant holomorphic discs is onto `L^p`. Officially its moduli spaces are cut out
transversally when, read as a family over the strip that does not depend on the second coordinate,
the linearised equation at each of its holomorphic strips is onto.

## Main results

* `Published2.Links.FloerAnalysis.forall_isRegularDisc_iff`: the two agree for the paths of the data
  of a pointed Heegaard diagram.
* `Published2.Links.FloerAnalysis.hasRegularDiscs_iff`: the same for a pair of families of a
  multi-diagram.
* `Published2.Links.FloerAnalysis.isRegularPath_iff_isTransverse`: a path is regular exactly when it
  and its reversal, with the tori in the other order, are cut out transversally.
-/

open scoped Manifold ENNReal

open Set HeegaardFloer FloerAnalysis

namespace Published2.Links.FloerAnalysis

/-- Let `J` be a path of the analytic data of a pointed Heegaard diagram. Its non-constant discs are
regular in the sense of the proofs exactly when `J`, as a family over the strip, officially has
transversally cut out moduli spaces. -/
theorem forall_isRegularDisc_iff {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    (∀ x y u, TR.IsDisc A ⟨J, hJ⟩ x y u → (∃ z z', u z ≠ u z') →
      TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u) ↔
      IsTransverseStripFamily (fun s _ => J s) (TR.lowerTorus D) (TR.upperTorus D) := by
  have hjoin : Continuation.IsPathJoining (fun _ : ℝ => J) J J 0 :=
    ⟨fun _ => hJ.1, fun _ _ => rfl, fun _ _ => rfl, fun x₀ =>
      (PathCoefficients.contDiffOn_coefficients hJ.1.2 x₀).comp contDiff_snd.contDiffOn
        fun _ hb => hb.2⟩
  have hS := FarFloer.Signs.isStraightJoining_const A.toNearlySymmetricData hJ 0
  constructor
  · intro h
    refine FloerTheory.ContinuationEdge.isTransverseStripFamily A hp hp' hjoin (fun _ => hJ) hS ?_
    rintro x y φ u ⟨-, hw, -, hol⟩ hne
    exact h x y u ⟨hw, hol⟩ hne
  · rintro h x y u ⟨hw, hol⟩ -
    exact (forall_isRegularMember_iff A hp hp' hjoin (fun _ => hJ) hS).2 h x y (Quot.mk _ ⟨u, hw⟩) u
      ⟨hjoin.isAlmostComplexFamily, hw, rfl, hol⟩

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {i j : Fin N} (hij : i ≠ j)
  {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- A path of the pair `(i, j)` has regular discs in the sense of the proofs exactly when it
officially has transversally cut out moduli spaces. -/
theorem hasRegularDiscs_iff (hp : 2 < p) (hp' : p ≠ ⊤) (hP : (Δ.pairData i j hij).IsPath P) :
    Δ.HasRegularDiscs p i j hij P ↔
      IsTransverseStripFamily (fun s _ => P s) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) :=
  ⟨fun h => (forall_isRegularDisc_iff _ hp hp' hP).1 (h hP),
    fun h _ => (forall_isRegularDisc_iff _ hp hp' hP).2 h⟩

/-- A path of the pair `(i, j)` is regular in the sense of the proofs exactly when it is a path of
nearly symmetric structures and both it and its reversal officially have transversally cut out
moduli spaces. -/
theorem isRegularPath_iff_isTransverse (hp : 2 < p) (hp' : p ≠ ⊤) :
    Δ.IsRegularPath p i j hij P ↔
      (Δ.pairData i j hij).IsPath P ∧
        IsTransverseStripFamily (fun s _ => P s) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) ∧
        IsTransverseStripFamily (fun s _ => Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) P s)
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) := by
  have hrev : (Δ.pairData i j hij).IsPath P →
      (Δ.pairData j i hij.symm).IsPath (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) P) := by
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact fun h => ⟨Duality.isAlmostComplexPath_reversePath _ h.1, fun s hs => h.2.1 _ (hmem s hs),
      fun s hs => h.2.2 _ (hmem s hs)⟩
  exact ⟨fun h => ⟨h.path, (hasRegularDiscs_iff Δ hij hp hp' h.path).1 h.regular,
      (hasRegularDiscs_iff Δ hij.symm hp hp' (hrev h.path)).1 h.regular_reverse⟩,
    fun h => ⟨h.1, (hasRegularDiscs_iff Δ hij hp hp' h.1).2 h.2.1,
      (hasRegularDiscs_iff Δ hij.symm hp hp' (hrev h.1)).2 h.2.2⟩⟩

end Published2.Links.FloerAnalysis
