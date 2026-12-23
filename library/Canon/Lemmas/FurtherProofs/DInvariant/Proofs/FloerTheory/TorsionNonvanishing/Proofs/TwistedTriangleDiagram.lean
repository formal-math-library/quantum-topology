import Canon.Lemmas.FloerTheory.TorsionNonvanishing.TwistedTriangle
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# Twisted triangle maps of a multi-diagram

At a regular family holomorphic triangles, and at good paths holomorphic discs, are not negative
at any point off the circles.  So the inputs of a twisted triangle map at such points follow from
the ends at each multiplicity at the basepoint, the twisted inputs of the two outer pairs, a
bound on the multiplicities of the selected triangles and the invariance of the selection.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.triangleInputs`: the inputs.
-/

open scoped Manifold ContDiff ENNReal

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

/-- **The inputs of a twisted triangle map** of a multi-diagram, at any points off its circles. -/
theorem triangleInputs [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i j l : Fin N} (hjl : j ≠ l) (hil : i ≠ l)
    {J : Fin N → Fin N → D.PathOn} (hJjl : Δ.IsGoodPath 3 j l hjl (J j l)) {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 J i j l K) (m : Fin D.k)
    (hends : MinusTriangle.LevelEnds (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l)
      (J i l) K)
    {L : ℕ} {q : Fin L → D.Surface} (hq : ∀ a, q a ∉ ⋃ b, familySet D.curve b)
    {A : Set (D.Generator i j)} {θ : D.Generator j l} {C : Set (D.Generator i l)}
    (hA : TwistedInputs (D.curve i) (D.curve j) q (J i j) A)
    (hC : TwistedInputs (D.curve i) (D.curve l) q (J i l) C)
    (hθ : ∀ y, Finite (Disc (D.curve j) (D.curve l) (J j l) θ y))
    {P : ∀ x y v : SymmetricProductSpace D.Surface D.d, TriangleClass
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v →
        Prop}
    (hbound : ∀ x ∈ A, ∀ y, (y = θ ∨ Nonempty (Disc (D.curve j) (D.curve l) (J j l) θ y)) →
      ∀ v ∈ C, ∃ M : ℤ,
      ∀ t : Selected (D.curve i) (D.curve j) (D.curve l) K P x y v, ∀ n,
        IsTriangleMultiplicity (D.w m) t.1.1.1 n → n ≤ M)
    (first : ∀ x ∈ A, ∀ v ∈ C, ∀ (x' : D.Generator i j)
      (o : Disc (D.curve i) (D.curve j) (J i j) x x') ψ,
      P x.1 θ.1 v.1 (spliceFirst o.1.1 ψ) ↔ P x'.1 θ.1 v.1 ψ)
    (second : ∀ x ∈ A, ∀ v ∈ C, ∀ (y : D.Generator j l)
      (o : Disc (D.curve j) (D.curve l) (J j l) θ y) ψ,
      P x.1 θ.1 v.1 (spliceSecond o.1.1 ψ) ↔ P x.1 y.1 v.1 ψ)
    (third : ∀ x ∈ A, ∀ v ∈ C, ∀ (v' : D.Generator i l)
      (o : Disc (D.curve i) (D.curve l) (J i l) v' v) ψ,
      P x.1 θ.1 v.1 (spliceThird ψ o.1.1) ↔ P x.1 θ.1 v'.1 ψ) :
    TriangleInputs (D.curve i) (D.curve j) (D.curve l) q (J i j) (J j l) (J i l) K P A θ C := by
  obtain ⟨-, T, -, hfam⟩ := hK
  refine TriangleInputs.of_levelEnds hends hA hC (D.pair i l hil).isCurveFamily_lower
    (D.pair i l hil).isCurveFamily_upper (D.pair i l hil).crosses
    (fun a k => ⟨D.notMem_circle (hq a) i k, D.notMem_circle (hq a) j k,
      D.notMem_circle (hq a) l k⟩) hθ (fun y y' o a n hn => ?_)
    (fun x y v t a n hn => (Δ.multiplicity_nonneg_of_triangle hfam t.1.2.2 (hq a) hn).1)
    hbound first second third
  obtain ⟨u, hu, -⟩ := o.2.2
  refine GLUA.isClassMultiplicity_nonneg (Δ.pairData j l hjl).toNearlySymmetricData hJjl.path hu
    ?_ hn
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion]
  exact fun h => h.elim (fun ⟨k, hk⟩ => D.notMem_circle (hq a) j k hk)
    fun ⟨k, hk⟩ => D.notMem_circle (hq a) l k hk

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
