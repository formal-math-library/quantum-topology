/-
Lemmas only: the weighted count of a single triangle.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedCounts

/-!
# One triangle counts a unit

If one triangle of multiplicity zero joins three generators, then the weighted count of these
triangles with signs is a unit.

## Main results

* `FurtherProofs.SignedTriangle.isUnit_weightedTriangles_zero`: the unit.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open Module
open FloerTheory.TriangleLevels (signedDiscs)
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.SignedTriangle

open _root_.FloerTheory.SignedRectangles

section Unit

variable {N : ℕ} {D : MultiDiagram N} {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (u : ι → Rˣ) (P Q : ι → D.Surface)
  (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (m : Fin D.k)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)

include hij hjl hil hp hp' hJij hJjl hJil hK hK𝒦

/-- **One triangle counts a unit**, with weights. -/
theorem isUnit_weightedTriangles_zero {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (h : Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
      (D.curve l) (D.w m) K x y v 0) = 1) :
    IsUnit (weightedTriangles u P Q o K (D.w m) x y v 0) := by
  obtain ⟨hs, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  have : Unique (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v
    0) := uniqueOfSubsingleton t
  show IsUnit (∑ᶠ t : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y
    v 0, multiWeight u (fun e => IsTriangleMultiplicity (P e) t.1.1.1)
      (fun e => IsTriangleMultiplicity (Q e) t.1.1.1) *
      (o.triangleSign (x := x) (y := y) (v := v) K t.1.1.1 t.1.2.1 : R))
  rw [finsum_unique]
  refine IsUnit.mul (isUnit_multiWeight u _ _) ?_
  have h1 : IsUnit (o.triangleSign (x := x) (y := y) (v := v) K
      (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v
        0).1.1.1
      (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v
        0).1.2.1) :=
    Int.isUnit_iff.2 (FarFloer.Signs.triangleSign_eq_one_or o
      (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp'
        hJij.toIsRegularPath hJjl.toIsRegularPath hJil.toIsRegularPath
        hK o hK𝒦 (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m)
          K x y v 0).1.1.2 (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
          (D.curve l) (D.w m) K x y v 0).1.2.2))
  exact h1.map (Int.castRingHom R)

end Unit

end FurtherProofs.SignedTriangle

end
