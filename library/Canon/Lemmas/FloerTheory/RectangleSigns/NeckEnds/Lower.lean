/-
The signed end of two regular rigid triangles of the second kind at small heights.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckEnds.GluedSections
import Canon.Lemmas.FloerTheory.SignedRectangles.TurnedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLowerNeckEnd

/-!
# The signed lower neck

Turned, the rectangles of small height near two triangles of the second kind are rectangles of
large height near two pieces.  So the pair forms an end at small heights: when in the turned space
a sign times a coordinate grows with the height at the glued zeros of each choice of the pieces,
and the turn carries the coordinates up to a sign, the end is directed by the product of the two
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
§8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.isSignedEnd_lowerNeckEndSet`: the signed end.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles (IsSignedEnd CarriesCoordinates)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {Jij Jjl Jjo Jlo Jio : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}

/-- **A pair of regular rigid triangles of the second kind forms a signed end at small heights.**

Route: the turned pieces, the signed end of two pieces in the turned space, and the turn. -/
theorem isSignedEnd_lowerNeckEndSet (hij : i ≠ j) (hjl : j ≠ l) (hjo : j ≠ o) (hlo : l ≠ o)
    (hio : i ≠ o)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJjo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjo)
    (hJlo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jlo)
    (hJio : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jio)
    {F₃ : TriangleFamilySpace (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T}
    {F₄ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred₃ : HasTriangleFredholm (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T p)
    (hfred₄ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T p)
    (hindex₃ : HasTriangleFredholmIndex (range ∘ D.curve j) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jjl Jlo Jjo T p)
    (hindex₄ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjo Jio T p)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {ς : ℝ → ℝ} {Jr : RectangleFields D.Surface D.d}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P ς Jr) {η : ℝ} (hη : 0 < η)
    (hJlow : ∀ h, 0 < h → h < η → ∀ ζ, (h, ζ) ∈ rectangleDomain →
      Jr (h, ζ) = flippedFamily h F₃.1 F₄.1 ζ)
    {x y z v w : SymmetricProductSpace D.Surface D.d}
    {k₃ : TriangleClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) y z w}
    {k₄ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) x w v}
    (hμ₃ : IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) k₃ 0)
    (hμ₄ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) k₄ 0)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
    (hk : spliceSecondPair k₃ k₄ = k)
    {U U' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₃.1 k₃)
    (hU' : U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₄.1 k₄)
    (hreg₃ : IsRegularTriangle p F₃.1 (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) y z w U)
    (hreg₄ : IsRegularTriangle p F₄.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve o)) x w v U')
    {C : Set (Set ↥(rectangleModuli Jr k) × (↥(rectangleModuli Jr k) → ℝ))}
    {C' : Set (Set ↥(rectangleModuli (turnedFamily Jr) (turnClass k)) ×
      (↥(rectangleModuli (turnedFamily Jr) (turnClass k)) → ℝ))} {σ ε : ℤ}
    (hC : CarriesCoordinates (turnHomeomorph k) C C' ε) (hε : ε = 1 ∨ ε = -1)
    (hσ : σ = 1 ∨ σ = -1)
    (hdir : ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
      {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R R₀ B : ℝ}
      {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (Fin 0 → ℝ)},
      IsNeckPieces (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) y z w v x F₃.1
        (rotateFamily (rotateFamily F₄.1)) U (turnedUpperTriangle U') Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R
        Q →
      R + 1 ≤ R₀ → HasNeckCoefficients Q Φ₁ Φ₂ (fun S ζ => turnedFamily Jr (2 * S, ζ)) R₀ B →
      IsDirectedNeck C' (fun b : ↥(rectangleModuli (turnedFamily Jr) (turnClass k)) => b.1.2)
        (fun b => b.1.1) Φ₁ Φ₂ (fun S ζ => turnedFamily Jr (2 * S, ζ)) (ρ / 2) Q σ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsSignedEnd C (lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U
      (turnedUpperTriangle U')) (ε * σ) := by
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, Q, h⟩ := Δ.exists_turnedNeckPieces hij hjl hjo hlo
    hio hJij hJjl hJjo hJlo hJio hp hp' (Δ.hasTriangleCoefficients hjl hlo Jjl Jlo Jjo T)
    (Δ.hasTriangleCoefficients hij hjo Jij Jjo Jio T) hfred₃ hfred₄ hindex₃ hindex₄ hμ₃ hμ₄ hU hU'
    hreg₃ hreg₄
  obtain ⟨R₀, B, hR₀, hB, hsmooth⟩ := Δ.exists_turnedNeckModel hij hjl hjo hlo hη hJlow h
  have hclass := Δ.turnClass_spliceSecondPair_torus hij (k₃ := k₃) (k₄ := k₄)
  rw [hk] at hclass
  obtain ⟨hw₁, hk₁, -⟩ := id hU
  obtain ⟨hw', hk₂, -⟩ := id hU'
  subst hk₁ hk₂
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hend := isSignedEnd_neckEndSet_of_pieces Δ hjl hlo hio.symm hij.symm hp hp'
    (isNearlySymmetricPathFor_turnedPaths hP) hJr.moved.turned (TJ := 0)
    (K := fun S ζ => turnedFamily Jr (2 * S, ζ)) (fun _ _ _ _ => rfl) h hR₀ hB hsmooth
    hw₁ hw'.rotate.rotate hclass hσ (hdir h hR₀ hB) he
  exact hend.comp_homeomorph (turnHomeomorph k) hC hε

end FloerTheory.RectangleSigns

end
