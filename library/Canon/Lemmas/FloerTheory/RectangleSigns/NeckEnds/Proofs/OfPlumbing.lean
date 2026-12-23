/-
The signed ends of the pairs of triangles of a regular plumbed family of rectangles.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckEnds.Lower
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckEnds.Readings
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckEnds.Upper
import Canon.Lemmas.FloerTheory.SignedRectangles.ClassEnds
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.Plumbing
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.RectangleEnds

/-!
# The neck ends of a plumbed family

In a regular plumbed family each pair of triangles of index zero over a class of rectangles forms
a signed end: at large heights with the sign of the slices at the glued zeros, at small heights
with that sign in the turned space times the sign by which the turn carries the coordinates
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.isSignedEnd_upperEnds`: the pairs at large heights.
* `FloerTheory.RectangleSigns.isSignedEnd_lowerEnds`: the pairs at small heights.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable [Fact ((1 : ℝ≥0∞) ≤ 4)] {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {i j l o : Fin N} {J : Fin N → Fin N → D.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {P : ∀ {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o}, D.RectClass x y z v → Prop}
  {ς : ℝ → ℝ} {T a b : ℝ} {Jr : RectangleFields D.Surface D.d}
  (h : IsPlumbing Δ 4 i j l o J K₁ K₂ K₃ K₄ P ς T a b Jr)
  {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
  {k : D.RectClass x y z v} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e)
  {C : Set (Set ↥(rectangleModuli Jr k) × (↥(rectangleModuli Jr k) → ℝ))}
  {sgn : RectangleSignFunction D.Surface D.d} {τ : ℤ}

include hJ hij hjl hlo h

/-- **A pair of triangles of the first kind forms a signed end** of the class over which it lies,
directed by the sign of the slices at the glued zeros. -/
theorem isSignedEnd_upperEnds (hK₁ : Δ.IsRegularFamily 4 J i j l K₁)
    (hK₂ : Δ.IsRegularFamily 4 J i l o K₂)
    (t : UpperEnds D (D.indexSelection i j l o) k K₁ K₂) (hτ : τ = 1 ∨ τ = -1)
    (hgrow : IsHeightDirected (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      (rectangleModuli Jr k) C sgn)
    (hlaw : ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
      {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R : ℝ}
      {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)},
      IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 y.1 t.1.1.1 z.1 v.1 K₁ K₂
        t.1.2.1.2.1 t.1.2.2.2.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q →
      IsPlumbable R puncturedTriangle puncturedTriangle K₁ K₂ (J i l) →
      HasNeckSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr (rectangleModuli Jr k) sgn
        Φ₁ Φ₂ Ψ₁ Ψ₂ (fun S => rectangleFamily S K₁ K₂) (ρ / 2) Q τ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsSignedEnd C (neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1)
      t.1.2.1.2.1 t.1.2.2.2.1) τ := by
  have hil := hij.trans hjl
  have hio := hil.trans hlo
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hlarge : ∀ S > b / 2, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z := fun S hS z hz => by
    simpa using (h.large (2 * S) (by linarith)).2 z hz
  have hcoef := Δ.hasRectangleCoefficients hij.ne hjl.ne hlo.ne ![J i j, J j l, J l o, J i o]
    ![fun _ => 0, fun _ => 0, ς, fun _ => 0]
  obtain ⟨⟨p, ⟨⟨ψ, hψ⟩, u₁, hu₁⟩, ⟨⟨ψ', hψ'⟩, u₂, hu₂⟩⟩, hk⟩ := t
  exact isSignedEnd_neckEndSet Δ hij.ne hjl.ne hil.ne hlo.ne hio.ne (hJ i j) (hJ j l) (hJ i l)
    (hJ l o) (hJ i o) (F₁ := ⟨K₁, h.first⟩) (F₂ := ⟨K₂, h.second⟩) (by norm_num) (by norm_num)
    (Δ.hasTriangleFredholm hij.ne hjl.ne hil.ne (hJ i j) (hJ j l) (hJ i l) (by norm_num)
      (by norm_num) T)
    (Δ.hasTriangleFredholm hil.ne hlo.ne hio.ne (hJ i l) (hJ l o) (hJ i o) (by norm_num)
      (by norm_num) T)
    (Δ.hasTriangleFredholmIndex hij.ne hjl.ne hil.ne (hJ i j) (hJ j l) (hJ i l) (by norm_num)
      (by norm_num) T)
    (Δ.hasTriangleFredholmIndex hil.ne hlo.ne hio.ne (hJ i l) (hJ l o) (hJ i o) (by norm_num)
      (by norm_num) T)
    hP h.family hlarge hψ hψ' hk hu₁ hu₂ (hK₁.1 _ _ _ _ _ hu₁) (hK₂.1 _ _ _ _ _ hu₂) hτ
    (fun hQ hplumb => isDirectedNeck_of_readings Δ hcoef h.family.moved hlarge hQ hgrow
      (hlaw hQ hplumb)) he

/-- **A pair of triangles of the second kind forms a signed end** of the class over which it lies:
the sign of the slices at the glued zeros of the turned space times the sign by which the turn
carries the coordinates. -/
theorem isSignedEnd_lowerEnds (hK₃ : Δ.IsRegularFamily 4 J j l o K₃)
    (hK₄ : Δ.IsRegularFamily 4 J i j o K₄)
    (t : LowerEnds D (D.indexSelection i j l o) k K₃ K₄) (hτ : τ = 1 ∨ τ = -1)
    {C' : Set (Set ↥(rectangleModuli (turnedFamily Jr) (turnClass k)) ×
      (↥(rectangleModuli (turnedFamily Jr) (turnClass k)) → ℝ))} {ε : ℤ}
    (hC : CarriesCoordinates (turnHomeomorph k) C C' ε) (hε : ε = 1 ∨ ε = -1)
    (hgrow : IsHeightDirected (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
      (rectangleModuli (turnedFamily Jr) (turnClass k)) C' sgn)
    (hlaw : ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
      {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R R₀ B : ℝ}
      {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)},
      IsNeckPieces (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) y.1 z.1 t.1.1.1 v.1 x.1 K₃
        (rotateFamily (rotateFamily K₄)) t.1.2.1.2.1 (turnedUpperTriangle t.1.2.2.2.1) Φ₁ Φ₂ Ψ₁ Ψ₂
        V₁ V₂ W₁ W₂ ρ R Q →
      R + 1 ≤ R₀ → HasNeckCoefficients Q Φ₁ Φ₂ (fun S ζ => turnedFamily Jr (2 * S, ζ)) R₀ B →
      HasNeckSign (D.curve j) (D.curve l) (D.curve o) (D.curve i) (turnedFamily Jr)
        (rectangleModuli (turnedFamily Jr) (turnClass k)) sgn Φ₁ Φ₂ Ψ₁ Ψ₂
        (fun S ζ => turnedFamily Jr (2 * S, ζ)) (ρ / 2) Q τ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsSignedEnd C (lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1)
      t.1.2.1.2.1 (turnedUpperTriangle t.1.2.2.2.1)) (ε * τ) := by
  have hjo := hjl.trans hlo
  have hio := hij.trans hjo
  have hP : ∀ c, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] c) := fun c => by fin_cases c <;> exact hJ _ _
  have hcoef := Δ.hasRectangleCoefficients hjl.ne hlo.ne hio.ne'
    (turnedPaths ![J i j, J j l, J l o, J i o])
    (turnedShifts ![fun _ => 0, fun _ => 0, ς, fun _ => 0])
  obtain ⟨⟨p, ⟨⟨ψ, hψ⟩, U, hU⟩, ⟨⟨ψ', hψ'⟩, U', hU'⟩⟩, hk⟩ := t
  exact isSignedEnd_lowerNeckEndSet Δ hij.ne hjl.ne hjo.ne hlo.ne hio.ne (hJ i j) (hJ j l)
    (hJ j o) (hJ l o) (hJ i o) (F₃ := ⟨K₃, h.third⟩) (F₄ := ⟨K₄, h.fourth⟩) (by norm_num)
    (by norm_num)
    (Δ.hasTriangleFredholm hjl.ne hlo.ne hjo.ne (hJ j l) (hJ l o) (hJ j o) (by norm_num)
      (by norm_num) T)
    (Δ.hasTriangleFredholm hij.ne hjo.ne hio.ne (hJ i j) (hJ j o) (hJ i o) (by norm_num)
      (by norm_num) T)
    (Δ.hasTriangleFredholmIndex hjl.ne hlo.ne hjo.ne (hJ j l) (hJ l o) (hJ j o) (by norm_num)
      (by norm_num) T)
    (Δ.hasTriangleFredholmIndex hij.ne hjo.ne hio.ne (hJ i j) (hJ j o) (hJ i o) (by norm_num)
      (by norm_num) T)
    hP h.family h.pos (fun r h0 hr => (h.small r h0 hr.le).2.2) hψ hψ' hk hU hU'
    (hK₃.1 _ _ _ _ _ hU) (hK₄.1 _ _ _ _ _ hU') hC hε hτ
    (fun hQ hR₀ hB => isDirectedNeck_of_readings Δ hcoef h.family.moved.turned (TJ := 0)
      (fun _ _ _ _ => rfl) hQ hgrow (hlaw hQ hR₀ hB)) he

end FloerTheory.RectangleSigns

end
