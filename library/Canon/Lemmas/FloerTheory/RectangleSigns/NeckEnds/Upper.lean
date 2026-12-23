/-
The signed end of two regular rigid triangles at large heights.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckEnds.GluedSections
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients

/-!
# The signed upper neck

For a family over rectangles plumbed at large heights from two families over triangles, two
regular triangles of index zero with a common vertex form an end of the class of their splice
directed by a sign, once that sign times a coordinate grows with the height at the glued zeros of
each choice of their pieces (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.isSignedEnd_neckEndSet`: the signed end.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles (IsSignedEnd)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {Jij Jjl Jil Jlo Jio : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}

/-- **A pair of regular rigid triangles forms a signed end at large heights.**

Route: the pieces of the two triangles, and the signed end of two pieces. -/
theorem isSignedEnd_neckEndSet (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJil : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jil)
    (hJlo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jlo)
    (hJio : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jio)
    {F₁ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T}
    {F₂ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred₁ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T p)
    (hfred₂ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T p)
    (hindex₁ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T p)
    (hindex₂ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T p)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {ς : ℝ → ℝ} {Jr : RectangleFields D.Surface D.d}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P ς Jr) {TJ : ℝ}
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S F₁.1 F₂.1 z)
    {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
    {k₁ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w}
    {k₂ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v}
    (hμ₁ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k₁ 0)
    (hμ₂ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) k₂ 0)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ y₂ v}
    (hk : spliceFirstPair k₁ k₂ = k)
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₁ : u₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₁.1 k₁)
    (hu₂ : u₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₂.1 k₂)
    (hreg₁ : IsRegularTriangle p F₁.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w u₁)
    (hreg₂ : IsRegularTriangle p F₂.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v u₂)
    {C : Set (Set ↥(rectangleModuli Jr k) × (↥(rectangleModuli Jr k) → ℝ))} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1)
    (hdir : ∀ {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {Ψ₁ Ψ₂}
      {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W₁ W₂} {ρ R : ℝ}
      {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (Fin 0 → ℝ)},
      IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁.1 F₂.1 u₁ u₂
        Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q →
      IsPlumbable R puncturedTriangle puncturedTriangle F₁.1 F₂.1 Jil →
      IsDirectedNeck C (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) Φ₁ Φ₂
        (fun S => rectangleFamily S F₁.1 F₂.1) (ρ / 2) Q σ)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    IsSignedEnd C (neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) u₁ u₂)
      σ := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hcoef₁ := Δ.hasTriangleCoefficients hij hjl Jij Jjl Jil T
  have hcoef₂ := Δ.hasTriangleCoefficients hil hlo Jil Jlo Jio T
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, Q, h, hplumb⟩ :=
    Δ.exists_neckPieces hij hjl hil hlo hio hJij hJjl hJil hJlo hJio hp hp' hcoef₁ hcoef₂ hfred₁
      hfred₂ hindex₁ hindex₂ hμ₁ hμ₂ hu₁ hu₂ hreg₁ hreg₂
  obtain ⟨hw₁, hk₁, -⟩ := id hu₁
  obtain ⟨hw₂, hk₂, -⟩ := id hu₂
  subst hk₁ hk₂
  obtain ⟨_, hab₁⟩ := hcoef₁.exists_const h.joined.fst F₁ 0
  obtain ⟨_, hab₂⟩ := hcoef₂.exists_const h.joined.snd F₂ 0
  exact isSignedEnd_neckEndSet_of_pieces Δ hij hjl hlo hio hp hp' hP hJr.moved
    (K := fun S => rectangleFamily S F₁.1 F₂.1) hJT h le_rfl (h.hasNeckCoefficients hplumb)
    ((eventually_gt_atTop R).mono fun S hS =>
      h.joined.contDiffOn_glue_coefficients hplumb hab₁ hab₂ hS)
    hw₁ hw₂ hk.symm hσ (hdir h hplumb) he

end FloerTheory.RectangleSigns

end
