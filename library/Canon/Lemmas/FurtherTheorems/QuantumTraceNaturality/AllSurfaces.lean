/-
From triangulations whose only glued sides are those of the diagonal to all triangulations.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlipPairs
import Canon.Lemmas.QuantumTrace.Flip.CutExchange
import Canon.Lemmas.QuantumTrace.SLn.TraceUnique
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem

/-!
# The traces before and after a diagonal exchange: from the square to all surfaces

Cutting along an edge other than the diagonal of the square changes neither of the two quantum
traces of an element in the torus of the faces.  So a property of these pairs of values holds for
all triangulations if it holds when only the two sides of the diagonal are glued.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.trace_pair_mem`.
-/

open scoped Manifold ContDiff
open Set Function Surface Skein SLnTriangle FurtherTheorems.SLnNaturality

universe u v t

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}

/-- **From the square to all surfaces.**  If the pair of traces of every element, after and before a
diagonal exchange, lies in the set `A` whenever only the two sides of the diagonal are glued, then
it does for all triangulations. -/
theorem trace_pair_mem (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr) {F : Type v} [Fintype F]
    [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    {A : Set (QuantumTorus R w (faceForm n F) × QuantumTorus R w (faceForm n F))}
    (base : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type t)
      (lam : IdealTriangulation S F E) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
      (h : lam.IsSmooth (𝓡∂ 2) o) (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o),
      (∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
        (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) →
      ∀ x, (toFaceTorus n (lam.diagonalExchange hf hd) w
          (Tr S o F E (lam.diagonalExchange hf hd) h' x),
        toFaceTorus n lam w (Tr S o F E lam h x)) ∈ A)
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {E : Type t}
    {lam : IdealTriangulation S F E} (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o)
    (x : StatedSLnSkein n o R (w ^ n)) :
    (toFaceTorus n (lam.diagonalExchange hf hd) w (Tr S o F E (lam.diagonalExchange hf hd) h' x),
      toFaceTorus n lam w (Tr S o F E lam h x)) ∈ A := by
  revert x
  refine IdealTriangulation.induction_selfGluing_diagonalExchange hf
    (P := fun S _ _ _ o E lam hd h h' => ∀ x, (toFaceTorus n (lam.diagonalExchange hf hd) w
      (Tr S o F E (lam.diagonalExchange hf hd) h' x), toFaceTorus n lam w (Tr S o F E lam h x)) ∈ A)
    base ?_ S o E lam hd h h'
  intro S₁ S _ _ _ _ _ _ o₁ o E₁ E lam₁ lam hd₁ hd h₁ h₁' h h' G G' hG hG' hmap hid hid' _ _ _ _ _
    ih x
  have := lam₁.t2Space
  have : Nonempty F := ⟨f₁⟩
  obtain ⟨θ, hθ, -⟩ := (G.isEdgeGluing hG hG' h₁.isPuncturedBordered).existsUnique_isSLnSplittingHom
    (R := R) hn (w ^ n)
  have key : ∀ {lam₁ : IdealTriangulation S₁ F E₁} {lam : IdealTriangulation S F E}
      (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
      (_ : ∀ f x, G.map (lam₁.faceMap f x) = lam.faceMap f x),
      toFaceTorus n lam w (Tr S o F E lam h x) =
        toFaceTorus n lam₁ w (Tr S₁ o₁ F E₁ lam₁ h₁ (θ x)) := fun {lam₁ lam} h₁ h hpr => by
    have e := AlgHom.congr_fun (hTr.1 S S₁ o o₁ F E E₁ lam lam₁ h h₁ _ _ G.map hpr θ hθ) x
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at e
    rw [e, ← toFaceTorus_comp_cutting lam lam₁ w hpr]
    rfl
  rw [key h₁ h fun f x => by rw [G.map_faceMap, hid]; rfl,
    key h₁' h' fun f x => by rw [← hmap, G'.map_faceMap, hid']; rfl]
  exact ih (θ x)

end FurtherTheorems.QuantumTraceNaturality
