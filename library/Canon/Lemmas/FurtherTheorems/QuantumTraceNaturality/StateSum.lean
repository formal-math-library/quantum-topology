/-
The quantum trace of a web cut along a diagonal.
-/
import Canon.Lemmas.QuantumTrace.SLn.FaceTorus
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem
import Canon.Lemmas.Skein.SplittingChain
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.QuantumTrace.SLn.Trace

/-!
# The state sum along a diagonal

Suppose that only two sides of the faces of a triangulated surface are glued, to the diagonal of a
square.  Cutting along the diagonal gives disjoint triangles, and in the torus of the faces the
quantum trace of a web is the sum of the quantum traces of its lifts to them.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.exists_triangles_sum_lifts`: the state sum.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t} [Fintype F]
  {lam : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The state sum.**  When only the two sides of the diagonal are glued, the quantum trace of a
web is, in the torus of the faces, the sum of the quantum traces of its lifts to disjoint
triangles. -/
theorem exists_triangles_sum_lifts (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (oD : Manifold.Orientation (𝓡∂ 2) D) (E₀ : Type t)
      (τ : IdealTriangulation D F E₀) (hτ : τ.IsSmooth (𝓡∂ 2) oD) (pr : D → S),
      (∀ f x, pr (τ.faceMap f x) = lam.faceMap f x) ∧
      Injective (fun p : F × Fin 3 => τ.side p.1 p.2) ∧
      IsCutMap pr (lam.edgeSet (lam.side f₁ k₁)) ∧
      ∀ W : FramedWeb (𝓡∂ 2) S n, (W.lifts pr).Nonempty →
        toFaceTorus n lam w (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) W)) =
          ∑ᶠ U ∈ W.lifts pr,
            toFaceTorus n τ w (Tr D oD F E₀ τ hτ (StatedSLnSkein.mk oD R (w ^ n) U)) := by
  obtain ⟨D, _, _, _, oD, τ, G, hτ, hG, hG', hid, he, -, hp, hq⟩ :=
    h.exists_selfGluing (p := (f₁, k₁)) (p' := (f₂, k₂)) (fun e => hf (congrArg Prod.fst e)) hd
  have hmap : ∀ f x, G.map (τ.faceMap f x) = lam.faceMap f x := fun f x => by
    rw [G.map_faceMap, hid]
    rfl
  have : Nonempty F := ⟨f₁⟩
  have hEG := G.isEdgeGluing hG hG' hτ.isPuncturedBordered
  obtain ⟨θ, hθ, -⟩ := hEG.existsUnique_isSLnSplittingHom hn (R := R) (w ^ n)
  have hj := hEG.isCutMap
  refine ⟨D, inferInstance, inferInstance, inferInstance, oD, Option E, τ, hτ, G.map, hmap,
    fun p q hpq => ?_, ?_, fun W hne => ?_⟩
  · have hne : ∀ r : F × Fin 3, r ≠ (f₁, k₁) → τ.side r.1 r.2 ≠ τ.side f₁ k₁ := fun r hr => by
      rw [hq r hr, hp]
      exact Option.some_ne_none _
    by_cases h1 : p = (f₁, k₁)
    · subst h1
      by_contra h2
      exact hne q (Ne.symm h2) hpq.symm
    · have h2 : q ≠ (f₁, k₁) := fun e => by
        subst e
        exact hne p h1 hpq
      have h3 := hpq
      simp only [hq p h1, hq q h2, Option.some.injEq] at h3
      rcases hbase p q h3 with h4 | h4 | h4
      · exact h4
      · exact absurd h4.1 h1
      · exact absurd h4.2 h2
  · have h1 := G.isCutMap hG hj.injective_mfderiv
    rwa [he, ← hp, ← G.side_faceMap, hid] at h1
  · have hcut := AlgHom.congr_fun (hTr.1 S D o oD F E _ lam τ h hτ _ _ G.map hmap θ hθ)
      (StatedSLnSkein.mk o R (w ^ n) W)
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at hcut
    rw [← toFaceTorus_comp_cutting lam τ w hmap, AlgHom.comp_apply, ← hcut, hθ.2 W hne]
    exact ((toFaceTorus n τ w).comp
      (Tr D oD F (Option E) τ hτ)).toRingHom.toAddMonoidHom.map_finsum_mem _ (hj.finite_lifts W)

end FurtherTheorems.QuantumTraceNaturality
