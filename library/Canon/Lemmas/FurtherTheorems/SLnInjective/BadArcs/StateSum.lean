/-
The quantum trace of a web cut along all interior edges.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.StateSum
import Canon.Lemmas.QuantumTrace.SLn.CutTraceExistence
import Canon.Lemmas.QuantumTrace.SLn.FaceTorus
import Canon.Lemmas.Skein.SLnCut.SplittingTheorem

/-!
# The state sum over the disjoint triangles

Cutting a triangulated surface along all interior edges gives disjoint triangles.  In the torus of
the faces the quantum trace of a web transverse to the interior edges is the sum of the quantum
traces of its lifts to the triangles.

## Main results

* `FurtherTheorems.SLnInjective.exists_triangles_sum_lifts`: the state sum.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein SLnTriangle

/-- The only lift of a web along the identity is the web. -/
theorem lifts_id {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} (W : FramedWeb (𝓡∂ 2) S n) : W.lifts id = {W} := by
  have hpre : ∀ A : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      tangentPairMap (Prod.map id (id : ℝ → ℝ)) ⁻¹' A = A := fun A => by
    have h : tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map id (id : ℝ → ℝ) : S × ℝ → S × ℝ) = id := by
      funext ⟨q, v, w⟩
      simp only [Prod.map_id, tangentPairMap, mfderiv_id]
      rfl
    rw [h, preimage_id]
  ext U
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    refine FramedWeb.ext (h1.trans (hpre _)) (by simpa using h2)
      (funext fun k => Set.ext fun p => ?_)
    exact ⟨fun hp => (h3 k p (U.states_subset hp).2).1 hp,
      fun hp => (h3 k p (W.states_subset hp).2).2 hp⟩
  · rintro rfl
    exact ⟨(hpre _).symm, by simp, fun _ _ _ => Iff.rfl, fun k x y h e => by
      obtain rfl : x = y := e
      exact Iff.rfl⟩

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}

/-- **The state sum.**  Over every smoothly triangulated surface lie disjoint triangles with the
same faces such that in the torus of the faces the quantum trace of a web transverse to the interior
edges is the sum of the quantum traces of its lifts. -/
theorem exists_triangles_sum_lifts (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr) {F : Type v}
    [Fintype F] (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type t)
    (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (oD : Manifold.Orientation (𝓡∂ 2) D) (E₀ : Type t)
      (τ : IdealTriangulation D F E₀) (hτ : τ.IsSmooth (𝓡∂ 2) oD) (pr : D → S),
      (∀ f x, pr (τ.faceMap f x) = lam.faceMap f x) ∧
      Injective (fun p : F × Fin 3 => τ.side p.1 p.2) ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ pr ∧ oD.Preserves o pr ∧
      ∀ W : FramedWeb (𝓡∂ 2) S n, W.IsTransverse lam.interiorEdgeSet →
        toFaceTorus n lam w (Tr S o F E lam h (StatedSLnSkein.mk o R (w ^ n) W)) =
          ∑ᶠ U ∈ W.lifts pr,
            toFaceTorus n τ w (Tr D oD F E₀ τ hτ (StatedSLnSkein.mk oD R (w ^ n) U)) := by
  revert h
  intro h
  induction S, o, E, lam, h using induction_selfGluing_faceMap_eq_id with
  | base S o E lam h hsep =>
    exact ⟨S, inferInstance, inferInstance, inferInstance, o, E, lam, h, id, fun _ _ => rfl, hsep,
      contMDiff_id, o.preserves_diffeomorph_refl, fun W _ => by rw [lifts_id, finsum_mem_singleton]⟩
  | step S₁ S o₁ o E₁ E lam₁ lam h₁ h G hG hG' hid ih =>
    obtain ⟨D, _, _, _, oD, E₀, τ, hτ, pr', hpr', hsep, hsm', hpres', hsum⟩ := ih
    have := lam₁.t2Space
    have hne : Nonempty F := ⟨(lam₁.side_surjective G.edge₁).choose⟩
    have hmap : ∀ f x, G.map (lam₁.faceMap f x) = lam.faceMap f x := fun f x => by
      rw [G.map_faceMap, hid]
      rfl
    have hg := G.isEdgeGluing hG hG' h₁.isPuncturedBordered
    refine ⟨D, _, _, _, oD, E₀, τ, hτ, G.map ∘ pr', fun f x => by rw [comp_apply, hpr', hmap], hsep,
      hG.comp hsm', hG'.comp hpres' (hG.mdifferentiable (by simp)) (hsm'.mdifferentiable (by simp)),
      fun W hW => ?_⟩
    obtain ⟨θ, hθ, -⟩ := hg.existsUnique_isSLnSplittingHom hn (R := R) (w ^ n)
    have hne₁ := lifts_nonempty_of_isEdgeGluing hg hmap (by omega) hW
    have hcut := AlgHom.congr_fun (hTr.1 S S₁ o o₁ F E E₁ lam lam₁ h h₁ _ _ G.map hmap θ hθ)
      (StatedSLnSkein.mk o R (w ^ n) W)
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at hcut
    rw [← toFaceTorus_comp_cutting lam lam₁ w hmap, AlgHom.comp_apply, ← hcut, hθ.2 W hne₁,
      FramedWeb.finsum_lifts_comp hg.isCutMap (isCutMap_of_faceMap hsep hsm' hpres' hpr') hne₁]
    refine (((toFaceTorus n lam₁ w).comp
      (Tr S₁ o₁ F E₁ lam₁ h₁)).toRingHom.toAddMonoidHom.map_finsum_mem _
        (hg.isCutMap.finite_lifts W)).trans (finsum_mem_congr rfl fun U₁ hU₁ => ?_)
    exact hsum U₁ (isTransverse_of_mem_lifts_of_isEdgeGluing hg hmap hW hU₁)

end FurtherTheorems.SLnInjective
