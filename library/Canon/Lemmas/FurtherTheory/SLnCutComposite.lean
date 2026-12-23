/-
Composites of cuttings of triangulated surfaces.
-/
import Canon.Lemmas.QuantumTrace.SLn.TraceComposite

/-!
# Composites of cuttings

A composite of cuttings carries a triangulated surface to a surface over it with the same faces.
Every surface is cut in this way into disjoint triangles, and a quantum trace commutes with each
composite of cuttings.

## Main results

* `FurtherTheory.IsCutComposite`: composites of splitting homomorphisms along edges of the
  triangulations.
* `FurtherTheory.IsCutComposite.trace_comp`: a quantum trace commutes with them.
* `FurtherTheory.exists_isCutComposite_triangles`: every surface is cut into disjoint triangles.
-/

open scoped Manifold ContDiff
open Surface

universe u v t

noncomputable section

namespace FurtherTheory

open Skein

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ} {F : Type v}

/-- `θ` is a composite of splitting homomorphisms, each of a cut that keeps the faces, from the
triangulated surface `(S, lam)` to the triangulated surface `(D, τ)`, and `pr` is the composite of
the gluing maps; no cut gives the identity. -/
inductive IsCutComposite : ∀ {S D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} {oD : Manifold.Orientation (𝓡∂ 2) D} {E E₀ : Type t},
    IdealTriangulation S F E → IdealTriangulation D F E₀ → (D → S) →
      (StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n oD R (w ^ n)) → Prop
  | refl {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {E : Type t}
      (lam : IdealTriangulation S F E) :
      IsCutComposite lam lam id (AlgHom.id R (StatedSLnSkein n o R (w ^ n)))
  | cut {S S₁ D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
      [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
      {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {oD : Manifold.Orientation (𝓡∂ 2) D}
      {E E₁ E₀ : Type t} {lam : IdealTriangulation S F E} {lam₁ : IdealTriangulation S₁ F E₁}
      {τ : IdealTriangulation D F E₀} {a b : Set S₁} {q : S₁ → S} {p : D → S₁}
      {θ₁ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₁ R (w ^ n)}
      {θ : StatedSLnSkein n o₁ R (w ^ n) →ₐ[R] StatedSLnSkein n oD R (w ^ n)} :
      lam₁.IsSmooth (𝓡∂ 2) o₁ → (∀ f x, q (lam₁.faceMap f x) = lam.faceMap f x) →
      StatedSLnSkein.IsSplittingHom a b q θ₁ → IsCutComposite lam₁ τ p θ →
      IsCutComposite lam τ (q ∘ p) (θ.comp θ₁)

/-- A composite of cuttings carries every face to the same face. -/
theorem IsCutComposite.map_faceMap {S D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} {oD : Manifold.Orientation (𝓡∂ 2) D} {E E₀ : Type t}
    {lam : IdealTriangulation S F E} {τ : IdealTriangulation D F E₀} {p : D → S}
    {θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n oD R (w ^ n)}
    (h : IsCutComposite lam τ p θ) : ∀ f x, p (τ.faceMap f x) = lam.faceMap f x := by
  induction h with
  | refl lam => exact fun _ _ => rfl
  | cut _ hq _ _ ih => exact fun f x => (congrArg _ (ih f x)).trans (hq f x)

variable [Fintype F]

/-- A family of homomorphisms from the stated skein algebras to the tori. -/
abbrev TraceFamily (n : ℕ) (R : Type*) [CommRing R] (w : Rˣ) :=
  ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)

/-- A family that commutes with every cut commutes with every composite of cuts. -/
theorem IsCutComposite.trace_comp {Tr : TraceFamily.{u, v, t} n R w}
    (hTr : IsSLnQuantumTrace n w Tr) {S D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} {oD : Manifold.Orientation (𝓡∂ 2) D} {E E₀ : Type t}
    {lam : IdealTriangulation S F E} {τ : IdealTriangulation D F E₀} {p : D → S}
    {θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n oD R (w ^ n)}
    (hc : IsCutComposite lam τ p θ) :
    ∀ (h : lam.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) oD),
      (Tr D oD F E₀ τ hτ).comp θ =
        (FockGoncharovTorus.cutting w hc.map_faceMap n).comp (Tr S o F E lam h) := by
  induction hc with
  | refl lam =>
    intro h hτ
    rw [FockGoncharovTorus.cutting_eq_id, AlgHom.id_comp, AlgHom.comp_id]
  | cut h₁ hq hθ₁ hp ih =>
    intro h hτ
    rw [← AlgHom.comp_assoc, ih h₁ hτ, AlgHom.comp_assoc,
      hTr.1 _ _ _ _ _ _ _ _ _ h h₁ _ _ _ hq _ hθ₁, ← AlgHom.comp_assoc,
      FockGoncharovTorus.cutting_comp_cutting]

omit [Fintype F] in
/-- If splitting homomorphisms exist, every smoothly triangulated surface is cut into disjoint
triangles by a composite of cuttings. -/
theorem exists_isCutComposite_triangles
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀] (o : Manifold.Orientation (𝓡∂ 2) S)
      (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (a b : Set S₀) (pr : S₀ → S),
      IsPuncturedBordered o → IsEdgeGluing o₀ o a b pr →
      ∃ θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₀ R (w ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type t)
    (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ (D : Type u) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (oD : Manifold.Orientation (𝓡∂ 2) D) (E₀ : Type t)
      (τ : IdealTriangulation D F E₀) (_ : τ.IsSmooth (𝓡∂ 2) oD) (pr : D → S)
      (θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n oD R (w ^ n)),
      Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) ∧ IsCutComposite lam τ pr θ := by
  revert h
  intro h
  induction S, o, E, lam, h using
    Surface.IdealTriangulation.induction_selfGluing_faceMap_eq_id with
  | base S o E lam h hsep =>
    exact ⟨S, _, _, _, o, E, lam, h, id, _, hsep, .refl lam⟩
  | step S₁ S o₁ o E₁ E lam₁ lam h₁ h G hG hG' hid ih =>
    obtain ⟨D, _, _, _, oD, E₀, τ, hτ, pr, θ, hsep, key⟩ := ih
    have := lam₁.t2Space
    have hne : Nonempty F := by
      obtain ⟨f, -, -⟩ := lam₁.side_surjective G.edge₁
      exact ⟨f⟩
    have hmap : ∀ f x, G.map (lam₁.faceMap f x) = lam.faceMap f x := fun f x => by
      rw [G.map_faceMap, hid]
      rfl
    obtain ⟨θ₁, hθ₁⟩ := hsplit S S₁ o o₁ _ _ G.map h.isPuncturedBordered
      (G.isEdgeGluing hG hG' h₁.isPuncturedBordered)
    exact ⟨D, _, _, _, oD, E₀, τ, hτ, G.map ∘ pr, _, hsep, .cut h₁ hmap hθ₁ key⟩

end FurtherTheory

end
