/-
The composite of the halves of a trace arises from a cylinder when two tubes are joined.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.TubeJoin
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Caps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Proofs.Composite

/-!
# Joined tubes

Two three-manifolds are glued crosswise along copies of a surface.  The trace leads from one to the
other and back.  It arises from the cylinder over the first one, by joining two tubes.

## Main result

* `FurtherProofs.MonopoleKnot.TubeCut.isTubeJoin`: the theorem.
-/

open scoped ContDiff
open Manifold
open Manifold3 (IsMappingTorusMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

/-- **Joined tubes.**  The halves of a trace make up a cylinder whose tubes are joined. -/
theorem TubeCut.isTubeJoin {S Y Y' : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
    {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
    (hΨ : IsCrossing oS o o' u v Ψ)
    {K : FramedSlice} {oK : Manifold.Orientation (𝓡 3) K.Slice} (hK : K.metric.IsOriented oK)
    {q : S × ℝ → K.Slice} (hq : IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q)
    {e : K.Slice ≃ₜ S × Circle}
    (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * Real.pi * x))))
    {m n : ℕ} {N : Fin m → FramedSlice} {N' : Fin n → FramedSlice}
    {a : ∀ i, (N i).Slice → Y} (ha : IsDivision o a)
    {a' : ∀ i, (N' i).Slice → Y'} (ha' : IsDivision o' a') {J : Trace o o' u Ψ}
    {t : TubeCut o u K e} {L : Bordism (Fin.cons K N) (Fin.cons K N)} (hL : t.IsOuter a L)
    {W : Bordism N N'} {W' : Bordism N' N} (hW : J.IsPast a a' W) (hW' : J.IsFuture a a' W') :
    Bordism.IsTubeJoin W W' L := by
  have : Nonempty S := (inferInstance : Nonempty K.Slice).map fun y => (e y).1
  obtain ⟨X, j, j', f, hX, hf⟩ := Trace.exists_isComposite hΨ ha ha' hW hW'
  obtain ⟨C, R, l, l', c, g, hC, hR, hg⟩ := TubeCut.exists_isClosure_ring hΨ hK hq he ha hL J
  obtain ⟨C', R', k, k', g', hC', hg'⟩ := TubeCut.exists_isClosure_inner hΨ ha hL
  obtain ⟨X', c', f', hX', hf'⟩ := ha.exists_isCylinder t.isOriented
    (show 0 < far + 2 by linarith [SliceCrossing.Join.one_lt_far])
  exact ⟨⟨X, C, R, j, j', l, l', _, c, hX, hC, hf.isDiffeomorphism hg
    (fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩) fun _ => ⟨0, le_rfl, fun _ _ => rfl⟩, hR⟩,
    X', C', R', k, k', _, c', hX', hC', hf'.isDiffeomorphism hg'
    (fun _ => ⟨0, le_rfl, fun p _ => Prod.ext (sub_sub _ _ _).symm rfl⟩)
    fun _ => ⟨0, le_rfl, fun p _ => Prod.ext (add_assoc _ _ _).symm rfl⟩⟩

end FurtherProofs.MonopoleKnot
