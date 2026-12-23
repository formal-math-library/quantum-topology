/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.ProductsAlong
import Canon.Lemmas.FurtherNotions.SurfaceComponents.TubeImage
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull

/-!
# Images of classes along tubes for another group

Images along a tube restrict to another group.

## Main results

* `FurtherNotions.SurfaceComponents.IsStableTubeImage.along`: the restriction.
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle Topology

namespace FurtherNotions.SurfaceComponents

variable {Γ G Y X V W H A P : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace A] [MulAction G A] [TopologicalSpace P] [MulAction G P]
  {α : CompactOperatorBundle G Y H A} {τ : CompactOperatorBundle G X H P}
  {j : EquivariantMap G (Y × V) (X × W)} {hj : IsOpenEmbedding j.1} {a : ScalarK G V}
  {b : ScalarK G W} {x y}

/-- **Images along a tube for another group.** -/
theorem IsTubeImage.along (h : IsTubeImage α τ hj a b x y) (φ : Γ →ₜ* G)
    {j' : EquivariantMap Γ (Along φ Y × Along φ V) (Along φ X × Along φ W)}
    (hj' : IsOpenEmbedding j'.1)
    (hjj' : ∀ q, j'.1 q = (Along.mk φ (j.1 (q.1.out, q.2.out)).1,
      Along.mk φ (j.1 (q.1.out, q.2.out)).2)) :
    IsTubeImage (α.along φ) (τ.along φ) hj'
      (scalarPull (W := Along φ V) (v := Along.out) (map_continuous φ) isProperMap_id
        (fun _ _ => rfl) a)
      (scalarPull (W := Along φ W) (v := Along.out) (map_continuous φ) isProperMap_id
        (fun _ _ => rfl) b) (α.alongK0 φ x) (τ.alongK0 φ y) := by
  obtain ⟨F, hF, u, hu, hv⟩ := h
  let F' : Along φ A × Along φ V → Along φ P × Along φ W := fun q =>
    (Along.mk φ (F (q.1.out, q.2.out)).1, Along.mk φ (F (q.1.out, q.2.out)).2)
  have hF' : IsBundleMap ((α.along φ).prodSpace (Along φ V)) ((τ.along φ).prodSpace (Along φ W))
      j'.1 F' :=
    { continuous_map := hF.continuous_map
      proj_map := fun q => (hF.proj_map (q.1.out, q.2.out)).trans
        (hjj' (((α.along φ).prodSpace (Along φ V)).proj q)).symm
      map_act := fun q u => hF.map_act (q.1.out, q.2.out) u
      map_smul := fun g q => hF.map_smul (φ g) (q.1.out, q.2.out) }
  have hα := α.isBundleMapAlong_along φ
  have hτ := τ.isBundleMapAlong_along φ
  have hv' : IsProperMap (Along.out : Along φ V → V) := isProperMap_id
  have hw' : IsProperMap (Along.out : Along φ W → W) := isProperMap_id
  have hα' := hα.prodSpace (W := Along φ V) (v := Along.out) hv'.continuous fun _ _ => rfl
  have hτ' := hτ.prodSpace (W := Along φ W) (v := Along.out) hw'.continuous fun _ _ => rfl
  have hp := isProduct_pullClass (map_continuous φ) hτ isProperMap_id hw' (fun _ _ => rfl) hv
  have h := IsBundleMapAlong.pullClass_push hτ' (isProperMap_id.prodMap hw') (map_continuous φ) hα'
    (isProperMap_id.prodMap hv') hF hj hF' hj' (fun _ => rfl)
    (fun q ⟨r, hr⟩ => ⟨(Along.mk φ r.1, Along.mk φ r.2), (hjj' _).trans hr⟩) u
  rw [← pullClass_along, ← pullClass_along]
  exact ⟨F', hF', _,
    isProduct_pullClass (map_continuous φ) hα isProperMap_id hv' (fun _ _ => rfl) hu, h ▸ hp⟩

/-- **Images along a tube after multiplication, for another group.** -/
theorem IsStableTubeImage.along (h : IsStableTubeImage α τ hj a b x y) (φ : Γ →ₜ* G)
    {j' : EquivariantMap Γ (Along φ Y × Along φ V) (Along φ X × Along φ W)}
    (hj' : IsOpenEmbedding j'.1)
    (hjj' : ∀ q, j'.1 q = (Along.mk φ (j.1 (q.1.out, q.2.out)).1,
      Along.mk φ (j.1 (q.1.out, q.2.out)).2)) :
    IsStableTubeImage (α.along φ) (τ.along φ) hj'
      (scalarPull (W := Along φ V) (v := Along.out) (map_continuous φ) isProperMap_id
        (fun _ _ => rfl) a)
      (scalarPull (W := Along φ W) (v := Along.out) (map_continuous φ) isProperMap_id
        (fun _ _ => rfl) b) (α.alongK0 φ x) (τ.alongK0 φ y) := by
  obtain ⟨Q, _, _, σ, c, A', _, _, α', μ, x', P', _, _, τ', ν, y', hc, hx, hy, h⟩ := h
  let e : EquivariantMap Γ (WithTrivialAction Γ PUnit.{1})
      (Along φ (WithTrivialAction G PUnit.{1})) :=
    ⟨⟨fun _ => default, continuous_const⟩, fun _ _ => Subsingleton.elim _ _⟩
  have hσ := σ.isBundleMapAlong_pullback φ e
  have hpt := isProperMap_of_unique fun x => (e.1 x).out
  have hpt' : ∀ {Z : Type} [TopologicalSpace Z] [MulAction Γ Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap Γ (Z × WithTrivialAction Γ PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  refine ⟨_, _, _, (σ.along φ).pullback e, hσ.pullClass hpt (map_continuous φ) c, _, _, _,
    α'.along φ, μ.along (α.isBundleMapAlong_along φ) hσ fun _ => rfl, α'.alongK0 φ x', _, _, _,
    τ'.along φ, ν.along (τ.isBundleMapAlong_along φ) hσ fun _ => rfl, τ'.alongK0 φ y',
    hc.pullClass hσ hpt (map_continuous φ), ?_, ?_, h.along φ hj' hjj'⟩
  · rw [← pullClass_along, ← pullClass_along]
    exact hx.pullClass (map_continuous φ) (α.isBundleMapAlong_along φ) isProperMap_id hσ hpt
      (α'.isBundleMapAlong_along φ) isProperMap_id hpt' rfl rfl fun _ _ => rfl
  · rw [← pullClass_along, ← pullClass_along]
    exact hy.pullClass (map_continuous φ) (τ.isBundleMapAlong_along φ) isProperMap_id hσ hpt
      (τ'.isBundleMapAlong_along φ) isProperMap_id hpt' rfl rfl fun _ _ => rfl

end FurtherNotions.SurfaceComponents
