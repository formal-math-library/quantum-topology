/-
Two 3-manifolds can be cut along a surface each and glued crosswise.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RegluingExists

/-!
# Existence of crosswise gluings

Two closed oriented 3-manifolds with smooth collars of one surface are one manifold with a collar of
two copies of the surface.  It is cut along the middle of the collar and glued again after the
exchange of the two copies.

## Main result

* `FurtherProofs.InstantonKnot.exists_isCrossGluing`: the manifold glued crosswise.
-/

open scoped Manifold ContDiff
open Set Topology Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Y₁ Y₂ : Type} [TopologicalSpace Y₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁] [TopologicalSpace Y₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]

/-- **Two closed oriented 3-manifolds** can be cut along collars of one surface and glued
crosswise. -/
theorem exists_isCrossGluing [CompactSpace S] [T2Space S] [T2Space Y₁] [CompactSpace Y₁]
    [T2Space Y₂] [CompactSpace Y₂] (oS : Manifold.Orientation (𝓡 2) S)
    (o₁ : Manifold.Orientation (𝓡 3) Y₁) (o₂ : Manifold.Orientation (𝓡 3) Y₂) {u₁ : S × ℝ → Y₁}
    {u₂ : S × ℝ → Y₂} (h₁ : IsOpenEmbedding u₁) (h₂ : IsOpenEmbedding u₂)
    (hs₁ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u₁)
    (hs₂ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u₂)
    (ho₁ : (oS.prod Manifold3.realLine).Preserves o₁ u₁)
    (ho₂ : (oS.prod Manifold3.realLine).Preserves o₂ u₂) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (oZ : Manifold.Orientation (𝓡 3) Z) (v₁ v₂ : S × ℝ → Z)
      (Ψ : Y₁ ⊕ Y₂ ≃ Z), T2Space Z ∧ CompactSpace Z ∧ IsCrossGluing o₁ o₂ oZ u₁ u₂ v₁ v₂ Ψ := by
  -- the inclusions of the two copies of the collar
  have hl (p : S × ℝ) : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map Sum.inl id : S × ℝ → (S ⊕ S) × ℝ) p :=
    (isLocalDiffeomorphAt_inl p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.2)
  have hr (p : S × ℝ) : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map Sum.inr id : S × ℝ → (S ⊕ S) × ℝ) p :=
    (isLocalDiffeomorphAt_inr p.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.2)
  let U : (S ⊕ S) × ℝ → Y₁ ⊕ Y₂ :=
    fun q => Sum.map (fun p => u₁ (p, q.2)) (fun p => u₂ (p, q.2)) q.1
  have hUs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ U := by
    rintro ⟨p | p, t⟩
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map Sum.inl id) (w := (p, t))
        (hl (p, t)) (isLocalDiffeomorphAt_inl_comp_iff.2 (hs₁ (p, t)))
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map Sum.inr id) (w := (p, t))
        (hr (p, t)) (isLocalDiffeomorphAt_inr_comp_iff.2 (hs₂ (p, t)))
  have hU : IsOpenEmbedding U := hUs.isLocalHomeomorph.isOpenEmbedding_of_injective fun q q' h => by
    obtain ⟨p | p, t⟩ := q <;> obtain ⟨p' | p', t'⟩ := q'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₁.injective (Sum.inl_injective h))
      rfl
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₂.injective (Sum.inr_injective h))
      rfl
  have hUd : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) U := hUs.contMDiff.mdifferentiable (by simp)
  have hUo : ((oS.sum oS).prod Manifold3.realLine).Preserves (o₁.sum o₂) U := by
    rintro ⟨p | p, t⟩
    · exact .of_comp_right (j := Prod.map Sum.inl id) (w := (p, t))
        ((Manifold.Orientation.preserves_inl oS oS).prodMap Manifold3.realLine.preservesAt_id
          ((ContMDiff.inl (n := 1)).mdifferentiable (by simp)) mdifferentiable_id (p, t))
        ((Manifold.Orientation.preserves_inl_comp_iff o₁ o₂ _ u₁).2 ho₁ (p, t)) (hUd _)
        ((hl (p, t)).contMDiffAt.mdifferentiableAt (by simp))
    · exact .of_comp_right (j := Prod.map Sum.inr id) (w := (p, t))
        ((Manifold.Orientation.preserves_inr oS oS).prodMap Manifold3.realLine.preservesAt_id
          ((ContMDiff.inr (n := 1)).mdifferentiable (by simp)) mdifferentiable_id (p, t))
        ((Manifold.Orientation.preserves_inr_comp_iff o₁ o₂ _ u₂).2 ho₂ (p, t)) (hUd _)
        ((hr (p, t)).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨Z, _, _, _, oZ, v, Ψ, hT, hc, h⟩ := exists_isSmoothlyReglued (oS.sum oS) (o₁.sum o₂) hU
    hUs hUo (f := Diffeomorph.sumComm (𝓡 2) S ∞ S) (Manifold.Orientation.preserves_sumSwap oS oS)
  have h1 (y : Y₁) (hy : y ∉ range fun p => u₁ (p, 0)) : Sum.inl y ∉ range fun p => U (p, 0) := by
    rintro ⟨p | p, hp⟩
    · exact hy ⟨p, Sum.inl_injective hp⟩
    · exact Sum.inr_ne_inl hp
  have h2 (y : Y₂) (hy : y ∉ range fun p => u₂ (p, 0)) : Sum.inr y ∉ range fun p => U (p, 0) := by
    rintro ⟨p | p, hp⟩
    · exact Sum.inl_ne_inr hp
    · exact hy ⟨p, Sum.inr_injective hp⟩
  refine ⟨Z, inferInstance, inferInstance, inferInstance, oZ, fun p => v (Sum.inl p.1, p.2),
    fun p => v (Sum.inr p.1, p.2), Ψ, hT, hc, ?_, hs₁, hs₂,
    fun p => (hl p).comp (𝓡 3) Z (h.isLocalDiffeomorph_target _),
    fun p => (hr p).comp (𝓡 3) Z (h.isLocalDiffeomorph_target _),
    fun y hy => isLocalDiffeomorphAt_comp_inl_iff.2 (h.isLocalDiffeomorphAt _ (h1 y hy)),
    fun y hy => isLocalDiffeomorphAt_comp_inr_iff.2 (h.isLocalDiffeomorphAt _ (h2 y hy)),
    fun y hy => (Manifold.Orientation.preservesAt_comp_inl_iff o₁ o₂ oZ Ψ y).2
      (h.preservesAt _ (h1 y hy)),
    fun y hy => (Manifold.Orientation.preservesAt_comp_inr_iff o₁ o₂ oZ Ψ y).2
      (h.preservesAt _ (h2 y hy))⟩
  have h3 : (fun q : (S ⊕ S) × ℝ =>
      Sum.elim (fun p => v (Sum.inl p, q.2)) (fun p => v (Sum.inr p, q.2)) q.1) = v := by
    funext q
    obtain ⟨p | p, t⟩ := q <;> rfl
  exact (congrArg (IsReglued U · (Homeomorph.sumComm S S) Ψ) h3).mpr h.toIsReglued

end FurtherProofs.InstantonKnot
