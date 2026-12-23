/-
3-manifolds which are cut along two parallel copies of a surface and glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RegluingExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Stretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Parallel copies of a surface

A collar of a surface in a closed oriented 3-manifold contains collars of two parallel copies of the
surface.  The manifold can be cut along these copies and glued again crosswise.

## Main result

* `FurtherProofs.MonopoleKnot.exists_isCrossing_parallel`: the new manifold.
-/

open scoped Manifold ContDiff
open Set Manifold Topology
open Manifold3 (realLine)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Join

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y} {w : S × ℝ → Y}

/-- **Two parallel copies of a surface**, in the heights `0` and `1` of a collar, can be cut and
glued crosswise. -/
theorem exists_isCrossing_parallel (hw : IsOpenEmbedding w)
    (hw' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ w)
    (ho : (oS.prod realLine).Preserves o w) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y')
      (_ : IsManifold (𝓡 3) ∞ Y') (_ : T2Space Y') (o' : Manifold.Orientation (𝓡 3) Y')
      (u : (S ⊕ S) × ℝ → Y) (v : (S ⊕ S) × ℝ → Y') (Ψ : Y ≃ Y') (a : ℝ → ℝ),
      IsCrossing oS o o' u v Ψ ∧ Continuous a ∧ StrictMono a ∧ a 0 = 0 ∧
        ∀ b s t, u (copy b s, t) = w (s, a t + bif b then 0 else 1) := by
  -- the collars of the copies
  have hc {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hd : ∀ t, 0 < deriv a t) :
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : S × ℝ => w (p.1, a p.2)) ∧
        (oS.prod realLine).Preserves o fun p : S × ℝ => w (p.1, a p.2) := by
    have h := isLocalDiffeomorph_stretch (.refl (𝓡 2) S ∞) ha hd
    exact ⟨isLocalDiffeomorph_comp_stretch hw' (.refl (𝓡 2) S ∞) ha hd, fun p => (ho _).comp
      (preserves_stretch (f := .refl (𝓡 2) S ∞) oS.preservesAt_id ha hd p)
      ((hw' _).contMDiffAt.mdifferentiableAt (by simp))
      ((h p).contMDiffAt.mdifferentiableAt (by simp))⟩
  obtain ⟨a, ha, hd, h0, hlt⟩ := exists_short
  have hm : StrictMono a := strictMono_of_deriv_pos hd
  obtain ⟨h₁, ho₁⟩ := hc ha hd
  obtain ⟨h₂, ho₂⟩ := hc (ha.add (contDiff_const (c := 1))) fun t => by simpa using hd t
  -- they are the collar of a surface with two parts
  have hl (p : S × ℝ) : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map Sum.inl id : S × ℝ → (S ⊕ S) × ℝ) p :=
    (isLocalDiffeomorphAt_inl p.1).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.2)
  have hr (p : S × ℝ) : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map Sum.inr id : S × ℝ → (S ⊕ S) × ℝ) p :=
    (isLocalDiffeomorphAt_inr p.1).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph p.2)
  let u : (S ⊕ S) × ℝ → Y := fun q =>
    q.1.elim (fun s => w (s, a q.2)) fun s => w (s, a q.2 + 1)
  have hus : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u := by
    rintro ⟨p | p, t⟩
    · exact isLocalDiffeomorphAt_of_comp_right (j := Prod.map Sum.inl id) (hl (p, t)) (h₁ (p, t))
    · exact isLocalDiffeomorphAt_of_comp_right (j := Prod.map Sum.inr id) (hr (p, t)) (h₂ (p, t))
  have hud : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) u := hus.contMDiff.mdifferentiable (by simp)
  have huo : ((oS.sum oS).prod realLine).Preserves o u := by
    rintro ⟨p | p, t⟩
    · exact .of_comp_right (j := Prod.map Sum.inl id) (w := (p, t))
        ((Orientation.preserves_inl oS oS).prodMap realLine.preservesAt_id
          ((ContMDiff.inl (n := 1)).mdifferentiable (by simp)) mdifferentiable_id (p, t))
        (ho₁ (p, t)) (hud _) ((hl (p, t)).contMDiffAt.mdifferentiableAt (by simp))
    · exact .of_comp_right (j := Prod.map Sum.inr id) (w := (p, t))
        ((Orientation.preserves_inr oS oS).prodMap realLine.preservesAt_id
          ((ContMDiff.inr (n := 1)).mdifferentiable (by simp)) mdifferentiable_id (p, t))
        (ho₂ (p, t)) (hud _) ((hr (p, t)).contMDiffAt.mdifferentiableAt (by simp))
  have hne (t t' : ℝ) : a t ≠ a t' + 1 := fun h => by
    linarith [abs_lt.1 (hlt t), abs_lt.1 (hlt t')]
  have hu : IsOpenEmbedding u := hus.isLocalHomeomorph.isOpenEmbedding_of_injective fun q q' h => by
    obtain ⟨p | p, t⟩ := q <;> obtain ⟨p' | p', t'⟩ := q' <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hw.injective h)
    · exact Prod.ext (congrArg Sum.inl h1) (hm.injective h2)
    · exact (hne t t' h2).elim
    · exact (hne t' t h2.symm).elim
    · exact Prod.ext (congrArg Sum.inr h1) (hm.injective (add_right_cancel h2))
  obtain ⟨Y', _, _, _, o', v, Ψ, hT, -, h⟩ := exists_isSmoothlyReglued (oS.sum oS) o hu hus huo
    (f := .sumComm (𝓡 2) S ∞ S) (Orientation.preserves_sumSwap oS oS)
  refine ⟨Y', inferInstance, inferInstance, inferInstance, hT, o', u, v, Ψ, a,
    ⟨h.toIsReglued, h₁, h₂, fun p => (hl p).comp (𝓡 3) Y' (h.isLocalDiffeomorph_target _),
      fun p => (hr p).comp (𝓡 3) Y' (h.isLocalDiffeomorph_target _), h.isLocalDiffeomorphAt,
      ho₁, ho₂, h.preservesAt⟩, ha.continuous, hm, h0, fun b s t => ?_⟩
  cases b
  · rfl
  · exact congrArg (fun r => w (s, r)) (add_zero _).symm

end FurtherProofs.MonopoleKnot
