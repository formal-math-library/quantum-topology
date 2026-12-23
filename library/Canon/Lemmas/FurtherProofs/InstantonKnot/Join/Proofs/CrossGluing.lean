/-
Crosswise gluings of two manifolds are crossings.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing

/-!
# Crosswise gluings as crossings

The sum of the two manifolds of a crosswise gluing is cut along two copies of the surface and glued
crosswise.  If the surface is connected, one of its orientations agrees with the collar in the first
manifold; it agrees with the other collars, as the new collars lead from one manifold to the other.

## Main result

* `FurtherProofs.InstantonKnot.IsCrossGluing.exists_isCrossing`
-/

open scoped Manifold ContDiff
open Set Topology Manifold
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

variable {S Y Y₁ Y₂ Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
  [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]

/-- On a connected cylinder a local diffeomorphism keeps the orientation if it does so somewhere. -/
private theorem preserves_of_preservesAt [IsManifold (𝓡 2) ∞ S] [ConnectedSpace S]
    {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y} {f : S × ℝ → Y}
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f) {p : S × ℝ}
    (hp : (oS.prod realLine).PreservesAt o f p) : (oS.prod realLine).Preserves o f := fun _ =>
  hp.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun q _ => hf q) trivial trivial

namespace IsCrossGluing

variable {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
  {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z}
  {Ψ : Y₁ ⊕ Y₂ ≃ Z}

/-- The collar in the first manifold is an embedding. -/
theorem isOpenEmbedding_left (h : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) : IsOpenEmbedding u₁ := by
  have h1 := h.isLocalDiffeomorph_left
  refine .of_continuous_injective_isOpenMap h1.contMDiff.continuous (fun p q hpq => ?_) h1.isOpenMap
  have h2 := h.isReglued.isOpenEmbedding_source.injective
    (a₁ := (.inl p.1, p.2)) (a₂ := (.inl q.1, q.2)) (congrArg Sum.inl hpq)
  exact Prod.ext (Sum.inl_injective (Prod.ext_iff.1 h2).1) (Prod.ext_iff.1 h2).2

/-- The collar in the second manifold is an embedding. -/
theorem isOpenEmbedding_right (h : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) : IsOpenEmbedding u₂ := by
  have h1 := h.isLocalDiffeomorph_right
  refine .of_continuous_injective_isOpenMap h1.contMDiff.continuous (fun p q hpq => ?_) h1.isOpenMap
  have h2 := h.isReglued.isOpenEmbedding_source.injective
    (a₁ := (.inr p.1, p.2)) (a₂ := (.inr q.1, q.2)) (congrArg Sum.inr hpq)
  exact Prod.ext (Sum.inr_injective (Prod.ext_iff.1 h2).1) (Prod.ext_iff.1 h2).2

/-- **A crosswise gluing is a crossing** for one of the orientations of the surface. -/
theorem exists_isCrossing [IsManifold (𝓡 2) ∞ S] [ConnectedSpace S]
    (h : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) :
    ∃ oS : Manifold.Orientation (𝓡 2) S, IsCrossing oS (o₁.sum o₂) o
      (fun q => Sum.map (fun p => u₁ (p, q.2)) (fun p => u₂ (p, q.2)) q.1)
      (fun q => Sum.elim (fun p => v₁ (p, q.2)) (fun p => v₂ (p, q.2)) q.1) Ψ := by
  obtain ⟨oS, hoS⟩ : ∃ oS : Manifold.Orientation (𝓡 2) S, (oS.prod realLine).Preserves o₁ u₁ := by
    obtain ⟨oS, -⟩ := exists_orientation_of_collar o₁ h.isLocalDiffeomorph_left
    obtain h1 | h1 := Manifold.Orientation.forall_preservesAt_or_forall_neg (oS.prod realLine) o₁
      (n := ∞) (by simp) isPreconnected_univ fun p _ => h.isLocalDiffeomorph_left p
    · exact ⟨oS, fun p => h1 p trivial⟩
    · refine ⟨-oS, ?_⟩
      rw [Manifold.Orientation.neg_prod, Manifold.Orientation.neg_preserves_iff]
      exact fun p => h1 p trivial
  obtain ⟨s⟩ : Nonempty S := inferInstance
  have hl : u₁ (s, -1) ∉ range fun p => u₁ (p, 0) := fun ⟨q, hq⟩ => by
    simpa using (Prod.ext_iff.1 (h.isOpenEmbedding_left.injective hq)).2
  have hr : u₂ (s, 1) ∉ range fun p => u₂ (p, 0) := fun ⟨q, hq⟩ => by
    simpa using (Prod.ext_iff.1 (h.isOpenEmbedding_right.injective hq)).2
  have hfst : (oS.prod realLine).Preserves o v₁ := by
    refine preserves_of_preservesAt h.isLocalDiffeomorph_fst (p := (s, -1))
      ((Manifold.Orientation.PreservesAt.comp (g := fun y => Ψ (.inl y))
        (h.preservesAt_inl _ hl) (hoS _)
        ((h.isLocalDiffeomorphAt_inl _ hl).mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorph_left _).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_)
    filter_upwards [continuous_snd.continuousAt.eventually_lt_const
      (show ((s, -1) : S × ℝ).2 < 0 by simp)] with q hq
    exact h.isReglued.apply_of_nonpos (.inl q.1) q.2 hq.le
  have hright : (oS.prod realLine).Preserves o₂ u₂ := by
    refine preserves_of_preservesAt h.isLocalDiffeomorph_right (p := (s, 1))
      (Manifold.Orientation.PreservesAt.of_comp_left (g := fun y => Ψ (.inr y))
        (h.preservesAt_inr _ hr) ((hfst _).congr_of_eventuallyEq ?_)
        ((h.isLocalDiffeomorphAt_inr _ hr).mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorph_right _).mdifferentiableAt (by simp)))
    filter_upwards [continuous_snd.continuousAt.eventually_const_lt
      (show 0 < ((s, 1) : S × ℝ).2 by simp)] with q hq
    exact (h.isReglued.apply_of_pos (.inr q.1) q.2 hq).symm
  exact ⟨oS, {
    isReglued := h.isReglued
    source_inl p := isLocalDiffeomorphAt_inl_comp_iff.2 (h.isLocalDiffeomorph_left p)
    source_inr p := isLocalDiffeomorphAt_inr_comp_iff.2 (h.isLocalDiffeomorph_right p)
    target_inl := h.isLocalDiffeomorph_fst
    target_inr := h.isLocalDiffeomorph_snd
    isLocalDiffeomorphAt := by
      rintro (y | y) hy
      · exact isLocalDiffeomorphAt_comp_inl_iff.1 (h.isLocalDiffeomorphAt_inl y
          fun ⟨p, hp⟩ => hy ⟨.inl p, congrArg Sum.inl hp⟩)
      · exact isLocalDiffeomorphAt_comp_inr_iff.1 (h.isLocalDiffeomorphAt_inr y
          fun ⟨p, hp⟩ => hy ⟨.inr p, congrArg Sum.inr hp⟩)
    preserves_inl p := (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2 (hoS p)
    preserves_inr p := (Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ _).2 (hright p)
    preservesAt := by
      rintro (y | y) hy
      · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ _).1 (h.preservesAt_inl y
          fun ⟨p, hp⟩ => hy ⟨.inl p, congrArg Sum.inl hp⟩)
      · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ _).1 (h.preservesAt_inr y
          fun ⟨p, hp⟩ => hy ⟨.inr p, congrArg Sum.inr hp⟩) }⟩

end IsCrossGluing

end FurtherProofs.InstantonKnot
