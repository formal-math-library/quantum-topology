/-
Surfaces that cross the cuts of reglued 3-manifolds.
-/
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.FibreCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SmoothRegluing
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Topology.MappingTorus.Restrict

/-!
# Second surfaces

A 3-manifold is cut along a surface and glued again after a diffeomorphism `f`.  Let a map to the
circle be constant along the collar of the surface, with values that `f` keeps.  Then the surface
dual to it goes over to the new manifold, and there is one like it in the mapping torus of `f`.  If
`f` fixes the curve in which it meets the fibre, then it is a torus there.

## Main results

* `InstantonKnot.IsSmoothlyReglued.isCircleMap_comp_symm`: the surface in the new manifold.
* `InstantonKnot.exists_isCircleMap_of_isMappingTorusMap`: the surface in the mapping torus.
* `InstantonKnot.isOfType_torus_of_isConnected`: it is a torus.
-/

open scoped Manifold ContDiff
open Set Topology Function
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S Y Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {e : S → ℂ}

section Reglued

variable [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z} {u : S × ℝ → Y}
  {v : S × ℝ → Z} {Ψ : Y ≃ Z} {θ : Y → ℂ}

/-- The map that is carried over to the manifold glued again is the same on its collar. -/
theorem IsSmoothlyReglued.comp_symm_apply (h : IsSmoothlyReglued oY oZ u v f Ψ)
    (hef : ∀ p, e (f p) = e p) (hθ : ∀ p t, θ (u (p, t)) = e p) (p : S) (t : ℝ) :
    (θ ∘ Ψ.symm) (v (p, t)) = e p := by
  obtain ht | ht := le_or_gt t 0
  · rw [← h.apply_of_nonpos p t ht, comp_apply, Equiv.symm_apply_apply, hθ]
  · have h1 := h.apply_of_pos (f.symm p) t ht
    have h2 : f.toHomeomorph (f.symm p) = p := f.apply_symm_apply p
    rw [h2] at h1
    rw [← h1, comp_apply, Equiv.symm_apply_apply, hθ, ← hef, f.apply_symm_apply]

/-- **The map that is carried over** to the manifold glued again is smooth. -/
theorem IsSmoothlyReglued.isCircleMap_comp_symm (h : IsSmoothlyReglued oY oZ u v f Ψ)
    (hc : IsCircleMap θ) (hef : ∀ p, e (f p) = e p) (hθ : ∀ p t, θ (u (p, t)) = e p) :
    IsCircleMap (θ ∘ Ψ.symm) := by
  refine ⟨fun z => ?_, fun z => hc.norm_eq_one _⟩
  by_cases hz : z ∈ range v
  · obtain ⟨x, rfl⟩ := hz
    refine (h.isLocalDiffeomorph_target x).contMDiffAt_comp_iff.1 ?_
    exact (hc.contMDiff.comp h.isLocalDiffeomorph_source.contMDiff).congr
      (fun x => (h.comp_symm_apply hef hθ x.1 x.2).trans (hθ x.1 x.2).symm) x
  · have h1 : Ψ.symm z ∉ range fun p => u (p, 0) := fun ⟨p, hp⟩ =>
      hz ⟨(p, 0), (h.apply_of_nonpos p 0 le_rfl).symm.trans
        ((congrArg Ψ hp).trans (Ψ.apply_symm_apply z))⟩
    rw [← Ψ.apply_symm_apply z]
    refine (h.isLocalDiffeomorphAt _ h1).contMDiffAt_comp_iff.1 ?_
    exact hc.contMDiff.congr (fun y => by simp) _

end Reglued

variable [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S}
  {oY : Manifold.Orientation (𝓡 3) Y} {q : S × ℝ → Y} {θ : Y → ℂ}
  (hq : Manifold3.IsMappingTorusMap oS f oY q)
include hq

/-- **A map to the circle that the diffeomorphism keeps** gives one on the mapping torus. -/
theorem exists_isCircleMap_of_isMappingTorusMap (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hn : ∀ p, ‖e p‖ = 1) (hef : ∀ p, e (f p) = e p) :
    ∃ θ : Y → ℂ, IsCircleMap θ ∧ ∀ a, θ (q a) = e a.1 := by
  have h := hq.isPresentation.desc_apply (g := fun a => e a.1) fun n a =>
    MappingTorusB.apply_shift_of_invariant f.toHomeomorph (f := fun a => e a.1)
      (fun a => hef a.1) n a
  refine ⟨hq.isPresentation.desc fun a => e a.1, ⟨?_, hq.surjective.forall.2 fun a => ?_⟩, h⟩
  · exact (hq.isLocalDiffeomorph.contMDiff_comp_iff hq.surjective).1
      ((he.comp contMDiff_fst).congr h)
  · rw [h, hn]

/-- Its fibre is regular if that on the surface is. -/
theorem mfderiv_ne_zero_of_isMappingTorusMap (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (hθq : ∀ a, θ (q a) = e a.1) (he : ∀ p, e p = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0) :
    ∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0 :=
  hq.surjective.forall.2 fun a ha h => by
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) θ (q a) 0 :=
      h ▸ (hθ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := h1.comp a.1 ((hq.mdifferentiableAt a).comp a.1
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).hasMFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h2
    exact he a.1 ((hθq a).symm.trans ha)
      (h2.congr_of_eventuallyEq (.of_forall fun p => (hθq (p, a.2)).symm)).mfderiv

/-- **The fibre is a torus** if the diffeomorphism fixes that on the surface, a connected curve. -/
theorem isOfType_torus_of_isConnected [CompactSpace S] [T2Space S]
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (hn : ∀ p, ‖e p‖ = 1) (hc : IsConnected {p | e p = 1})
    (hs : ∀ p, e p = 1 → f p = p ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0) (hθq : ∀ a, θ (q a) = e a.1) :
    Surface.IsOfType {y | θ y = 1} 1 0 0 := by
  obtain ⟨φ⟩ := nonempty_homeomorph_circle_of_fibre he hn (fun p hp => (hs p hp).2) hc
  have h := hq.isPresentation.restrict (φ' := .refl _) IsEmbedding.subtypeVal
    (fun p : {p | e p = 1} => (hs p p.2).1) (K := {y | θ y = 1})
    fun a => by rw [Subtype.range_coe]; exact (hθq a).congr_left
  exact Surface.isOfType_torus.of_homeomorph
    ((h.homeomorph (MappingTorusB.isPresentation_prod_circle _)).trans (φ.prodCongr (.refl _))).symm

end FurtherProofs.InstantonKnot
