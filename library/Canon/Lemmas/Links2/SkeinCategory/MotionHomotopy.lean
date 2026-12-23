import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Invariance
import Canon.Published2.SkeinCategory.FramedMotion

/-!
# Homotopic framed braids have the same ribbon tangle

A smooth family of framed braids in a surface with fixed ends deforms the ribbon tangle of the first
into that of the last, so both are the same morphism of the skein category.

## Main results

* `Published2.SkeinCategory.FramedMotion.arrow_mk_tangle_eq_of_homotopy`.
-/

open Bundle CategoryTheory MonoidalCategory FurtherNotions.RibbonGraphB.SurfaceDiagram RibbonGraphB Set
  TopologicalSpace
open scoped ContDiff Manifold Topology

universe w v u

namespace Published2.SkeinCategory.FramedMotion

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] [T2Space N] {V : Opens N} {n : ℕ} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C] {k : Type w}
  [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Homotopic framed braids have the same ribbon tangle.** The framed points `P i (σ, t)` depend
smoothly on `σ` and `t`, they form a framed braid for each `σ`, and its ends do not depend on
`σ`. -/
theorem arrow_mk_tangle_eq_of_homotopy (hθ : TensorCat.IsRibbon θ) {β β' : FramedMotion V n}
    (P : Fin n → ℝ × ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ) N)
    (hP : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (P i) (Icc 0 1 ×ˢ univ))
    (h : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ β'' : FramedMotion V n, ∀ i t, β''.point i t = P i (σ, t))
    (h₀ : ∀ i t, β.point i t = P i (0, t)) (h₁ : ∀ i t, β'.point i t = P i (1, t))
    (hbot : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ i, P i (σ, 0) = P i (0, 0))
    (htop : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ i, P i (σ, 1) = P i (0, 1)) (X : Fin n → C)
    (d : Fin n → Bool) : Arrow.mk (β.tangle X d k θ) = Arrow.mk (β'.tangle X d k θ) := by
  set A := β.object X d 0 (left_mem_Icc.2 zero_le_one)
  set B := β.object X d 1 (right_mem_Icc.2 zero_le_one)
  have key : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ β'' : FramedMotion V n, (∀ i t, β''.point i t = P i (σ, t)) →
      ∃ S : SurfaceDiagram V A B, Arrow.mk (β''.tangle X d k θ) = Arrow.mk (SkeinCat.homMk k θ S) ∧
        data S = data (β''.diagram X d) := by
    intro σ hσ β'' hβ
    have hA : β''.object X d 0 (left_mem_Icc.2 zero_le_one) = A := SurfaceBoundary.ext_pts
      (congrArg range (funext fun i => by rw [hβ, h₀, hbot σ hσ i]))
    have hB : β''.object X d 1 (right_mem_Icc.2 zero_le_one) = B := SurfaceBoundary.ext_pts
      (congrArg range (funext fun i => by rw [hβ, h₀, htop σ hσ i]))
    unfold tangle
    generalize β''.diagram X d = D
    revert D
    rw [hA, hB]
    exact fun D => ⟨D, rfl, rfl⟩
  have hdata : ∀ σ, ∀ β'' : FramedMotion V n, (∀ i t, β''.point i t = P i (σ, t)) →
      data (β''.diagram X d) = dataAt (β.diagram X d).colouring
        (fun i z => ((P i z).proj, z.2))
        (fun i z => (((P i z).snd : ℝ × ℝ).1, ((P i z).snd : ℝ × ℝ).2, 0))
        (fun c => c.elim0) σ := by
    intro σ β'' hβ
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext (funext fun i => funext fun t => ?_)
      (Prod.ext (funext fun i => funext fun t => ?_) (funext fun c => c.elim0)))))
    · exact congrArg (fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) N => (ξ.proj, t)) (hβ i t)
    · exact congrArg (fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) N =>
        (((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) : ℝ × ℝ × ℝ)) (hβ i t)
  obtain ⟨S, hS, hS'⟩ := key 1 (right_mem_Icc.2 zero_le_one) β' h₁
  rw [hS]
  refine congrArg Arrow.mk (FurtherNotions.SurfaceDeformation.homMk_eq_of_isDeformationStep k hθ
    ⟨fun i z => ((P i z).proj, z.2),
      fun i z => (((P i z).snd : ℝ × ℝ).1, ((P i z).snd : ℝ × ℝ).2, 0), fun c => c.elim0,
      ⟨fun i => ⟨?_, contDiff_snd.contDiffOn⟩, fun i => ⟨hP i, contDiffOn_const⟩,
        fun c => c.elim0⟩, fun σ hσ => ?_, hdata 0 β h₀, hS'.trans (hdata 1 β' h₁)⟩)
  · exact (contMDiff_proj (TangentSpace 𝓘(ℝ, ℝ × ℝ))).comp_contMDiffOn (hP i)
  · obtain ⟨β'', hβ⟩ := h σ hσ
    obtain ⟨S, -, hS⟩ := key σ hσ β'' hβ
    exact ⟨S, hS.trans (hdata σ β'' hβ)⟩

end Published2.SkeinCategory.FramedMotion
