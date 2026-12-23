/-
A parametrisation of a horizontal disc in Euclidean 3-space times the line.
-/
import Canon.Lemmas.Knot.SaddleCobordism.LinkProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Horizontal discs

## Main results

* `Knot.exists_discChart`: the map `(a, b) ↦ ((a, 0, b), τ)` parametrises a horizontal disc.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The map `(a, b) ↦ ((a, 0, b), τ)` is an injective smooth immersion of an open set of the plane
onto the disc of radius `r` in the plane `x₁ = 0` at the height `τ`, open onto its image, and
the open sets of the ambient space may be taken inside the ball of radius `r`. -/
theorem exists_discChart (r : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ (W : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      IsOpen W ∧ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ∩ {x | x 1 = 0}) ×ˢ {τ} = ψ '' W ∧
        InjOn ψ W ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ ψ W ∧
        (∀ q ∈ W, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ψ q)) ∧
        (∀ q, (ψ q).2 = τ) ∧
        ∀ W' ⊆ W, IsOpen W' → ∃ U, IsOpen U ∧ U ⊆ Metric.ball 0 r ×ˢ univ ∧
          ψ '' W' ∩ univ ×ˢ Icc (0 : ℝ) 1 =
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ∩ {x | x 1 = 0}) ×ˢ {τ} ∩ U := by
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[q.1, 0, q.2] with hf
  have hfs : ContDiff ℝ ∞ f := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp [hf] <;> fun_prop
  have hfc : Continuous f := hfs.continuous
  have hx : ∀ x : EuclideanSpace ℝ (Fin 3), x 1 = 0 → f (x 0, x 2) = x := by
    intro x h1
    ext k
    fin_cases k <;> simp [hf, h1]
  refine ⟨f ⁻¹' Metric.ball 0 r, fun q => (f q, τ), Metric.isOpen_ball.preimage hfc, ?_, ?_, ?_,
    ?_, fun _ => rfl, ?_⟩
  · ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨hr, h1⟩, rfl⟩
      exact ⟨(x 0, x 2), by rw [mem_preimage, hx x h1]; exact hr, by simp [hx x h1]⟩
    · rintro ⟨q, hq, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨hq, by simp [hf]⟩, rfl⟩
  · intro p _ q _ e
    have e1 : f p = f q := congrArg Prod.fst e
    exact Prod.ext (by simpa [hf] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e1)
      (by simpa [hf] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e1)
  · exact (hfs.contMDiff.prodMk contMDiff_const).contMDiffOn
  · intro q _
    have hd := (hfs.differentiable (by simp) q).mdifferentiableAt
    rw [mfderiv_prodMk hd mdifferentiableAt_const, mfderiv_eq_fderiv, mfderiv_const]
    show Function.Injective ((fderiv ℝ f q).prod (0 : ℝ × ℝ →L[ℝ] ℝ))
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : fderiv ℝ f q v = 0 := congrArg Prod.fst hv
    have key : ∀ k : Fin 3, fderiv ℝ (fun p => f p k) q v = 0 := fun k => by
      have h2 : HasFDerivAt (fun p => f p k) _ q :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q
          (hfs.differentiable (by simp) q).hasFDerivAt
      rw [h2.fderiv, ContinuousLinearMap.comp_apply, h1, map_zero]
    have k0 := key 0
    have k2 := key 2
    simp only [hf] at k0 k2
    simp [fderiv_fst, fderiv_snd] at k0 k2
    exact Prod.ext k0 k2
  · intro W' hW' hWo
    have hπ : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1 0, p.1 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_fst)
    refine ⟨Metric.ball 0 r ×ˢ univ ∩ (fun p => (p.1 0, p.1 2)) ⁻¹' W',
      (Metric.isOpen_ball.prod isOpen_univ).inter (hWo.preimage hπ), inter_subset_left, ?_⟩
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨q, hq, e⟩, -⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨⟨hW' hq, by simp [hf]⟩, rfl⟩, ⟨hW' hq, mem_univ _⟩, by simpa [hf] using hq⟩
    · rintro ⟨⟨⟨-, h1⟩, rfl⟩, -, hq⟩
      exact ⟨⟨(x 0, x 2), hq, by simp [hx x h1]⟩, mem_univ _, hτ⟩

end Knot
