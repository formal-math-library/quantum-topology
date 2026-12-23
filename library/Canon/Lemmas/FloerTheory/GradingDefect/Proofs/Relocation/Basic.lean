/-
First lemmas: diagrams read on another surface.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Diagrams read on another surface: first lemmas
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.GradingDefect

section Surface

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

omit [RiemannSurface S] [RiemannSurface T] in
/-- A velocity that does not vanish is mapped by the derivative. -/
theorem velocity_comp_of_ne_zero {h : S → T} (hh : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h)
    {c : Circle → S} (hc : Continuous c) {s : Circle} (hv : velocity c s ≠ 0) :
    velocity (h ∘ c) s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (c s) (velocity c s) := by
  have hd : DifferentiableAt ℝ (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 :=
    differentiableAt_of_deriv_ne_zero hv
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (s * Circle.exp θ)) 0 :=
    (mdifferentiableAt_iff _ _).2
      ⟨(hc.comp (continuous_const.mul Circle.exp.continuous)).continuousAt, by
        simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq, differentiableWithinAt_univ]
          using hd⟩
  have key : ∀ (q : S) (_ : q = c s) (w : ℂ),
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h q w) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (c s) w := by
    rintro q rfl w
    rfl
  have hγ' := MOV.velocity_eq_mfderiv hγ
  rw [MOV.velocity_eq_mfderiv (c := h ∘ c) ((hh _).comp 0 hγ),
    show (fun θ : ℝ => (h ∘ c) (s * Circle.exp θ)) = h ∘ fun θ => c (s * Circle.exp θ) from rfl,
    mfderiv_comp 0 (hh _) hγ, hγ']
  exact key _ (by simp) _

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M} {ι : T → M}

/-- A complex structure on a Heegaard surface after an orientation preserving diffeomorphism is
one. -/
theorem isSurfaceComplexStructure_comp_diffeomorph (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) :
    IsSurfaceComplexStructure o g H₁ H₂ (ι ∘ e) where
  isHeegaardSplitting := h.isHeegaardSplitting
  isEmbedding := h.isEmbedding.comp e.toHomeomorph.isEmbedding
  contMDiff := h.contMDiff.comp e.contMDiff
  injective_mfderiv x := by
    rw [mfderiv_comp x (h.contMDiff.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) _)]
    refine (h.injective_mfderiv _).comp ?_
    rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  range_eq := by rw [(show Surjective e from e.surjective).range_comp, h.range_eq]
  frame c c' s t ε hc hc' hx := by
    have hs : c' t = c s := by
      obtain ⟨-, -, -, -, -, ψ, -, -, -, h0, h0', -⟩ := hx
      exact (e.injective (h.isEmbedding.injective (h0.symm.trans h0'))).symm
    have hι := h.isEmbedding.comp e.toHomeomorph.isEmbedding
    have hcc : Continuous c := hι.continuous_iff.2 hx.2.1.continuous
    have hcc' : Continuous c' := hι.continuous_iff.2 hx.2.2.1.continuous
    have hd : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e := e.mdifferentiable (by simp)
    have hL : ∀ (p : S) (_ : p = c s),
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (c s) := by
      rintro p rfl
      rfl
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (c s) with hLdef
    have hinj : Injective L := fun u v huv => by
      have := (e.mfderivToContinuousLinearEquiv (n := ∞) (by simp) (c s)).injective
      exact this huv
    have e₁ : velocity (e ∘ c) s = L (velocity c s) := velocity_comp_of_ne_zero hd hcc hc
    have e₂ : velocity (e ∘ c') t = L (velocity c' t) :=
      (velocity_comp_of_ne_zero hd hcc' hc').trans
        (congrArg (fun A : ℂ →L[ℝ] ℂ => A (velocity c' t)) (hL _ hs))
    have hne : ∀ {v : ℂ}, v ≠ 0 → L v ≠ 0 := fun {v} hv h0 =>
      hv (hinj (h0.trans (map_zero L).symm))
    have h1 := h.frame (e ∘ c) (e ∘ c') s t ε (e₁ ▸ hne hc) (e₂ ▸ hne hc') hx
    rw [e₁, e₂, im_conj_map_mul, mul_left_comm] at h1
    exact pos_of_mul_pos_right h1 (he _).le

end Surface

end FloerTheory.GradingDefect

end
