/-
Families of complex structures with smooth Beltrami coefficients.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.MarkedSurface
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily

/-!
# Families of complex structures from their Beltrami coefficients

Complex structures on a surface form a smooth family when their Beltrami coefficients are smooth in
the parameter and the point, near every point in some chart.

## Main result

* `FurtherNotions.isSurfaceFamily_of_local_coefficient`: the smooth family.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set FloerAnalysis FloerAnalysis.Beltrami FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {R : P → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace ℂ (R b)]
  {B : Set P} {h : ∀ b, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R b}

/-- Complex structures whose Beltrami coefficients are smooth near every point, in some chart
there, form a smooth family. -/
theorem isSurfaceFamily_of_local_coefficient
    (hdet : ∀ b ∈ B, ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b) p : ℂ →L[ℝ] ℂ).det)
    (hμ : ∀ q : S, ∃ (p₀ : S) (V : Set ℂ) (μ : P × ℂ → ℂ), q ∈ (chartAt ℂ p₀).source ∧
      V ∈ 𝓝 (chartAt ℂ p₀ q) ∧ V ⊆ (chartAt ℂ p₀).target ∧ ContDiffOn ℝ ∞ μ (B ×ˢ V) ∧
      ∀ b ∈ B, ∀ z ∈ V, ‖μ (b, z)‖ < 1 ∧
        dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z) =
          μ (b, z) * dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z)) :
    IsSurfaceFamily B h := by
  refine isSurfaceFamily_of_dependsSmoothly hdet (.of_forall
    (fun t _ z _ => ((h t).mfderivToContinuousLinearEquiv (by simp) z).injective) fun q _ => ?_)
  obtain ⟨p₀, V, μ, hq, hV, hVt, hμs, hbel⟩ := hμ q
  have hloc : ∀ y ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p₀).symm y :=
    fun y hy => isLocalDiffeomorphAt_chartAt_symm p₀ (hVt hy)
  set α : P × ℂ → ℂ := fun x =>
    Complex.I * (1 + 2 * μ x + μ x * conj (μ x)) / (1 - μ x * conj (μ x)) with hα
  have hαs : ContDiffOn ℝ ∞ α (B ×ˢ V) := by
    have hc : ContDiffOn ℝ ∞ (fun x => conj (μ x)) (B ×ˢ V) :=
      Complex.conjCLE.contDiff.comp_contDiffOn hμs
    simp only [hα, div_eq_mul_inv]
    exact (contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_const.mul hμs)).add
      (hμs.mul hc))).mul ((contDiffOn_const.sub (hμs.mul hc)).inv fun x hx =>
        one_sub_mul_conj_ne_zero (hbel x.1 hx.1 x.2 hx.2).1)
  have him : ∀ b ∈ B, ∀ z ∈ V, (α (b, z)).im ≠ 0 ∧ ∀ v : ℂ,
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z
        (planeStructure (α (b, z)) v)) = Complex.I *
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z v) :=
    fun b hb z hz => by
    have hj := map_eq_I_mul_of_dbarMap (hbel b hb z hz).1 (hbel b hb z hz).2
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h b ∘ (chartAt ℂ p₀).symm) z :=
      (hloc z hz).comp (hg := (h b).isLocalDiffeomorph _)
    have h0 := im_ne_zero_of_map_eq
      (L := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ p₀).symm) z : ℂ →L[ℝ] ℂ))
      (hd.mfderivToContinuousLinearEquiv (by simp)).injective hj
    exact ⟨h0, map_planeStructure h0 hj⟩
  have hK : ContDiffOn ℝ ∞ (fun x : P × ℂ => planeStructure (α (x.1, x.2))) (B ×ˢ V) :=
    contDiffOn_clm_apply.2 fun v => (contDiffOn_planeStructure v).comp hαs
      fun x hx => (him x.1 hx.1 x.2 hx.2).1
  obtain ⟨u, hu, H⟩ := DependsSmoothly.exists_of_comp (E := ℂ) (E' := fun _ => ℂ) (Y := R)
    (F := fun t => h t) (N := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (T := B)
    (m := (chartAt ℂ p₀).symm) hV (hloc _ (mem_of_mem_nhds hV))
    (fun t _ y hy => ((hloc y hy).comp (hg := (h t).isLocalDiffeomorph _)).mdifferentiableAt
      (by simp))
    ⟨fun t z => planeStructure (α (t, z)), fun t ht z hz v => (him t ht z hz).2 v,
      contMDiffOn_tangent_of_contDiffOn (K := fun t z => planeStructure (α (t, z))) hK⟩
  rw [(chartAt ℂ p₀).left_inv hq] at hu
  exact ⟨u, hu, H.mono subset_rfl inter_subset_right⟩

end FurtherNotions
