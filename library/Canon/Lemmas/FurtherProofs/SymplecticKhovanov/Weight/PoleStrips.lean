/-
Limits of holomorphic strips with one pole.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OpenLimit
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleLimit
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues
import Mathlib.Analysis.Complex.Conformal

/-!
# Strips with one pole

A solution of Floer's equation on the strip without one inner point, near which the structure is the
complex structure of a submanifold of a complex vector space, is holomorphic there, and may have a
simple pole at this point.  Such solutions with locally bounded derivatives off the poles have
subsequences that converge to such a solution, with their residues.

## Main results

* `SymplecticKhovanov.differentiableAt_planeForm`: solutions for the complex structure are
  holomorphic.
* `SymplecticKhovanov.exists_subseq_hasSimplePole`: **limits of strips with one pole**.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {T₀ T₁ : Set X} {e : X → W}

/-- **A solution for the complex structure is holomorphic.** -/
theorem differentiableAt_planeForm (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} (hv : IsStripSolution T₀ T₁ J D v) {z : ℂ}
    (hz : Complex.equivRealProdCLM z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hJ : ∀ a : TangentSpace 𝓘(ℝ, E) (v (Complex.equivRealProdCLM z)),
      derivAt e _ (J (Complex.equivRealProdCLM z) _ a) = Complex.I • derivAt e _ a) :
    DifferentiableAt ℂ (planeForm e v) z := by
  set q := Complex.equivRealProdCLM z with hq
  have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v q :=
    (hv.contMDiffOn.contMDiffAt (inter_mem (hv.isOpen.mem_nhds hz.1)
      (Icc_prod_univ_mem_nhds hz.2))).mdifferentiableAt (by simp)
  have hev : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, W) (e ∘ v) q :=
    ((he (v q)).mdifferentiableAt (by simp)).comp q hvd
  have hder (ξ : ℝ × ℝ) : fderiv ℝ (e ∘ v) q ξ =
      derivAt e (v q) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v q ξ) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp q ((he (v q)).mdifferentiableAt (by simp)) hvd]
    rfl
  have hI : fderiv ℝ (e ∘ v) q (1, 0) + Complex.I • fderiv ℝ (e ∘ v) q (0, 1) = 0 := by
    rw [hder, hder, ← hJ, ← map_add, hv.equation q hz, map_zero]
  have h1 : HasFDerivAt (planeForm e v) ((fderiv ℝ (e ∘ v) q).comp
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) z :=
    hev.differentiableAt.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  rw [h1.fderiv]
  simp [eq_neg_of_add_eq_zero_left hI, smul_smul]

/-- **Limits of strips with one pole.**  Solutions that are holomorphic near the limit of their
poles, with locally bounded derivatives off this point, have a subsequence that converges there with
all derivatives, and its limit has a simple pole, with the limit of the residues. -/
theorem exists_subseq_hasSimplePole [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    [CompleteSpace F]
    (T : IsStripTarget (E := E) T₀ T₁ e)
    {J : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {J' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (J p.1) (z, p.2)) (atTop ×ˢ 𝓝 y)
        (𝓝 (chartCoeff (chartAt E x) J' (z, y))))
    {v : ℕ → ℝ × ℝ → X} {Dn : ℕ → Set (ℝ × ℝ)}
    (hsol : ∀ n, IsStripSolution T₀ T₁ (J n) (Dn n) (v n)) {a : ℕ → ℂ} {c : ℂ}
    (ha : Tendsto a atTop (𝓝 c))
    (hbd : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, z ≠ Complex.equivRealProdCLM c → ∃ r > 0,
      (∀ᶠ n in atTop, ball z r ⊆ Dn n) ∧ ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop,
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ ball z r,
          ‖iteratedFDerivWithin ℝ k (fun p => e (v n p)) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρS : ∀ z ∈ ball c ρ, Complex.equivRealProdCLM z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hhol : ∀ᶠ n in atTop, DifferentiableOn ℂ (planeForm e (v n)) (ball c ρ \ {a n}))
    (ℓ : W →L[ℂ] F)
    {r : ℕ → W} {b : ℕ → F} (hr : ∀ n, HasSimplePole ℓ (planeForm e (v n)) (a n) (r n) (b n)) :
    ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X) (r' : W) (b' : F), StrictMono ψ ∧
      IsStripSolution T₀ T₁ J' {Complex.equivRealProdCLM c}ᶜ w ∧
      TendstoLocallyUniformlyOn (fun n p => e (v (ψ n) p)) (fun p => e (w p)) atTop
        ({Complex.equivRealProdCLM c}ᶜ ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDerivWithin ℝ k (fun p => e (v (ψ n) p)) (Icc (0 : ℝ) 1 ×ˢ univ))
        (iteratedFDerivWithin ℝ k (fun p => e (w p)) (Icc (0 : ℝ) 1 ×ˢ univ)) atTop
        ({Complex.equivRealProdCLM c}ᶜ ∩ Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      HasSimplePole ℓ (planeForm e w) c r' b' ∧ Tendsto (r ∘ ψ) atTop (𝓝 r') ∧
        Tendsto (b ∘ ψ) atTop (𝓝 b') := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨ψ, w, hψ, hw, hval, hder⟩ := T.exists_subseq_isStripSolution_of_isOpen hJ hsol
    (isClosed_singleton (x := Complex.equivRealProdCLM c)).isOpen_compl fun z hz => hbd z hz.2 hz.1
  have hmaps : MapsTo Complex.equivRealProdCLM (ball c ρ \ {c})
      ({Complex.equivRealProdCLM c}ᶜ ∩ Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz =>
    ⟨fun h => hz.2 (Complex.equivRealProdCLM.injective h), hρS z hz.1⟩
  have hec : ContinuousOn (planeForm e w) (ball c ρ \ {c}) :=
    (T.contMDiff.continuous.comp_continuousOn hw.contMDiffOn.continuousOn).comp
      Complex.equivRealProdCLM.continuous.continuousOn hmaps
  obtain ⟨r', b', h1, h2, h3⟩ := exists_hasSimplePole_of_tendsto ℓ hρ
    (ha.comp hψ.tendsto_atTop) (f := fun n => planeForm e (v (ψ n)))
    (hψ.tendsto_atTop.eventually hhol) (fun n => hr (ψ n)) hec
    (hval.comp Complex.equivRealProdCLM hmaps Complex.equivRealProdCLM.continuous.continuousOn)
  exact ⟨ψ, w, r', b', hψ, hw, hval, hder, h1, h2, h3⟩

end SymplecticKhovanov
