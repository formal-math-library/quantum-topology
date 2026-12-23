/-
Continuous families of operators on paths over the cylinder of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PlacedPaths

/-!
# Families of operators on paths over orbifolds

Let maps of paths over a cylinder be realised by operators which depend continuously on a parameter.
If solutions converge at each point when their square means and the right hand sides do, then the
operators realise a continuous family.

## Main result

* `FurtherProofs.Orbifold.IsSquareSpace.realisesFamily`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
  (AreLocalForms IsLocallySmall LooksLike isLocallySmall_smul)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {X Λ : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace Λ]
  {U : Submodule ℝ X} {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {φ : ℝ → ℝ}

/-- Paths are near each other at each time if their sections are. -/
theorem IsSquareSpace.norm_sub_le (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ)
    {J K : F.cylinder.jets} {u w : U} (hJ : F.cylinder.jetValue J = (h.weakSpaces hφ).value u)
    (hK : F.cylinder.jetValue K = (h.weakSpaces hφ).value w) (t : ℝ) :
    ‖Φ u t - Φ w t‖ ≤ Real.exp (-φ t) * (2 * ‖J - K‖) := by
  have h1 : Real.exp (φ t) • ((Φ u t - Φ w t : SmoothSection F) :
      Completion (SmoothSection F)) = F.slicePath (J - K) t := by
    rw [map_sub F.slicePath]
    refine Eq.trans ?_ (congrArg₂ (· - ·) (h.slicePath_eq hφ hJ t) (h.slicePath_eq hφ hK t)).symm
    rw [Completion.coe_sub, smul_sub]
  have h2 := MetricBundle.norm_slicePath_apply_le (J - K) t
  rw [← h1, norm_smul, Completion.norm_coe, Real.norm_eq_abs, Real.abs_exp] at h2
  rwa [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]

/-- **Operators on paths form a continuous family** if solutions converge at each point when their
square means and the right hand sides do. -/
theorem IsSquareSpace.realisesFamily (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ) {A : Set Λ}
    {D : Λ → X → X} {L : Λ → F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume}
    {ν : Seminorm ℝ (SmoothSection F)} {Q₀ : Set (X → ℝ)}
    (hD : ∀ t ∈ A, (h.weakSpaces hφ).Realises (D t) (L t))
    (hL : ∀ t ∈ A, (L t).IsFredholm) (hc : ContinuousOn L A) (hQ₀ : AreLocalForms Φ ν Q₀)
    (hν : ∀ u, Continuous fun t => ν (Φ u t)) (hlook : ∀ t₀ ∈ A, ∀ l ≤ 𝓝[A] t₀,
      LooksLike Φ ν l D (fun _ => 0) (fun _ => 1) U (D t₀)) :
    (h.weakSpaces hφ).RealisesFamily Q₀ A D L where
  realises := hD
  isFredholm := hL
  continuousOn := hc
  isLinearMap_form q hq := (hQ₀ q hq).1
  continuousOn_form {q} hq {J hJ m f c u x} hc hx hu hDu t₀ ht₀ := by
    obtain ⟨hq1, s, C, hC⟩ := hQ₀ q hq
    have hmem : ∀ᶠ t in 𝓝[J] t₀, t ∈ J := self_mem_nhdsWithin
    have h1 : Tendsto (fun t => ν (Φ (u t) s - Φ (u t₀) s)) (𝓝[J] t₀) (𝓝 0) := by
      have h2 := hlook t₀ (hJ ht₀) _ (nhdsWithin_mono t₀ hJ) (u t₀) (∑ j, c t₀ j • f j) (u t₀).2
        ((hDu t₀ ht₀).trans (by simp)) u (fun t => ∑ j, c t j • f j)
        (hmem.mono fun t ht => (hDu t ht).trans (by simp)) (fun R => ?_) ?_ s
      · simpa using h2
      · have h3 : Tendsto (fun t => 2 * ‖x t - x t₀‖) (𝓝[J] t₀) (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hx t₀ ht₀)).const_mul 2
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
          hφ.continuous.neg.rexp.continuousOn
        refine squeeze_zero' (.of_forall fun z => apply_nonneg _ _) ?_
          (by simpa using (h3.comp (tendsto_fst (g := 𝓟 (Icc (-R) R)))).const_mul M)
        refine eventually_prod_principal_iff.2 (hmem.mono fun t ht r hr => ?_)
        simp only [one_smul, add_zero]
        exact (h.norm_sub_le hφ (hu t ht) (hu t₀ ht₀) r).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hM r hr)) (by positivity))
      · have h3 : IsLocallySmall ν (𝓝[J] t₀) fun t r => ∑ j, (c t j - c t₀ j) • Φ (f j) r :=
          .sum fun j _ => isLocallySmall_smul (hν (f j))
            (tendsto_sub_nhds_zero_iff.2 (tendsto_pi_nhds.1 (hc t₀ ht₀) j))
        refine h3.congr fun t r => ?_
        simp [sub_smul, Finset.sum_apply]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
      (by simpa using h1.const_mul C))
    have h2 : q (u t) - q (u t₀) = q (u t - u t₀ : U) := (hq1.map_sub _ _).symm
    rw [h2, Real.norm_eq_abs]
    simpa using hC (u t - u t₀)

end FurtherProofs.Orbifold
