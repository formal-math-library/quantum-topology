/-
The form of an embedded Kähler manifold is smooth, and its complex structure is admissible.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FormStock

/-!
# The form and the complex structure of an embedded Kähler manifold

A Kähler embedding determines the form of the manifold, so it is smooth in the real charts of the
manifold, and multiplication by `i` is an admissible path.

## Main results

* `SeidelSmith.isSmoothForm_kahlerForm`: the form is smooth.
* `SeidelSmith.isFloerPath_complexStructurePath`: multiplication by `i` is admissible.
-/

open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis EmbeddedKahler
open scoped Manifold ContDiff Topology InnerProductSpace
open FloerAnalysis.GLUB (flatPath flatDeriv)

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}

/-- A Kähler embedding is smooth in charts, and its derivative there is that of the embedding. -/
theorem contDiffOn_comp_extChartAt_symm (hι : IsKahlerEmbedding (d := d) ι) (x₀ : M) :
    ContDiffOn ℝ ∞ (ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target ∧
      ∀ y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target, ∀ v : Fin d → ℂ,
        fderiv ℝ (ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) y v =
          differentialAt (d := d) ι ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
            (flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v) := by
  have hs := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) x₀
  refine ⟨(hι.1.contMDiff.comp_contMDiffOn hs).contDiffOn, fun y hy v => ?_⟩
  have h := mfderiv_comp y ((hι.1.contMDiff _).mdifferentiableAt (by simp))
    ((hs.contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

/-- The Kähler form is smooth and non-degenerate. -/
theorem isSmoothForm_kahlerForm (hι : IsKahlerEmbedding (d := d) ι) :
    IsSmoothForm (kahlerForm (d := d) ι) := by
  refine ⟨fun x => (isTamingForm_kahlerForm hι x).skew, fun x v h => by_contra fun hv =>
    ((isTamingForm_kahlerForm hι x).pos v hv).ne' (h _), fun x₀ => ?_⟩
  obtain ⟨hs, hd⟩ := contDiffOn_comp_extChartAt_symm hι x₀
  have hs' := hs.fderiv_of_isOpen (m := ∞) (isOpen_extChartAt_target x₀) (by simp)
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  refine (Complex.imCLM.contDiff.comp_contDiffOn
    ((hs'.clm_apply (contDiffOn_const (c := v))).inner ℂ
      (hs'.clm_apply (contDiffOn_const (c := w))))).congr fun y hy => ?_
  show _ = (⟪fderiv ℝ (ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) y v,
    fderiv ℝ (ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) y w⟫_ℂ).im
  rw [hd y hy, hd y hy]
  rfl

/-- **The complex structure is admissible.** -/
theorem isFloerPath_complexStructurePath (hι : IsKahlerEmbedding (d := d) ι) :
    IsFloerPath ι (complexStructurePath (d := d) M) :=
  ⟨isAlmostComplexPath_complexStructurePath hι, fun _ _ x v w =>
    ⟨(isTamingForm_kahlerForm hι x).map_smul_I v w, (isTamingForm_kahlerForm hι x).pos v⟩,
    ⟨∅, isCompact_empty, fun _ _ p _ => hι.2.2 p⟩, hι⟩

end SeidelSmith
