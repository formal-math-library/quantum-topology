/-
Straight pairs, tamed paths and phases on open subsets.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Open parts of a manifold with two subsets

The preferred charts of an open subset of a manifold are those of the manifold.  So what is needed
of two subsets, of a path of almost complex structures and of phases passes to the traces on the
open subset.

## Main results

* `SeidelSmith.IsStraightPair.opens`: straight pairs restrict to open subsets.
* `SeidelSmith.isTamedPath_restrictPath`: tamed paths do.
* `SeidelSmith.isPhasedPair_opens`: phases do.
-/

open Set TopologicalSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Sutured (restrictPath extChartAt_opens_apply mem_extChartAt_opens_source
  mfderiv_opens_val mfderiv_comp_opens_val tangentVectors_preimage_val)
open SeidelSmith.StripIndex (IsPhasedPair volumeInChart)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} (W : Opens X)

/-- A smooth chart restricts to an open subset. -/
theorem subtypeRestr_mem_maximalAtlas (hW : Nonempty W)
    {c : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X) :
    c.subtypeRestr hW ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) W := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hc).comp contMDiff_subtype_val.contMDiffOn
      fun y hy => hy.2
  · intro x hx
    refine (ContMDiffWithinAt.subtypeVal_comp_iff W _ _ x).1 ?_
    refine ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono (fun y hy => hy.1) x hx).congr ?_ ?_
    · exact fun y hy => (W.openPartialHomeomorphSubtypeCoe hW).right_inv hy.2
    · exact (W.openPartialHomeomorphSubtypeCoe hW).right_inv hx.2

/-- **Straight pairs restrict to open subsets.** -/
theorem IsStraightPair.opens (h : IsStraightPair (d := d) Tα Tβ) :
    IsStraightPair (d := d) (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) := by
  have key : ∀ T : Set X, GLUB.IsFlattened (d := d) T →
      GLUB.IsFlattened (d := d) (((↑) : W → X) ⁻¹' T) := fun T hT z hz => by
    obtain ⟨c, hc, hzc, hcT⟩ := hT z hz
    exact ⟨c.subtypeRestr ⟨z⟩, subtypeRestr_mem_maximalAtlas W ⟨z⟩ hc,
      by rwa [OpenPartialHomeomorph.subtypeRestr_source], fun x hx =>
        hcT x (by rwa [OpenPartialHomeomorph.subtypeRestr_source] at hx)⟩
  refine ⟨key _ h.1, key _ h.2, fun z hz => ?_⟩
  obtain ⟨c, hc, hzc, hc0, hcT⟩ := h.exists_chart z hz
  exact ⟨c.subtypeRestr ⟨z⟩, subtypeRestr_mem_maximalAtlas W ⟨z⟩ hc,
    by rwa [OpenPartialHomeomorph.subtypeRestr_source], hc0, fun x hx =>
      hcT x (by rwa [OpenPartialHomeomorph.subtypeRestr_source] at hx)⟩

/-- A map into the tangent bundle of an open subset is smooth when it is in the whole space. -/
theorem contMDiffOn_tangentBundle_opens {E H A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A]
    {f : A → TangentBundle 𝓘(ℝ, Fin d → ℂ) W} {S : Set A}
    (h : ContMDiffOn I 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨((f a).1 : X), (f a).2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) S) :
    ContMDiffOn I 𝓘(ℝ, Fin d → ℂ).tangent ∞ f S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · exact fun a ha => ha.elim
  set s : X → W := fun z => if hz : z ∈ W then ⟨z, hz⟩ else (f a₀).1 with hs_def
  have hsv : ∀ b : W, s b = b := fun b => dif_pos b.2
  have hs : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ s W := fun z hz =>
    (ContMDiffWithinAt.subtypeVal_comp_iff W s _ z).1 ((contMDiffWithinAt_id (x := z)).congr
      (fun q hq => congrArg Subtype.val (hsv ⟨q, hq⟩)) (congrArg Subtype.val (hsv ⟨z, hz⟩)))
  have hu : UniqueMDiffOn 𝓘(ℝ, Fin d → ℂ) (W : Set X) := W.2.uniqueMDiffOn
  refine ((hs.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu).comp h
    (fun a _ => (f a).1.2)).congr fun a _ => ?_
  have hd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) s ((f a).1 : X) :=
    (hs.contMDiffAt (W.2.mem_nhds (f a).1.2)).mdifferentiableAt (by simp)
  have hid : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) s ((f a).1 : X) =
      ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
    have h1 := mfderiv_comp (f a).1 hd
      ((contMDiff_subtype_val (n := ∞) (f a).1).mdifferentiableAt (by simp))
    rw [show s ∘ Subtype.val = id from funext hsv, mfderiv_id, mfderiv_opens_val] at h1
    exact h1.symm
  rw [Function.comp_apply, tangentMapWithin_eq_tangentMap (hu _ (f a).1.2) hd]
  refine (congrArg (fun b => (⟨b, (f a).2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) W))
    (hsv (f a).1)).symm.trans ?_
  refine (Bundle.TotalSpace.mk_inj (F := Fin d → ℂ)).2 ?_
  exact (DFunLike.congr_fun hid (f a).2).symm

/-- A path of almost complex structures restricts to an open subset. -/
theorem isAlmostComplexPath_restrictPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (h : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (restrictPath W J) := by
  refine ⟨fun s hs w => h.1 s hs w, contMDiffOn_tangentBundle_opens W ?_⟩
  refine ((h.2.comp (contMDiffOn_fst.prodMk ((contMDiff_subtype_val.contMDiff_tangentMap (m := ∞)
    le_rfl).comp_contMDiffOn contMDiffOn_snd)) fun a ha => ⟨ha.1, mem_univ _⟩)).congr fun a _ => ?_
  exact (Bundle.TotalSpace.mk_inj (F := Fin d → ℂ)).2
    (congrArg (J a.1 (a.2.1 : X)) (DFunLike.congr_fun (mfderiv_opens_val W a.2.1) a.2.2).symm)

/-- **Tamed paths restrict to open subsets.** -/
theorem isTamedPath_restrictPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (h : IsTamedPath Tα Tβ J) :
    IsTamedPath (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) (restrictPath W J) := by
  refine ⟨isAlmostComplexPath_restrictPath W h.1, fun w => ?_⟩
  rw [tangentVectors_preimage_val, tangentVectors_preimage_val]
  exact h.2 w

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **Phases restrict to open subsets.** -/
theorem isPhasedPair_opens {ν : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : X → ℝ}
    (h : IsPhasedPair ν Tα Tβ gα gβ) :
    IsPhasedPair (fun w : W => ν w) (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ)
      (fun w => gα w) fun w => gβ w := by
  have he : ∀ z : W, ∀ b ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target,
      b ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X)).target ∧
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X)).symm b = (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b := by
    intro z b hb
    have hs := (mem_extChartAt_opens_source W z _).1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_target hb)
    have hr : extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X) ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b : X) = b :=
      (extChartAt_opens_apply W z _).symm.trans ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).right_inv hb)
    refine ⟨hr ▸ (extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X)).map_source hs, ?_⟩
    conv_lhs => rw [← hr]
    exact (extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X)).left_inv hs
  have hV : ∀ z : W, ∀ a ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target ×ˢ univ,
      volumeInChart (fun w : W => ν w) z a = volumeInChart ν (z : X) a := by
    intro z a ha
    have hc : chartDeriv (d := d) z ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm a.1) =
        chartDeriv (d := d) (z : X) ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm a.1 : X) := by
      rw [chartDeriv, chartDeriv, ← mfderiv_comp_opens_val]
      rw [show ⇑(extChartAt 𝓘(ℝ, Fin d → ℂ) z) = fun b : W => extChartAt 𝓘(ℝ, Fin d → ℂ) (z : X) b
        from funext (extChartAt_opens_apply W z)]
    rw [volumeInChart, volumeInChart, (he z a.1 ha.1).2, hc]
  refine ⟨fun z => ((h.continuousOn z).mono (prod_mono (fun b hb => (he z b hb).1)
      Subset.rfl)).congr (hV z), fun z => h.ne_zero z,
    h.continuousOn_fst.comp continuous_subtype_val.continuousOn fun _ hw => hw,
    h.continuousOn_snd.comp continuous_subtype_val.continuousOn fun _ hw => hw, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [tangentVectors_preimage_val]
    exact h.phase_fst z hz
  · rw [tangentVectors_preimage_val]
    exact h.phase_snd z hz

end SeidelSmith
