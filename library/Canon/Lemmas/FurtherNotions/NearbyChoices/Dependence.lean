/-
Fields of endomorphisms that depend smoothly on a parameter converge.
-/
import Canon.Lemmas.FurtherNotions.NearbyChoices.Transfer
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily

/-!
# Convergence of smoothly dependent fields

Fields of endomorphisms that are read on one manifold and depend smoothly on a parameter converge
with all derivatives when the parameter does.

## Main result

* `FurtherNotions.tendstoOver_of_dependsSmoothly`: the convergence over an open set.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients Set Function Filter
open FloerAnalysis FloerAnalysis.PathSpace

noncomputable section

namespace FurtherNotions

/-- **Smoothly dependent fields converge.**  Over an open set on which paths are the fields of
values of the parameter that converge, so do the paths. -/
theorem tendstoOver_of_dependsSmoothly {E X P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {E' Y : P → Type*} [∀ p, NormedAddCommGroup (E' p)]
    [∀ p, NormedSpace ℝ (E' p)] [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace (E' p) (Y p)]
    {F : ∀ p, X → Y p}
    {N : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y} {A : Set X}
    (hA : IsOpen A) (h : DependsSmoothly (E := E) (E' := E') F N univ A)
    (hF : ∀ p, ∀ x ∈ A, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) x)
    (hinj : ∀ p, ∀ x ∈ A, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) x)) {l : Filter ι}
    {σ : ι → P} {p₀ : P} (hσ : Tendsto σ l (𝓝 p₀)) {J : ι → EndomorphismPath 𝓘(ℝ, E) X}
    {J₀ : EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, ∀ v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' (σ i)) (F (σ i)) x (J i r x v) =
        N (σ i) (F (σ i) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' (σ i)) (F (σ i)) x v))
    (hJ₀ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, ∀ v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p₀) (F p₀) x (J₀ r x v) =
        N p₀ (F p₀ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p₀) (F p₀) x v)) : TendstoOver l J J₀ A := by
  intro x₀ k C hC hCA
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set T : Set E := φ.target ∩ φ.symm ⁻¹' A with hTdef
  have hT : IsOpen T := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) hA
  have hTsub : T ⊆ φ.target := inter_subset_left
  have hφd : ∀ z ∈ T, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z := fun z hz =>
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz.1)).mdifferentiableAt (by simp)
  obtain ⟨K, hKs, hK⟩ := (h.comp (m := φ.symm) (A₁ := T) (fun z hz => hz.2) (fun z hz =>
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (chartAt E x₀).symm
      (contMDiffOn_chart_symm (x := x₀)) (contMDiffOn_chart (x := x₀))
      (by simpa [hφ] using hz.1)) fun p _ x hx => hF p x hx).exists_contDiffOn
  have key : ∀ {p : P} {I : EndomorphismPath 𝓘(ℝ, E) X}, (∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, ∀ v,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) x (I r x v) =
        N p (F p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) x v)) →
      EqOn (coefficients I x₀) (fun q => K p q.2) (Icc (0 : ℝ) 1 ×ˢ T) := by
    intro p I hI q hq
    refine ContinuousLinearMap.ext fun v => ?_
    have hc : ∀ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p ∘ φ.symm) q.2 w =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) (φ.symm q.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm q.2 w) :=
      fun w => DFunLike.congr_fun (mfderiv_comp q.2 (hF p _ hq.2.2) (hφd q.2 hq.2)) w
    have h1 := (hc (K p q.2 v)).symm.trans ((hK p (mem_univ p) q.2 hq.2 v).trans
      (congrArg (N p (F p (φ.symm q.2))) (hc v)))
    have h2 := hinj p _ hq.2.2 (h1.trans (hI q.1 hq.1 _ hq.2.2 _).symm)
    have hinv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hq.2.1
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hinv
    exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm q.2)) h2.symm).trans
      (DFunLike.congr_fun hinv (K p q.2 v))
  have hus : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ T) :=
    (uniqueDiffOn_Icc zero_lt_one).prod hT.uniqueDiffOn
  have hlim := (tendstoUniformlyOn_iteratedFDerivWithin_section isOpen_univ hus
    (F := fun a : P × (ℝ × E) => K a.1 a.2.2) (hKs.comp (contDiff_fst.prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn fun a ha => ⟨ha.1, ha.2.2⟩) k (mem_univ p₀) hC
      fun q hq => ⟨(hCA hq).1, (hCA hq).2⟩)
  rw [nhdsWithin_univ] at hlim
  have hd : ∀ {p : P} {I : EndomorphismPath 𝓘(ℝ, E) X},
      EqOn (coefficients I x₀) (fun q => K p q.2) (Icc (0 : ℝ) 1 ×ˢ T) → ∀ q ∈ C,
        iteratedFDerivWithin ℝ k (fun q => K p q.2) (Icc (0 : ℝ) 1 ×ˢ T) q =
          coeffDeriv I x₀ k q := fun hI q hq =>
    (iteratedFDerivWithin_congr hI ⟨(hCA hq).1, (hCA hq).2⟩ k).symm.trans
      (iteratedFDerivWithin_Icc_prod_of_subset hT hTsub _ k (hCA hq).2)
  refine (TendstoUniformlyOn.congr (fun u hu => hσ.eventually (hlim u hu)) ?_).congr_right
    fun q hq => hd (key hJ₀) q hq
  exact Eventually.of_forall fun i q hq => hd (key (hJ i)) q hq

end FurtherNotions
