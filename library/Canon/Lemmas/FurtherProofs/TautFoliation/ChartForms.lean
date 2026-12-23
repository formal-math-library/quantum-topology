/-
Signs of three-forms in a chart of a three-manifold.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Signs of three-forms in a chart

* `FurtherProofs.TautFoliation.eventually_isPositiveAt`: positivity of a three-form is open.
* `FurtherProofs.TautFoliation.exists_isPositiveAt_smul_volumeForm3`: on a connected part of a
  chart the determinant has one sign.
-/

open Set Filter Module Manifold.LocalCohomology GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A form whose reading in the chart at a point is continuous there has continuous values on the
frames moved by the changes of coordinates. -/
theorem continuousAt_apply_tangentCoordChange {k : ℕ}
    {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ} {x₀ : M}
    (hΩ : ContinuousAt (Manifold.formInChartB (𝓡 3) x₀ Ω) (extChartAt (𝓡 3) x₀ x₀))
    (v : Fin k → Space3) :
    ContinuousAt (fun x => Ω x fun i => tangentCoordChange (𝓡 3) x₀ x x (v i)) x₀ := by
  have h : ContinuousAt (fun x =>
      Manifold.formInChartB (𝓡 3) x₀ Ω (extChartAt (𝓡 3) x₀ x) v) x₀ :=
    ((ContinuousAlternatingMap.apply ℝ Space3 ℝ v).continuous.continuousAt).comp
      (hΩ.comp (continuousAt_extChartAt x₀))
  refine h.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx
  rw [Manifold.formInChart_apply, (extChartAt (𝓡 3) x₀).left_inv hx]

/-- Positivity of a three-form is open where the form is continuous. -/
theorem eventually_isPositiveAt {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ} {x₀ : M}
    (hΩ : ∀ v : Fin 3 → Space3,
      ContinuousAt (fun x => Ω x fun i => tangentCoordChange (𝓡 3) x₀ x x (v i)) x₀)
    (h : IsPositiveAt o Ω x₀) : ∀ᶠ x in 𝓝 x₀, IsPositiveAt o Ω x := by
  obtain ⟨b₀, h₀⟩ := exists_positive_basis o x₀
  filter_upwards [eventually_exists_positive_frame x₀ h₀, (hΩ (frame b₀)).eventually
    (lt_mem_nhds ((apply_frame_self Ω x₀ (frame b₀)).symm ▸ h b₀ h₀))] with x hx hpos
  obtain ⟨b, hb, hbe⟩ := hx
  refine (isPositiveAt_iff Ω hb).2 ?_
  rwa [funext hbe]

/-- The determinant, as a continuous three-form on Euclidean space. -/
def volumeForm3 : Space3 [⋀^Fin 3]→L[ℝ] ℝ :=
  ⟨⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.toMultilinearMap,
    Manifold.continuous_basis_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis⟩,
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.map_eq_zero_of_eq'⟩

/-- Every three-form on Euclidean space is a multiple of the determinant. -/
theorem eq_smul_volumeForm3 (τ : Space3 [⋀^Fin 3]→L[ℝ] ℝ) :
    τ = τ (EuclideanSpace.basisFun (Fin 3) ℝ) • volumeForm3 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h := DFunLike.congr_fun (τ.toAlternatingMap.eq_smul_basis_det
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) v
  simp only [OrthonormalBasis.coe_toBasis] at h
  exact h

/-- On a connected part of a chart the determinant has one sign. -/
theorem exists_isPositiveAt_smul_volumeForm3 {c : M} {C : Set Space3} (hC : IsPreconnected C)
    (hCt : C ⊆ (extChartAt (𝓡 3) c).target) : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ z ∈ C,
      IsPositiveAt o (chartForm (𝓡 3) c fun _ => ε • volumeForm3)
        ((extChartAt (𝓡 3) c).symm z) := by
  set e := extChartAt (𝓡 3) c
  let A : ℝ → Set Space3 := fun ε => {z | z ∈ e.target ∧
      IsPositiveAt o (chartForm (𝓡 3) c fun _ => ε • volumeForm3) (e.symm z)}
  have hopen : ∀ ε : ℝ, IsOpen (A ε) := fun ε => by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have hs : e.symm z ∈ e.source := e.map_target hz.1
    have h1 : ContinuousAt e.symm z := continuousAt_extChartAt_symm'' hz.1
    have h2 := contDiffWithinAt_chartForm (I := 𝓡 3) (θ := fun _ => ε • volumeForm3) hs
      contDiffWithinAt_const
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h2
    filter_upwards [(isOpen_extChartAt_target c).mem_nhds hz.1, h1.eventually
      (eventually_isPositiveAt (continuousAt_apply_tangentCoordChange h2.continuousAt) hz.2)]
      with z' h2 h3 using ⟨h2, h3⟩
  have hval : ∀ (ε : ℝ) {x : M} (v : Fin 3 → TangentSpace (𝓡 3) x),
      chartForm (𝓡 3) c (fun _ => ε • volumeForm3) x v =
        ε * volumeForm3 fun i => tangentCoordChange (𝓡 3) x c x (v i) := fun _ _ _ => rfl
  have hdisj : Disjoint (A 1) (A (-1)) := by
    refine disjoint_left.2 fun z h1 h2 => ?_
    obtain ⟨b, hb⟩ := exists_positive_basis o (e.symm z)
    have h3 := h1.2 b hb
    have h4 := h2.2 b hb
    rw [hval] at h3 h4
    linarith
  have hcov : C ⊆ A 1 ∪ A (-1) := fun z hz => by
    have hs : e.symm z ∈ e.source := e.map_target (hCt hz)
    obtain ⟨b, hb⟩ := exists_positive_basis o (e.symm z)
    have hne : volumeForm3 (fun i => tangentCoordChange (𝓡 3) (e.symm z) c (e.symm z) (frame b i)) ≠
        0 := by
      have hs' : e.symm z ∈ (chartAt Space3 c).source := by rwa [← extChartAt_source (𝓡 3) c]
      let b₁ : Basis (Fin (finrank ℝ Space3)) ℝ Space3 :=
        b.map (Manifold.tangentCoordChangeEquiv (I := 𝓡 3) hs')
      have h1 := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det
        (b₁.reindex (finCongr finrank_euclideanSpace_fin))).ne_zero
      rw [Basis.coe_reindex] at h1
      exact h1
    rcases hne.lt_or_gt with h | h
    · exact Or.inr ⟨hCt hz, (isPositiveAt_iff _ hb).2 (by rw [hval]; linarith)⟩
    · exact Or.inl ⟨hCt hz, (isPositiveAt_iff _ hb).2 (by rw [hval]; linarith)⟩
  rcases hC.subset_or_subset (hopen 1) (hopen (-1)) hdisj hcov with h | h
  · exact ⟨1, one_ne_zero, fun z hz => (h hz).2⟩
  · exact ⟨-1, by norm_num, fun z hz => (h hz).2⟩

end FurtherProofs.TautFoliation
