/-
Paths of endomorphisms with smooth coefficients depend smoothly on their parameters.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.FamilyStructures
import Canon.Lemmas.HeegaardFloer.PathCoefficients

/-!
# Smooth dependence from coefficients

Paths of endomorphisms of the tangent spaces of a manifold whose coefficients in the charts are
smooth in the time, the point and a parameter depend smoothly on the parameter and the time.  So do
the fields on other manifolds that they are carried to by diffeomorphisms.

## Main result

* `FurtherProofs.FloerNaturality.dependsSmoothly_of_coefficients`: the smooth dependence.
-/

open scoped Manifold ContDiff Topology
open Set Function FloerAnalysis HeegaardFloer.PathCoefficients FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {P E X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]
  {I : P → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {T : Set P}

/-- The derivative of the inverse of a chart carries the coefficients to the endomorphism. -/
theorem mfderiv_symm_coefficients
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x₀ : X) {s : ℝ} {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y (coefficients J x₀ (s, y) v) =
      J s ((extChartAt 𝓘(ℝ, E) x₀).symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hy
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  exact ContinuousLinearMap.ext_iff.1 h _

/-- Fields that depend smoothly on a parameter do so after they are carried to other manifolds. -/
theorem dependsSmoothly_of_carried {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {E' Y : Q → Type*} [∀ q, NormedAddCommGroup (E' q)] [∀ q, NormedSpace ℝ (E' q)]
    [∀ q, TopologicalSpace (Y q)] [∀ q, ChartedSpace (E' q) (Y q)] {F : ∀ q, X → Y q}
    {N : ∀ q (y : Y q), TangentSpace 𝓘(ℝ, E' q) y →L[ℝ] TangentSpace 𝓘(ℝ, E' q) y}
    {J : Q → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {T : Set Q} {A : Set X}
    (h : DependsSmoothly (E := E) (E' := fun _ => E) (Y := fun _ => X) (fun _ => id) J T A)
    (hF : ∀ q ∈ T, ∀ x ∈ A, ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' q) (F q) x (J q x v) =
      N q (F q x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' q) (F q) x v)) :
    DependsSmoothly (E := E) (E' := E') F N T A := by
  obtain ⟨K, hK, hs⟩ := h
  refine ⟨K, fun q hq x hx v => ?_, hs⟩
  have := hK q hq x hx v
  simp only [mfderiv_id] at this
  exact (congrArg _ this).trans (hF q hq x hx v)

/-- **Smooth dependence from coefficients.**  Paths whose coefficients are smooth in the parameter,
the time and the point depend smoothly on the parameter and the time. -/
theorem dependsSmoothly_of_coefficients
    (h : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => coefficients (I b.1) x₀ b.2)
      (T ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))) :
    DependsSmoothly (E := E) (E' := fun _ : P × ℝ => E) (Y := fun _ => X) (fun _ => id)
      (fun q => I q.1 q.2) (T ×ˢ Icc (0 : ℝ) 1) univ := by
  have hloc : ∀ x₀ : X, ∀ y ∈ (extChartAt 𝓘(ℝ, E) x₀).target,
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀).symm y := fun x₀ y hy =>
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (chartAt E x₀).symm
      (contMDiffOn_chart_symm (x := x₀)) (contMDiffOn_chart (x := x₀)) (by simpa using hy)
  refine .of_forall (fun p _ z _ => ?_) fun x₀ _ => ?_
  · rw [mfderiv_id]
    exact injective_id
  · have hK : ContDiffOn ℝ ∞ (fun x : (P × ℝ) × E => coefficients (I x.1.1) x₀ (x.1.2, x.2))
        ((T ×ˢ Icc (0 : ℝ) 1) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) :=
      (h x₀).comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
          fun q hq => ⟨hq.1.1, hq.1.2, hq.2⟩
    obtain ⟨u, hu, H⟩ := DependsSmoothly.exists_of_comp (E := E) (E' := fun _ : P × ℝ => E)
      (Y := fun _ => X) (F := fun _ => id) (N := fun q => I q.1 q.2) (T := T ×ˢ Icc (0 : ℝ) 1)
      (extChartAt_target_mem_nhds x₀) (hloc x₀ _ (mem_extChartAt_target x₀))
      (fun _ _ y hy => (hloc x₀ y hy).mdifferentiableAt (by simp))
      ⟨fun q y => coefficients (E := E) (I q.1) x₀ (q.2, y),
        fun q _ y hy v => mfderiv_symm_coefficients (E := E) (I q.1) x₀ hy v,
        contMDiffOn_tangent_of_contDiffOn
          (K := fun (q : P × ℝ) y => coefficients (I q.1) x₀ (q.2, y)) hK⟩
    rw [extChartAt_to_inv] at hu
    exact ⟨u, hu, H.mono subset_rfl inter_subset_right⟩

end FurtherProofs.FloerNaturality
