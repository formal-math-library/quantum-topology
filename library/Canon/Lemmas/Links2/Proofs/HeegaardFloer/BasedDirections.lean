/-
The directions of perturbation of the paths of a based diagram and the official ones.
-/
import Canon.Lemmas.FloerApplications.Based.TR.Genericity
import Canon.Published2.AlmostComplexPath.Basic

/-!
# Directions of perturbation of a path of almost complex structures

`FarFloer.Based.NearlySymmetricData.DirectionOf A` is the type of the smooth paths `Y` of
endomorphisms of the tangent spaces that vanish on the open set of the data `A`; they perturb every
path `J` of almost complex structures, with the commutator of `Y` and `J` as velocity.  The official
directions `Published2.AlmostComplexPath.directions` are the tangent vectors at a path `J`
themselves, the smooth paths of endomorphisms that anticommute with `J`.  The latter are exactly the
commutators.

## Main results

* `Published2.Links.BasedPaths.mem_directions_iff`
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BasedPaths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A path of endomorphisms acts smoothly on the tangent bundle exactly when its coefficients are
smooth in every chart. -/
theorem contMDiffOn_iff_coefficients [FiniteDimensional ℝ E] {K : EndomorphismPath 𝓘(ℝ, E) X} :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, K a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (Icc (0 : ℝ) 1 ×ˢ univ) ↔
      ∀ x₀, ContDiffOn ℝ ∞ (coefficients K x₀)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  refine ⟨contDiffOn_coefficients, fun h => ?_⟩
  have := FloerAnalysis.contMDiffOn_of_coefficients (P := ℝ) (U := univ) (J := fun _ => K)
    fun x₀ => (h x₀).comp contDiff_snd.contDiffOn fun a ha => ha.2
  exact this.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id).contMDiffOn
    fun a ha => ⟨trivial, ha⟩

/-- For a path `J` of almost complex structures, the official perturbations that vanish on `V` are
the commutators with `J`, at the times between `0` and `1`, of the paths of endomorphisms that
vanish on `V`. -/
theorem mem_directions_iff_exists_commutator [FiniteDimensional ℝ E] {V : Set X}
    {J K : EndomorphismPath 𝓘(ℝ, E) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) :
    K ∈ AlmostComplexPath.directions V J ↔ ∃ Y : EndomorphismPath 𝓘(ℝ, E) X,
      (∀ x₀, ContDiffOn ℝ ∞ (coefficients Y x₀)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) ∧ (∀ s, ∀ x ∈ V, Y s x = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, K s x = Y s x ∘L J s x - J s x ∘L Y s x := by
  constructor
  · rintro ⟨hK, hKJ⟩
    refine ⟨fun s x => if s ∈ Icc (0 : ℝ) 1 then (-(1 / 2) : ℝ) • (K s x ∘L J s x) else 0,
      fun x₀ => ?_, fun s x hx => ?_, fun s hs x => ?_⟩
    · refine ContDiffOn.congr
        (f := fun p => (-(1 / 2) : ℝ) • (coefficients K x₀ p ∘L coefficients J x₀ p))
        (((contMDiffOn_iff_coefficients.1 hK x₀).clm_comp
          (contDiffOn_coefficients hJ.2 x₀)).const_smul _) fun p hp => ?_
      rw [← coefficients_comp K J x₀ hp.2, coefficients, if_pos hp.1]
      exact ContinuousLinearMap.ext fun v => map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm p.2)) _ _
    · beta_reduce
      split_ifs with hs
      · rw [(hKJ s hs x).2 hx, ContinuousLinearMap.zero_comp, smul_zero]
      · rfl
    · have h1 : ∀ v, J s x (K s x v) = -K s x (J s x v) := fun v =>
        congrArg (fun A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x => A v) (hKJ s hs x).1
      refine ContinuousLinearMap.ext fun v => ?_
      beta_reduce
      rw [if_pos hs]
      have h2 : K s x v = (-(1 / 2) : ℝ) • K s x (J s x (J s x v)) -
          J s x ((-(1 / 2) : ℝ) • K s x (J s x v)) := by
        rw [map_smul, h1, hJ.1 s hs, map_neg]
        module
      exact h2
  · rintro ⟨Y, hY, hYV, hK⟩
    refine ⟨?_, fun s hs x => ⟨?_, fun hx => ?_⟩⟩
    · refine contMDiffOn_iff_coefficients.2 fun x₀ => ContDiffOn.congr
        (f := fun p => coefficients Y x₀ p ∘L coefficients J x₀ p -
          coefficients J x₀ p ∘L coefficients Y x₀ p)
        (((hY x₀).clm_comp (contDiffOn_coefficients hJ.2 x₀)).sub
          ((contDiffOn_coefficients hJ.2 x₀).clm_comp (hY x₀))) fun p hp => ?_
      rw [← coefficients_comp Y J x₀ hp.2, ← coefficients_comp J Y x₀ hp.2]
      simp only [coefficients]
      rw [hK _ hp.1]
      exact ContinuousLinearMap.ext fun v => map_sub (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm p.2)) _ _
    · refine ContinuousLinearMap.ext fun v => ?_
      rw [hK s hs]
      have h2 : J s x (Y s x (J s x v) - J s x (Y s x v)) =
          -(Y s x (J s x (J s x v)) - J s x (Y s x (J s x v))) := by
        rw [map_sub, hJ.1 s hs, hJ.1 s hs, map_neg]
        module
      exact h2
    · rw [hK s hs, hYV s x hx, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
        sub_zero]

/-- **The directions of the proofs and the official ones**: the official perturbations of a path `J`
for the data of a based diagram, unchanged on the open set of the data, are the commutators with
`J`, at the times between `0` and `1`, of the directions of perturbation of the proofs. -/
theorem mem_directions_iff {D : FarFloer.Based.BasedDiagram}
    (A : FarFloer.Based.NearlySymmetricData D) (J : A.PathsOf)
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} :
    K ∈ AlmostComplexPath.directions A.nearDiagonal J.1 ↔ ∃ Y : A.DirectionOf,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, K s x = Y.1 s x ∘L J.1 s x - J.1 s x ∘L Y.1 s x := by
  rw [mem_directions_iff_exists_commutator J.2.1]
  exact ⟨fun ⟨Y, hY, hV, h⟩ => ⟨⟨Y, hY, hV⟩, h⟩,
    fun ⟨Y, h⟩ => ⟨Y.1, Y.2.contDiffOn, Y.2.eq_zero, h⟩⟩

end Published2.Links.BasedPaths
