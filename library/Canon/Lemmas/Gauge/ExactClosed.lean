/-
A one-form that is exact near a point for a flat one-form is closed there.
-/
import Canon.Gauge.FlatConnectionSpace
import Canon.Lemmas.Gauge.FormInChart
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The covariant exterior derivative of a covariantly exact form

If near a point `p` a one-form `η` with values in the Lie algebra is `dξ + [Θ, ξ]` for a smooth
function `ξ`, then `dη + [Θ ∧ η]` at `p` is the bracket of the curvature of `Θ` with `ξ p`; so it
vanishes when `Θ` is flat at `p`.

## Main results

* `PrincipalBundle.covariantExtDerivOneForm_eq_zero_of_exact`: exact forms are closed.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {Θ η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}

/-- A form that near `p` is `dξ + [Θ, ξ]` is closed at `p` when `Θ` is flat there. -/
theorem covariantExtDerivOneForm_eq_zero_of_exact {p : P.E}
    (hΘ : DifferentiableWithinAt ℝ (LieGroup.formInChart I I' Θ p) (range I') (extChartAt I' p p))
    (hη : DifferentiableWithinAt ℝ (LieGroup.formInChart I I' η p) (range I') (extChartAt I' p p))
    (hflat : ∀ v w, LieGroup.curvatureForm I I' Θ p v w = 0) {ξ : P.E → GroupLieAlgebra I G}
    {O : Set P.E} (hO : IsOpen O) (hpO : p ∈ O)
    (hξ : ContMDiffOn I' 𝓘(ℝ, E) ∞ (fun q => @id E (ξ q)) O)
    (h : ∀ q ∈ O, ∀ w, η q w =
      @id (GroupLieAlgebra I G) (mfderiv I' 𝓘(ℝ, E) (fun q => @id E (ξ q)) q w) + ⁅Θ q w, ξ q⁆)
    (v w : TangentSpace I' p) : covariantExtDerivOneForm I I' Θ η p v w = 0 := by
  revert v w
  suffices hgoal : ∀ v w : E', covariantExtDerivOneForm I I' Θ η p v w = 0 from
    fun v w => hgoal v w
  intro v w
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set e := extChartAt I' p with he
  set T : Set E' := e.target ∩ e.symm ⁻¹' O with hT
  have hp : e p ∈ e.target := mem_extChartAt_target p
  have hpT : e p ∈ T := ⟨hp, by simpa [he] using hpO⟩
  have hTn : T ∈ 𝓝[range I'] (e p) := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin p) ?_
    refine mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm (I := I') p).preimage_mem_nhds ?_)
    exact hO.mem_nhds (by simpa [he] using hpO)
  let L : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
    LinearMap.mk₂ ℝ (fun X Y => ⁅X, Y⁆) add_lie smul_lie lie_add lie_smul
  let β : E →L[ℝ] E →L[ℝ] E := LinearMap.toContinuousBilinearMap
    (show E →ₗ[ℝ] E →ₗ[ℝ] E from L)
  -- the forms and the function in the chart
  let A : E' → E' → E := fun z b => @id E (LieGroup.formInChart I I' Θ p z ![b])
  let B : E' → E' → E := fun z b => @id E (LieGroup.formInChart I I' η p z ![b])
  let f : E' → E := fun z => @id E (ξ (e.symm z))
  have hf : ContDiffOn ℝ ∞ f T := contMDiffOn_iff_contDiffOn.1
    (hξ.comp ((contMDiffOn_extChartAt_symm (n := ∞) p).mono inter_subset_left) fun z hz => hz.2)
  have hTu : UniqueDiffOn ℝ T := by
    obtain ⟨O', hO', hO'e⟩ : ∃ O', IsOpen O' ∧ e.target ∩ e.symm ⁻¹' O = e.target ∩ O' :=
      (continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I') p) O hO).imp fun O' h =>
        ⟨h.1, by rw [inter_comm e.target, h.2, inter_comm]⟩
    rw [hT, hO'e]
    exact (uniqueDiffOn_extChartAt_target (I := I') p).inter hO'
  have hTr : T ⊆ range I' := inter_subset_left.trans (extChartAt_target_subset_range p)
  have hTn' : ∀ z ∈ T, T ∈ 𝓝[range I'] z := fun z hz => inter_mem
    (extChartAt_target_mem_nhdsWithin_of_mem hz.1)
    (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm'' hz.1).preimage_mem_nhds (hO.mem_nhds hz.2)))
  have hd : ∀ z ∈ T, DifferentiableWithinAt ℝ f (range I') z := fun z hz =>
    ((hf z hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin (hTn' z hz)
  have hB : ∀ b, ∀ z ∈ T, B z b = fderivWithin ℝ f (range I') z b + β (A z b) (f z) := by
    intro b z hz
    have h1 := h (e.symm z) hz.2 (mfderivWithin 𝓘(ℝ, E') I' e.symm (range I') z b)
    have h2 := mfderiv_comp_mfderivWithin_of_eq (g := fun q => @id E (ξ q)) (f := e.symm) (x := z)
      ((hξ.contMDiffAt (hO.mem_nhds hz.2)).mdifferentiableAt (by simp))
      (mdifferentiableWithinAt_extChartAt_symm hz.1) (I'.uniqueMDiffOn z (hTr hz)) rfl
    rw [mfderivWithin_eq_fderivWithin] at h2
    have h3 := congrArg (fun φ : E' →L[ℝ] E => φ b) h2
    show @id E (η (e.symm z) (mfderivWithin 𝓘(ℝ, E') I' e.symm (range I') z b)) = _
    exact h1.trans (congrArg₂ (· + ·) h3.symm rfl)
  -- the derivatives
  set x := e p
  have hu : UniqueDiffWithinAt ℝ (range I') x := I'.uniqueDiffOn _ (mem_range_self _)
  have hfd : DifferentiableWithinAt ℝ f (range I') x := hd x hpT
  have hDf : DifferentiableWithinAt ℝ (fderivWithin ℝ f (range I')) (range I') x := by
    have h1 : ContDiffWithinAt ℝ ∞ (fderivWithin ℝ f T) T x :=
      hf.fderivWithin hTu (by simp) x hpT
    refine (((h1.differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hTn)
      |>.congr_of_eventuallyEq ?_ ?_)
    · filter_upwards [hTn] with z hz
      exact fderivWithin_congr_set' z (Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (by
          filter_upwards [mem_nhdsWithin_iff_eventually.1 (hTn' z hz)] with y hy
          exact propext ⟨fun hy' => hy hy', fun hy' => hTr hy'⟩))
    · exact fderivWithin_congr_set (by
        filter_upwards [mem_nhdsWithin_iff_eventually.1 hTn] with y hy
        exact propext ⟨fun hy' => hy hy', fun hy' => hTr hy'⟩)
  have hA : ∀ b, DifferentiableWithinAt ℝ (fun z => A z b) (range I') x := fun b =>
    (ContinuousAlternatingMap.apply ℝ E' E ![b]).differentiableAt.comp_differentiableWithinAt x hΘ
  have hDB : ∀ b c, fderivWithin ℝ (fun z => B z b) (range I') x c =
      fderivWithin ℝ (fderivWithin ℝ f (range I')) (range I') x c b +
        (β (fderivWithin ℝ (fun z => A z b) (range I') x c) (f x) +
          β (A x b) (fderivWithin ℝ f (range I') x c)) := by
    intro b c
    have h1 : HasFDerivWithinAt
        (fun z => fderivWithin ℝ f (range I') z b + β (A z b) (f z))
        ((fderivWithin ℝ (fderivWithin ℝ f (range I')) (range I') x).flip b +
          (β.precompR E' (A x b) (fderivWithin ℝ f (range I') x) +
            β.precompL E' (fderivWithin ℝ (fun z => A z b) (range I') x) (f x))) (range I') x :=
      (((hDf.hasFDerivWithinAt).clm_apply (hasFDerivWithinAt_const b x _)).congr_fderiv
        (by ext; simp)).add
        (β.hasFDerivWithinAt_of_bilinear (hA b).hasFDerivWithinAt hfd.hasFDerivWithinAt)
    have h2 := h1.congr_of_eventuallyEq (f₁ := fun z => B z b)
      (eventually_of_mem hTn fun z hz => hB b z hz) (hB b x hpT)
    rw [h2.fderivWithin hu]
    simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL]
    abel
  have hsymm : fderivWithin ℝ (fderivWithin ℝ f (range I')) (range I') x v w =
      fderivWithin ℝ (fderivWithin ℝ f (range I')) (range I') x w v := by
    have hcd : ContDiffWithinAt ℝ ∞ f (range I') x :=
      (hf x hpT).mono_of_mem_nhdsWithin hTn
    exact hcd.isSymmSndFDerivWithinAt (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) I'.uniqueDiffOn
      (I'.range_subset_closure_interior (mem_range_self _)) (mem_range_self _) v w
  have hext : ∀ (θ : ∀ q : P.E, TangentSpace I' q →L[ℝ] GroupLieAlgebra I G),
      DifferentiableWithinAt ℝ (LieGroup.formInChart I I' θ p) (range I') x → ∀ b c : E',
      @id E (extDerivWithin (LieGroup.formInChart I I' θ p) (range I') x ![b, c]) =
        fderivWithin ℝ (fun z => @id E (LieGroup.formInChart I I' θ p z ![c])) (range I') x b -
        fderivWithin ℝ (fun z => @id E (LieGroup.formInChart I I' θ p z ![b])) (range I') x c := by
    intro θ hθ b c
    show extDerivWithin (LieGroup.formInChart I I' θ p) (range I') x ![b, c] = _
    rw [extDerivWithin_apply hθ hu, Fin.sum_univ_two]
    have h0 : Fin.removeNth (0 : Fin 2) ![b, c] = ![c] := by
      funext j
      fin_cases j
      rfl
    have h1 : Fin.removeNth (1 : Fin 2) ![b, c] = ![b] := by
      funext j
      fin_cases j
      rfl
    rw [h0, h1]
    simp [sub_eq_add_neg]
  have hΘat : ∀ b : E', A x b = @id E (Θ p b) := fun b => by
    show @id E (Θ (e.symm x) (mfderivWithin 𝓘(ℝ, E') I' e.symm (range I') x b)) = _
    rw [mfderivWithin_range_extChartAt_symm]
    exact congrArg (fun q => @id E ((Θ q : E' →L[ℝ] GroupLieAlgebra I G) b))
      ((extChartAt I' p).left_inv (mem_extChartAt_source p))
  have hηat : ∀ b : E', B x b = @id E (η p b) := fun b => by
    show @id E (η (e.symm x) (mfderivWithin 𝓘(ℝ, E') I' e.symm (range I') x b)) = _
    rw [mfderivWithin_range_extChartAt_symm]
    exact congrArg (fun q => @id E ((η q : E' →L[ℝ] GroupLieAlgebra I G) b))
      ((extChartAt I' p).left_inv (mem_extChartAt_source p))
  have hcurv : (fderivWithin ℝ (fun z => A z w) (range I') x v -
      fderivWithin ℝ (fun z => A z v) (range I') x w) + β (A x v) (A x w) = 0 := by
    rw [← hext Θ hΘ v w, hΘat, hΘat]
    exact hflat v w
  have hjac : β (A x v) (β (A x w) (f x)) - β (A x w) (β (A x v) (f x)) =
      β (β (A x v) (A x w)) (f x) := by
    have key : ∀ X Y Z : GroupLieAlgebra I G, ⁅X, ⁅Y, Z⁆⁆ - ⁅Y, ⁅X, Z⁆⁆ = ⁅⁅X, Y⁆, Z⁆ :=
      fun X Y Z => (lie_lie X Y Z).symm
    exact key _ _ _
  have hmain : (fderivWithin ℝ (fun z => B z w) (range I') x v -
      fderivWithin ℝ (fun z => B z v) (range I') x w) +
        (β (A x v) (B x w) - β (A x w) (B x v)) = (0 : E) := by
    have hc := congrArg (fun u => β u (f x)) hcurv
    simp only [map_add, map_sub, map_zero, add_apply, sub_apply, zero_apply] at hc
    rw [hDB, hDB, hsymm, hB w x hpT, hB v x hpT, map_add, map_add]
    linear_combination (norm := abel) hc + hjac
  rw [← hext η hη v w, hΘat, hΘat, hηat, hηat] at hmain
  exact hmain

end PrincipalBundle
