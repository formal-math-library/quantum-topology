import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Frames of the kernels of a family of linear maps of constant rank

Near a parameter at which the rank of a family of linear maps between finite-dimensional spaces is
locally constant, projections onto the kernels and with the images as kernels are smooth functions
of the map, and the images of a family with images of constant dimension have bases given by
fixed vectors.

* `LinearFamily.exists_contDiffAt_projections`
* `LinearFamily.exists_frame`
-/

namespace LinearFamily

open Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Near a parameter at which the rank of a continuous family `A` of linear maps is locally
constant there are smooth functions `P`, `Q` of a linear map with `range (P (A x)) = ker (A x)` and
`ker (Q (A x)) = range (A x)`. -/
theorem exists_contDiffAt_projections (A : X → V →L[ℝ] W) (x₀ : X) (hA : ContinuousAt A x₀)
    (hr : ∀ᶠ x in 𝓝 x₀, Module.finrank ℝ (LinearMap.range (A x).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (A x₀).toLinearMap)) :
    ∃ (P : (V →L[ℝ] W) → V →L[ℝ] V) (Q : (V →L[ℝ] W) → W →L[ℝ] W),
      ContDiffAt ℝ ∞ P (A x₀) ∧ ContDiffAt ℝ ∞ Q (A x₀) ∧
      ∀ᶠ x in 𝓝 x₀, LinearMap.range (P (A x)).toLinearMap = LinearMap.ker (A x).toLinearMap ∧
        LinearMap.ker (Q (A x)).toLinearMap = LinearMap.range (A x).toLinearMap := by
  set r := Module.finrank ℝ (LinearMap.range (A x₀).toLinearMap) with hrdef
  obtain b := Module.finBasis ℝ (LinearMap.range (A x₀).toLinearMap)
  have hb : ∀ i, ∃ v, A x₀ v = b i := fun i => (b i).2
  choose v hv using hb
  let s : (Fin r → ℝ) →L[ℝ] V := (Fintype.linearCombination ℝ v).toContinuousLinearMap
  have hinj : Function.Injective ((A x₀).toLinearMap ∘ₗ s.toLinearMap) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 : ∑ i, c i • b i = 0 := by
      refine Subtype.ext ?_
      simpa [s, Fintype.linearCombination_apply, map_sum, map_smul, hv] using hc
    exact funext fun i => Fintype.linearIndependent_iff.1 b.linearIndependent c h1 i
  obtain ⟨π₀, hπ⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hinj)
  let π : W →L[ℝ] (Fin r → ℝ) := π₀.toContinuousLinearMap
  let M : X → (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := fun x => π.comp ((A x).comp s)
  have hM₀ : M x₀ = 1 := ContinuousLinearMap.ext fun c => LinearMap.congr_fun hπ c
  have hMc : ContinuousAt M x₀ :=
    ContinuousAt.clm_comp continuousAt_const (hA.clm_comp continuousAt_const)
  have hMu : ∀ᶠ x in 𝓝 x₀, IsUnit (M x) := by
    refine hMc.eventually (Units.isOpen.mem_nhds ?_)
    rw [hM₀]
    exact isUnit_one
  have hinv : ContDiffAt ℝ ∞ (fun B : V →L[ℝ] W => Ring.inverse (π.comp (B.comp s))) (A x₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun B : V →L[ℝ] W => π.comp (B.comp s)) (A x₀) :=
      contDiffAt_const.clm_comp (contDiffAt_id.clm_comp contDiffAt_const)
    refine ContDiffAt.comp (A x₀) (g := Ring.inverse) ?_ h1
    have h2 : π.comp ((A x₀).comp s) =
        ((1 : ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ))ˣ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) := hM₀
    rw [h2]
    exact contDiffAt_ringInverse ℝ _
  refine ⟨fun B => 1 - s.comp ((Ring.inverse (π.comp (B.comp s))).comp (π.comp B)),
    fun B => 1 - (B.comp s).comp ((Ring.inverse (π.comp (B.comp s))).comp π), ?_, ?_, ?_⟩
  · exact contDiffAt_const.sub (contDiffAt_const.clm_comp (hinv.clm_comp
      (contDiffAt_const.clm_comp contDiffAt_id)))
  · exact contDiffAt_const.sub ((contDiffAt_id.clm_comp contDiffAt_const).clm_comp
      (hinv.clm_comp contDiffAt_const))
  · filter_upwards [hr, hMu] with x hxr hu
    have hl : ∀ c, Ring.inverse (M x) (M x c) = c := fun c =>
      congrArg (fun T : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) => T c) (Ring.inverse_mul_cancel _ hu)
    have hAs : Function.Injective ((A x).toLinearMap ∘ₗ s.toLinearMap) := fun c d h => by
      have := congrArg (fun w => Ring.inverse (M x) (π w)) h
      exact (hl c).symm.trans (this.trans (hl d))
    have hrange : LinearMap.range ((A x).toLinearMap ∘ₗ s.toLinearMap) =
        LinearMap.range (A x).toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _) ?_
      rw [LinearMap.finrank_range_of_inj hAs, Module.finrank_fin_fun, hxr]
    constructor
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        obtain ⟨c, hc⟩ := hrange.ge (LinearMap.mem_range_self (A x).toLinearMap v)
        have hc' : A x (s c) = A x v := hc
        have : Ring.inverse (M x) (π (A x v)) = c := by rw [← hc']; exact hl c
        simp only [M] at this
        simp [LinearMap.mem_ker, this, hc']
      · intro v hv
        have hv' : A x v = 0 := hv
        exact ⟨v, by simp [hv']⟩
    · refine le_antisymm ?_ ?_
      · intro w hw
        have hw' : w - A x (s (Ring.inverse (M x) (π w))) = 0 := hw
        exact ⟨s (Ring.inverse (M x) (π w)), (sub_eq_zero.1 hw').symm⟩
      · rw [← hrange]
        rintro _ ⟨c, rfl⟩
        have : Ring.inverse (M x) (π (A x (s c))) = c := hl c
        simp only [M] at this
        simp [LinearMap.mem_ker, this]

omit [FiniteDimensional ℝ W] in
/-- A continuous family of linear maps whose images have locally constant dimension takes, near
the parameter, fixed vectors to bases of the images. -/
theorem exists_frame (P : X → V →L[ℝ] W) (x₀ : X) (hP : ContinuousAt P x₀)
    (hr : ∀ᶠ x in 𝓝 x₀, Module.finrank ℝ (LinearMap.range (P x).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (P x₀).toLinearMap)) :
    ∃ (r : ℕ) (v : Fin r → V), ∀ᶠ x in 𝓝 x₀,
      LinearIndependent ℝ (fun i => P x (v i)) ∧
      Submodule.span ℝ (Set.range fun i => P x (v i)) = LinearMap.range (P x).toLinearMap := by
  set r := Module.finrank ℝ (LinearMap.range (P x₀).toLinearMap) with hrdef
  obtain b := Module.finBasis ℝ (LinearMap.range (P x₀).toLinearMap)
  have hb : ∀ i, ∃ v, P x₀ v = b i := fun i => (b i).2
  choose v hv using hb
  let s : (Fin r → ℝ) →L[ℝ] V := (Fintype.linearCombination ℝ v).toContinuousLinearMap
  refine ⟨r, v, ?_⟩
  have hinj : ∀ᶠ x in 𝓝 x₀, Function.Injective ((P x).comp s) := by
    refine (hP.clm_comp continuousAt_const).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    change Function.Injective ((P x₀).comp s)
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 : ∑ i, c i • b i = 0 := by
      refine Subtype.ext ?_
      simpa [s, Fintype.linearCombination_apply, map_sum, map_smul, hv] using hc
    exact funext fun i => Fintype.linearIndependent_iff.1 b.linearIndependent c h1 i
  filter_upwards [hinj, hr] with x hxi hxr
  have hli : LinearIndependent ℝ (fun i => P x (v i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h2 : (P x).comp s c = (P x).comp s 0 := by
      simpa [s, Fintype.linearCombination_apply, map_sum, map_smul] using hc
    exact congrFun (hxi h2) i
  refine ⟨hli, ?_⟩
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  · rw [hxr, finrank_span_eq_card hli, Fintype.card_fin]

end LinearFamily
