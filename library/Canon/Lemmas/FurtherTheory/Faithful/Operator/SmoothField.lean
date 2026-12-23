/-
Vector fields with smooth values of smooth one-forms.
-/
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# A criterion for smooth vector fields

A vector field on a manifold is smooth at a point if finitely many smooth one-forms that have no
common zero vector there take smooth values on it.

## Main results

* `FurtherTheory.Faithful.contMDiffAt_of_clm_apply`: solutions of linear equations with smooth
  coefficients are smooth.
* `FurtherTheory.Faithful.contMDiffAt_field_of_forms`: the criterion.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- A solution of a linear equation with smooth coefficients is smooth where the equation has at
most one solution. -/
theorem contMDiffAt_of_clm_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : M → V →L[ℝ] W} {c : M → V} {m₀ : M} (hA : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ A m₀)
    (hc : ContMDiffAt I 𝓘(ℝ, W) ∞ (fun m => A m (c m)) m₀) (hinj : Function.Injective (A m₀)) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ c m₀ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨R, hR⟩ := (A m₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let R' : W →L[ℝ] V := R.toContinuousLinearMap
  have h0 : R'.comp (A m₀) = ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hR v
  have hT : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun m => R'.comp (A m)) m₀ :=
    (ContinuousLinearMap.compL ℝ V W V R').contDiff.contMDiff.contMDiffAt.comp m₀ hA
  have hinv : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (fun m => (R'.comp (A m)).inverse) m₀ := by
    refine ContMDiffAt.comp m₀ (g := ContinuousLinearMap.inverse) ?_ hT
    rw [h0]
    exact (contDiffAt_map_inverse _).contMDiffAt
  have hev : ∀ᶠ m in 𝓝 m₀, (R'.comp (A m)).inverse (R' (A m (c m))) = c m := by
    have hn : range ((↑) : (V ≃L[ℝ] V) → V →L[ℝ] V) ∈ 𝓝 (R'.comp (A m₀)) :=
      ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, h0.symm⟩
    filter_upwards [hT.continuousAt.preimage_mem_nhds hn] with m hm
    obtain ⟨L, hL⟩ : ∃ L : V ≃L[ℝ] V, (L : V →L[ℝ] V) = R'.comp (A m) := hm
    have h1 : R' (A m (c m)) = L (c m) := (congrArg (fun T : V →L[ℝ] V => T (c m)) hL).symm
    rw [h1, ← hL, ContinuousLinearMap.inverse_equiv]
    exact L.symm_apply_apply _
  exact (hinv.clm_apply (R'.contDiff.contMDiff.contMDiffAt.comp m₀ hc)).congr_of_eventuallyEq
    (hev.mono fun m hm => hm.symm)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- A vector field is smooth at a point if finitely many smooth one-forms without a common zero
vector at that point take smooth values on it. -/
theorem contMDiffAt_field_of_forms {ι : Type*} [Fintype ι]
    {α : ι → Π m : M, TangentSpace I m →L[ℝ] ℝ}
    (hα : ∀ i (Z : Π m : M, TangentSpace I m),
      ContMDiff I I.tangent ∞ (fun m => (⟨m, Z m⟩ : TangentBundle I M)) →
        ContMDiff I 𝓘(ℝ) ∞ fun m => α i m (Z m))
    {V : Π m : M, TangentSpace I m} {m₀ : M}
    (hV : ∀ i, ContMDiffAt I 𝓘(ℝ) ∞ (fun m => α i m (V m)) m₀)
    (hinj : ∀ v : TangentSpace I m₀, (∀ i, α i m₀ v = 0) → v = 0) :
    ContMDiffAt I I.tangent ∞ (fun m => (⟨m, V m⟩ : TangentBundle I M)) m₀ := by
  set e := trivializationAt E (TangentSpace I) m₀ with he
  have hm₀ : m₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) m₀
  let b := finBasis ℝ E
  choose Z hZ hZe using fun a => FiberBundle.exists_contMDiff_section_eventuallyEq I E
    e.open_baseSet (Trivialization.contMDiffOn_localFrame_baseSet (I := I) ∞ e b a) hm₀
  have : IsManifold I (1 + 1) M :=
    IsManifold.of_le (n := ∞) (by rw [one_add_one_eq_two]; exact ENat.LEInfty.out)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I := inferInstance
  refine (contMDiffAt_iff_localFrameCoeff (I := I) b hm₀).2 ?_
  let c : M → Fin (finrank ℝ E) → ℝ := fun m a => e.localFrameCoeff I b a m (V m)
  let A : M → (Fin (finrank ℝ E) → ℝ) →L[ℝ] ι → ℝ := fun m =>
    ∑ a, (ContinuousLinearMap.proj a).smulRight fun i => α i m (Z a m)
  have hA : ContMDiffAt I 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] ι → ℝ) ∞ A m₀ :=
    ContMDiffAt.sum fun a _ => ((ContinuousLinearMap.smulRightL ℝ (Fin (finrank ℝ E) → ℝ) (ι → ℝ)
      (ContinuousLinearMap.proj a)).contDiff.contMDiff.contMDiffAt).comp m₀
        (contMDiffAt_pi_space.2 fun i => (hα i _ (hZ a)).contMDiffAt)
  have hAc : (fun m => A m (c m)) =ᶠ[𝓝 m₀] fun m i => α i m (V m) := by
    filter_upwards [Filter.eventually_all.2 hZe, e.open_baseSet.mem_nhds hm₀] with m hm hmb
    funext i
    have h := e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := V) hmb
    conv_rhs => rw [h]
    simp [A, c, hm, Finset.sum_apply]
  suffices hc : ContMDiffAt I 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) ∞ c m₀ from
    fun a => contMDiffAt_pi_space.1 hc a
  refine contMDiffAt_of_clm_apply hA
    ((contMDiffAt_pi_space.2 hV).congr_of_eventuallyEq hAc)
      ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
  have h1 : ∑ a, x a • e.localFrame b a m₀ = 0 := hinj _ fun i => by
    have h := congrFun hx i
    simpa [A, Finset.sum_apply, (hZe _).self_of_nhds] using h
  simp only [Trivialization.localFrame_apply_of_mem_baseSet e b hm₀] at h1
  exact funext fun a => Fintype.linearIndependent_iff.1 (e.basisAt b hm₀).linearIndependent x h1 a

end FurtherTheory.Faithful

end
