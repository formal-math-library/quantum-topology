/-
Green's formula for smooth functions on a compact Riemann surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Energy

/-!
# Green's formula

The pairing of `∂̄u` with `∂v` on a compact Riemann surface is symmetric in the smooth functions `u`
and `v`: this is the energy identity `∫ |∂u|² = ∫ |∂̄u|²`, polarised.

## Main results

* `formPairing_dbar_del_comm`: Green's formula.
* `formPairing_conj_del_eq_zero`: the conjugate of a holomorphic form pairs to zero with `∂u`.
-/

open Set StableMappingClass.Moduli RiemannSurface MeasureTheory Complex
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The form `∂u` is continuous in the charts and covariant. -/
theorem del_regular {u : X → ℂ} (hu : IsSmoothFunction u) :
    (∀ e : atlas ℂ X, ContinuousOn (del u e) e.1.target) ∧
      ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
        del u e' z = del u e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z :=
  ⟨fun e => (contDiffOn_wirtinger e.1.open_target (hu e)).1.continuousOn.congr
    fun _ hz => indicator_of_mem hz _, fun e e' _ hz => (dbar_transition hu e e' hz).1⟩

/-- The pairing of a form of type `(0, 1)` with `∂u` is the integral of a density. -/
theorem isDensity_mul_del {σ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X) {u : X → ℂ}
    (hu : IsSmoothFunction u) : IsDensity fun e z => σ e z * del u e z :=
  isDensity_mul (fun e => (hσ e e).1.continuousOn) (del_regular hu).1
    (fun e e' => (hσ e e').2.2) (del_regular hu).2

variable [CompactSpace X]

/-- The pairing with `∂u` is additive. -/
theorem formPairing_add_del {σ τ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X)
    (hτ : τ ∈ zeroOneForms X) {u : X → ℂ} (hu : IsSmoothFunction u) :
    formPairing (σ + τ) (del u) = formPairing σ (del u) + formPairing τ (del u) := by
  rw [formPairing, formPairing, formPairing,
    ← integralForm_add (isDensity_mul_del hσ hu) (isDensity_mul_del hτ hu)]
  congr 1
  funext e z
  exact add_mul _ _ _

/-- The integral of the conjugate. -/
theorem conj_integralForm (D : atlas ℂ X → ℂ → ℂ) :
    conj (integralForm D) = integralForm fun e z => conj (D e z) := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  choose t ht0 ht using C.nonneg
  simp only [hC, Cutoffs.integral, map_sum, ← integral_conj]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext z
  simp [ht]

/-- The pairing of `∂̄` and `∂` is additive. -/
theorem formPairing_dbar_del_add {u u' v v' : X → ℂ} (hu : IsSmoothFunction u)
    (hu' : IsSmoothFunction u') (hv : IsSmoothFunction v) (hv' : IsSmoothFunction v') :
    formPairing (dbar (u + u')) (del (v + v')) = formPairing (dbar u) (del v) +
      formPairing (dbar u) (del v') + (formPairing (dbar u') (del v) +
        formPairing (dbar u') (del v')) := by
  have hadd : ∀ {σ : atlas ℂ X → ℂ → ℂ}, σ ∈ zeroOneForms X →
      formPairing σ (del (v + v')) = formPairing σ (del v) + formPairing σ (del v') := fun hσ => by
    rw [formPairing, formPairing, formPairing,
      ← integralForm_add (isDensity_mul_del hσ hv) (isDensity_mul_del hσ hv'), (dbar_add hv hv').2]
    congr 1
    funext e z
    exact mul_add _ _ _
  rw [(dbar_add hu hu').1, formPairing_add_del (dbar_mem hu) (dbar_mem hu') (hv.add hv'),
    hadd (dbar_mem hu), hadd (dbar_mem hu')]

/-- The pairing of forms is homogeneous. -/
theorem formPairing_smul (c : ℂ) (σ θ : atlas ℂ X → ℂ → ℂ) :
    formPairing (c • σ) θ = c * formPairing σ θ ∧ formPairing σ (c • θ) = c * formPairing σ θ := by
  simp only [formPairing, ← integralForm_smul]
  constructor <;> congr 1 <;> funext e z <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Green's formula.** -/
theorem formPairing_dbar_del_comm {u v : X → ℂ} (hu : IsSmoothFunction u)
    (hv : IsSmoothFunction v) : formPairing (dbar u) (del v) = formPairing (dbar v) (del u) := by
  have hself : ∀ {w : X → ℂ}, IsSmoothFunction w → formPairing (dbar fun x => conj (w x)) (del w) =
      formPairing (dbar w) (del fun x => conj (w x)) := fun {w} hw => by
    have h1 := FarTopology.Beltrami.dbar_conj hw.conj
    simp only [conj_conj] at h1
    have h2 := integralForm_normSq_del_eq hw
    simp only [normSq_eq_conj_mul_self] at h2
    rw [FarTopology.Beltrami.dbar_conj hw]
    refine h2.trans ?_
    congr 1
    funext e z
    rw [congrFun (congrFun h1 e) z, conj_conj, mul_comm]
  have hadd : ∀ {a : X → ℂ}, IsSmoothFunction a →
      formPairing (dbar fun x => conj (a x)) (del fun x => conj (v x)) +
        formPairing (dbar v) (del a) =
      formPairing (dbar a) (del v) +
        formPairing (dbar fun x => conj (v x)) (del fun x => conj (a x)) := fun {a} ha => by
    have h1 := hself (ha.add hv.conj)
    have h2 : (fun x => conj ((a + fun x => conj (v x)) x)) = (fun x => conj (a x)) + v := by
      funext x
      simp
    rw [h2, formPairing_dbar_del_add ha.conj hv ha hv.conj,
      formPairing_dbar_del_add ha hv.conj ha.conj hv, hself ha, ← hself hv] at h1
    linear_combination h1
  have h1 := hadd hu
  have h2 := hadd (a := fun x => I * u x) ((isSmoothFunction_const I).mul hu)
  simp only [map_mul, conj_I, (dbar_const_mul _ hu).1, (dbar_const_mul _ hu).2,
    (dbar_const_mul _ hu.conj).1, (dbar_const_mul _ hu.conj).2, (formPairing_smul _ _ _).1,
    (formPairing_smul _ _ _).2] at h2
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  linear_combination -I * h1 - h2

/-- **Stokes.** The conjugate of a holomorphic form pairs to zero with `∂` of a function. -/
theorem formPairing_conj_del_eq_zero {ψ : atlas ℂ X → ℂ → ℂ} (hψ : ψ ∈ holomorphicOneForms X)
    {u : X → ℂ} (hu : IsSmoothFunction u) :
    formPairing (fun e z => conj (ψ e z)) (del u) = 0 := by
  have h := congrArg conj (formPairing_dbar_eq_zero hu.conj hψ)
  rw [FarTopology.Beltrami.dbar_conj hu, formPairing, conj_integralForm, map_zero] at h
  rw [← h, formPairing]
  congr 1
  funext e z
  rw [map_mul, conj_conj, mul_comm]

end FurtherTheory.RiemannRelations
