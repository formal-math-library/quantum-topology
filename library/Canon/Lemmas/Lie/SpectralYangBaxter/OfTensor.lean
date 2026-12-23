/-
Tensor valued solutions of the classical Yang–Baxter equation as endomorphism valued ones.
-/
import Canon.Algebra.Lie.YangBaxter.Spectral
import Canon.Lemmas.Lie.SpectralYangBaxter.Contraction
import Canon.Lemmas.Lie.SpectralYangBaxter.Extension
import Mathlib.LinearAlgebra.Determinant

/-!
# From tensors to endomorphisms

A solution `r` of the classical Yang–Baxter equation in difference form gives a map to the
continuous endomorphisms of `g`, the Killing contraction of the second leg.  Regularity, meromorphy
and the equation carry over, nondegeneracy spreads to a punctured neighbourhood of the origin, and
the poles are those of any normal form.

## Main definitions

* `LieAlgebra.contractCLM`: the contraction as continuous endomorphisms.

## Main results

* `LieAlgebra.analyticAt_contractCLM_iff`: regularity.
* `LieAlgebra.isSolutionOn_contractCLM`: solutions give solutions.
* `LieAlgebra.mem_poleSet_iff_not_analyticAt`: poles.
-/

noncomputable section

open TensorProduct Module Filter Topology Set

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

variable (g) in
/-- The Killing contraction of a tensor as a continuous endomorphism. -/
def contractCLM : g ⊗[ℂ] g ≃ₗ[ℂ] (g →L[ℂ] g) :=
  (LinearEquiv.ofBijective (killingContract ℂ g)
    ⟨killingContract_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_tensorProduct, Module.finrank_linearMap])).1
        killingContract_injective⟩).trans LinearMap.toContinuousLinearMap

theorem contractCLM_apply (t : g ⊗[ℂ] g) (η : g) :
    contractCLM g t η = killingContract ℂ g t η := rfl

/-- The transpose of a contraction is the contraction of the flipped tensor. -/
theorem killingAdjoint_contractCLM (t : g ⊗[ℂ] g) (η : g) :
    killingAdjoint (contractCLM g t) η =
      killingContract ℂ g (TensorProduct.comm ℂ g g t) η :=
  killingForm_ext fun θ => by
    rw [killingForm_killingAdjoint_left, contractCLM_apply, killingContract_comm]

/-- The contraction is bijective where the tensor is nondegenerate. -/
theorem bijective_contractCLM (t : g ⊗[ℂ] g)
    (h : Function.Bijective
      (dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g t))) :
    Function.Bijective (contractCLM g t) := by
  have hM : ∀ η, killingContract ℂ g (TensorProduct.comm ℂ g g t) η =
      dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g t) (killingForm ℂ g η) := by
    intro η
    clear h
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp [map_add, hx, hy]
  have hκ : Function.Injective fun η : g => killingForm ℂ g η := fun x y e =>
    killingForm_ext fun z => LinearMap.congr_fun e z
  have hsurj : Function.Surjective (killingContract ℂ g (TensorProduct.comm ℂ g g t)) :=
    LinearMap.injective_iff_surjective.1 fun x y e => hκ (h.1 (by rw [← hM, ← hM, e]))
  have hinj : Function.Injective (contractCLM g t : g →ₗ[ℂ] g) :=
    (injective_iff_map_eq_zero _).2 fun θ hθ => killingForm_ext fun z => by
      obtain ⟨η, rfl⟩ := hsurj z
      rw [LieModule.traceForm_comm, killingContract_comm]
      have h0 : killingContract ℂ g t θ = 0 := hθ
      simp [h0]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- Regular points are those where the contraction is analytic. -/
theorem analyticAt_contractCLM_iff {r : ℂ → g ⊗[ℂ] g} {u : ℂ} :
    AnalyticAt ℂ (fun z => contractCLM g (r z)) u ↔ IsRegularAt r u := by
  refine ⟨fun h φ => ?_, fun h => ?_⟩
  · let L : (g →L[ℂ] g) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (φ ∘ₗ (contractCLM g).symm.toLinearMap)
    exact ((L.analyticAt _).comp h).congr (Eventually.of_forall fun z => by simp [L])
  · set b := Module.finBasis ℂ (g ⊗[ℂ] g)
    have hexp : (fun z => contractCLM g (r z)) =
        fun z => ∑ i, b.coord i (r z) • contractCLM g (b i) := funext fun z => by
      simp_rw [← map_smul, ← map_sum, Basis.coord_apply, b.sum_repr]
    rw [hexp]
    exact Finset.analyticAt_fun_sum _ fun i _ => (h (b.coord i)).smul analyticAt_const

/-- The contraction of a meromorphic map is meromorphic. -/
theorem meromorphicOn_contractCLM {r : ℂ → g ⊗[ℂ] g} {U : Set ℂ} (h : IsMeromorphicMapOn r U) :
    MeromorphicOn (fun z => contractCLM g (r z)) U := fun u hu => by
  set b := Module.finBasis ℂ (g ⊗[ℂ] g)
  have hexp : (fun z => contractCLM g (r z)) =
      fun z => ∑ i, b.coord i (r z) • contractCLM g (b i) := funext fun z => by
    simp_rw [← map_smul, ← map_sum, Basis.coord_apply, b.sum_repr]
  rw [hexp]
  exact MeromorphicAt.fun_sum fun i _ => (h (b.coord i) u hu).smul (MeromorphicAt.const _ u)

/-- A solution in difference form gives a solution of the spectral equation. -/
theorem isSolutionOn_contractCLM {r : ℂ → g ⊗[ℂ] g} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (h0 : (0 : ℂ) ∈ U) (hr : IsDifferenceYangBaxterSolution r U)
    (hnd : IsNondegenerateOn r U) :
    IsSolutionOn (fun z => contractCLM g (r z)) U := by
  have hmer := meromorphicOn_contractCLM hr.1
  refine ⟨hU, h0, hmer, fun x y hx hy hxy hax hay haxy η ζ => ?_, ?_⟩
  · have h := hr.2 (x + y) y 0 (by simpa using hx) (by simpa using hxy) (by simpa using hy)
      (by simpa using analyticAt_contractCLM_iff.1 hax)
      (by simpa using analyticAt_contractCLM_iff.1 haxy)
      (by simpa using analyticAt_contractCLM_iff.1 hay)
    simp only [add_sub_cancel_right, sub_zero] at h
    rw [killingAdjoint_contractCLM]
    exact killingContract_equation h η ζ
  · set b := Module.finBasis ℂ g
    set d : ℂ → ℂ := fun z => LinearMap.det (contractCLM g (r z) : g →ₗ[ℂ] g) with hd
    have hdmer : MeromorphicOn d U := fun u hu => by
      simp only [hd, ← LinearMap.det_toMatrix b, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      refine MeromorphicAt.fun_sum fun σ _ =>
        (MeromorphicAt.const _ u).mul (MeromorphicAt.fun_prod fun i _ => ?_)
      let L : Dual ℂ (g ⊗[ℂ] g) :=
        b.coord (σ i) ∘ₗ LinearMap.applyₗ (b i) ∘ₗ killingContract ℂ g
      refine (hr.1 L u hu).congr (Eventually.of_forall fun z => ?_)
      simp [L, LinearMap.toMatrix_apply, contractCLM_apply]
    have hbij : ∀ z, d z ≠ 0 ↔ Function.Bijective (contractCLM g (r z)) := fun z => by
      rw [hd, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
        Module.End.isUnit_iff]
      rfl
    simp only [← hbij]
    refine ((hdmer 0 h0).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun hz => ?_
    obtain ⟨u, hu, hreg, hb⟩ := hnd
    have h1 : d =ᶠ[𝓝[≠] u] fun _ => 0 :=
      meromorphicOn_propagate hUc hdmer (fun z _ => MeromorphicAt.const 0 z) h0 hz hu
    have hdu : ContinuousAt d u := by
      have hc := (analyticAt_contractCLM_iff.2 hreg).continuousAt
      simp only [hd, ← LinearMap.det_toMatrix b]
      have hcont : Continuous fun T : g →L[ℂ] g =>
          (LinearMap.toMatrix b b (T : g →ₗ[ℂ] g)).det := by
        refine Continuous.matrix_det ?_
        exact LinearMap.continuous_of_finiteDimensional
          ((LinearMap.toMatrix b b).toLinearMap ∘ₗ
            (LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] g) ≃ₗ[ℂ] (g →L[ℂ] g)).symm.toLinearMap)
      exact hcont.continuousAt.comp hc
    exact (hbij u).2 (bijective_contractCLM _ hb)
      (tendsto_nhds_unique (hdu.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' h1.symm))

/-- The poles of a map are the singular points of a normal form of its contraction. -/
theorem mem_poleSet_iff_not_analyticAt {r : ℂ → g ⊗[ℂ] g} {G : ℂ → g →L[ℂ] g} {u : ℂ}
    (hG : MeromorphicNFAt G u) (h : (fun z => contractCLM g (r z)) =ᶠ[𝓝[≠] u] G) :
    u ∈ poleSet r ↔ ¬AnalyticAt ℂ G u := by
  have key : ∀ φ : Dual ℂ (g ⊗[ℂ] g), (fun z => φ (r z)) =ᶠ[𝓝[≠] u]
      fun z => φ ((contractCLM g).symm (G z)) := fun φ => by
    filter_upwards [h] with z hz
    rw [← hz, LinearEquiv.symm_apply_apply]
  constructor
  · rintro ⟨φ, hφ⟩ hA
    rw [meromorphicOrderAt_congr (key φ)] at hφ
    let L : (g →L[ℂ] g) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (φ ∘ₗ (contractCLM g).symm.toLinearMap)
    exact hφ.not_ge (AnalyticAt.meromorphicOrderAt_nonneg
      (((L.analyticAt _).comp hA).congr (Eventually.of_forall fun z => by simp [L])))
  · intro hA
    have hneg : meromorphicOrderAt G u < 0 := lt_of_not_ge fun hle =>
      hA (hG.meromorphicOrderAt_nonneg_iff_analyticAt.1 hle)
    lift meromorphicOrderAt G u to ℤ using hneg.ne_top with n hn
    obtain ⟨F, hF, hF0, hR⟩ := (meromorphicOrderAt_eq_int_iff hG.meromorphicAt).1 hn.symm
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ
      (show (contractCLM g).symm (F u) ≠ 0 by simpa using hF0)
    refine ⟨φ, ?_⟩
    let L : (g →L[ℂ] g) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (φ ∘ₗ (contractCLM g).symm.toLinearMap)
    rw [meromorphicOrderAt_congr (key φ)]
    have hmer : MeromorphicAt (fun z => φ ((contractCLM g).symm (G z))) u :=
      (hG.meromorphicAt.continuousLinearMap_apply L).congr
        (Eventually.of_forall fun z => by simp [L])
    rw [(meromorphicOrderAt_eq_int_iff (n := n) hmer).2 ⟨fun z => L (F z), (L.analyticAt _).comp hF,
      by simpa [L] using hφ, hR.mono fun z hz => by simp [L, hz]⟩]
    exact hneg

end LieAlgebra
