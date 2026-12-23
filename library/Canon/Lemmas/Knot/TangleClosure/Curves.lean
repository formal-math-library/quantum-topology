/-
Reparametrisations of immersed curves are smooth.
-/
import Canon.Lemmas.Manifold.ParametrisationInverse
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Separation.Hausdorff

/-!
# Parameters of immersed curves

An immersed smooth curve has smooth local left inverses, so a continuous change of parameter
between two smooth curves is smooth.

## Main results

* `Knot.exists_leftInverse_curve`: a smooth local left inverse of an immersed curve.
* `Knot.contDiffWithinAt_of_comp_curve`: a continuous parameter of a smooth curve is smooth.
* `Knot.exists_reparam_arc`: two parametrisations of one arc differ by a smooth change of parameter.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A linear form that is `1` on a given non-zero vector. -/
theorem exists_linearForm_eq_one {v : V} (hv : v ≠ 0) : ∃ ℓ : V →L[ℝ] ℝ, ℓ v = 1 := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  refine ⟨‖v‖⁻¹ • g, ?_⟩
  rw [smul_apply, hg]
  simp [norm_ne_zero_iff.2 hv]

/-- **An immersed curve has a smooth local left inverse.** -/
theorem exists_leftInverse_curve {e : ℝ → V} (he : ContDiff ℝ ∞ e) {a : ℝ} (h : deriv e a ≠ 0) :
    ∃ ρ : V → ℝ, ContDiffAt ℝ ∞ ρ (e a) ∧ ∀ᶠ u in 𝓝 a, ρ (e u) = u := by
  obtain ⟨ℓ, hℓ⟩ := exists_linearForm_eq_one h
  have hf : ContDiffAt ℝ ∞ (fun u => ℓ (e u)) a := (ℓ.contDiff.comp he).contDiffAt
  have hd : HasDerivAt (fun u => ℓ (e u)) (1 : ℝ) a := by
    have := ℓ.hasFDerivAt.comp_hasDerivAt a ((he.differentiable (by simp) a).hasDerivAt)
    rwa [hℓ] at this
  have hd' : HasFDerivAt (fun u => ℓ (e u))
      ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) a := by
    have h2 := hd.hasFDerivAt
    rwa [show ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) =
      ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) by ext; simp] at h2
  refine ⟨fun v => hf.localInverse hd' (by simp) (ℓ v),
    (hf.to_localInverse hd' (by simp)).comp (e a) ℓ.contDiff.contDiffAt, ?_⟩
  exact (hf.hasStrictFDerivAt' hd' (by simp)).eventually_left_inverse

/-- **A continuous parameter of a smooth curve is smooth.**  If `e` is smooth and immersed at
`φ x` and `e ∘ φ` is smooth within `s` at `x`, with `φ` continuous, then so is `φ`. -/
theorem contDiffWithinAt_of_comp_curve {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ℝ → V} (he : ContDiff ℝ ∞ e) {φ : W → ℝ} {s : Set W} {x : W}
    (hg : ContDiffWithinAt ℝ ∞ (fun y => e (φ y)) s x) (hφ : ContinuousWithinAt φ s x)
    (hx : x ∈ s) (h : deriv e (φ x) ≠ 0) : ContDiffWithinAt ℝ ∞ φ s x := by
  obtain ⟨ρ, hρ, hρe⟩ := exists_leftInverse_curve he h
  have heq : φ =ᶠ[𝓝[s] x] fun y => ρ (e (φ y)) :=
    (hφ.eventually hρe).mono fun y hy => hy.symm
  exact (hρ.comp_contDiffWithinAt x hg).congr_of_eventuallyEq_of_mem heq hx

omit [NormedSpace ℝ V] in
/-- A map into a compact set is continuous when its composite with a continuous map that is
injective there is. -/
theorem continuousOn_of_comp_injOn_compact {e : ℝ → V} {K : Set ℝ} (hK : IsCompact K)
    (he : ContinuousOn e K) (hinj : InjOn e K) {φ : ℝ → ℝ} {A : Set ℝ} (hφ : MapsTo φ A K)
    (h : ContinuousOn (fun y => e (φ y)) A) : ContinuousOn φ A := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : IsClosedEmbedding (K.domRestrict e) :=
    (continuousOn_iff_continuous_domRestrict.1 he).isClosedEmbedding (injOn_iff_injective.1 hinj)
  have hc : Continuous (hφ.restrict φ A K) := by
    rw [hemb.isInducing.continuous_iff]
    exact continuousOn_iff_continuous_domRestrict.1 h
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hc)

/-- The derivative of a reparametrised curve. -/
theorem derivWithin_comp_curve {a : ℝ → V} {b : ℝ → V} {φ : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a (φ t)) (hφ : DifferentiableWithinAt ℝ φ (Icc 0 1) t)
    (hab : ∀ y ∈ Icc (0 : ℝ) 1, b y = a (φ y)) (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin b (Icc 0 1) t = derivWithin φ (Icc 0 1) t • deriv a (φ t) := by
  rw [derivWithin_congr hab (hab t ht)]
  exact (ha.hasDerivAt.scomp_hasDerivWithinAt t hφ.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

/-- **Two parametrisations of one arc differ by a smooth change of parameter.**  The first is
smooth on the line, immersed and injective on `[0, 1]`; the second is smooth and immersed on
`[0, 1]`, its image lies in that of the first and its ends are the two ends of the first. -/
theorem exists_reparam_arc {a b : ℝ → V} (ha : ContDiff ℝ ∞ a)
    (ha' : ∀ t ∈ Icc (0 : ℝ) 1, deriv a t ≠ 0) (hainj : InjOn a (Icc 0 1))
    (hb : ContDiffOn ℝ ∞ b (Icc 0 1)) (hb' : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin b (Icc 0 1) t ≠ 0)
    (himg : MapsTo b (Icc 0 1) (a '' Icc 0 1))
    (hends : b 0 = a 0 ∧ b 1 = a 1 ∨ b 0 = a 1 ∧ b 1 = a 0) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, b t = a (φ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, derivWithin φ (Icc 0 1) t ≠ 0) ∧
      SurjOn φ (Icc 0 1) (Icc 0 1) ∧ (φ 0 = 0 ∧ φ 1 = 1 ∨ φ 0 = 1 ∧ φ 1 = 0) := by
  choose! φ hφ hφb using fun t (ht : t ∈ Icc (0 : ℝ) 1) => himg ht
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, b t = a (φ t) := fun t ht => (hφb t ht).symm
  have hcont : ContinuousOn φ (Icc 0 1) :=
    continuousOn_of_comp_injOn_compact isCompact_Icc ha.continuous.continuousOn hainj hφ
      (hb.continuousOn.congr hφb)
  have hsm : ContDiffOn ℝ ∞ φ (Icc 0 1) := fun t ht =>
    contDiffWithinAt_of_comp_curve ha ((hb t ht).congr hφb (hφb t ht)) (hcont t ht) ht
      (ha' _ (hφ t ht))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hval : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, b x = a y → φ x = y := fun x hx y hy h =>
    hainj (hφ x hx) hy ((hφb x hx).trans h)
  have hφends : φ 0 = 0 ∧ φ 1 = 1 ∨ φ 0 = 1 ∧ φ 1 = 0 := by
    rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact Or.inl ⟨hval 0 h0 0 h0 e0, hval 1 h1 1 h1 e1⟩
    · exact Or.inr ⟨hval 0 h0 1 h1 e0, hval 1 h1 0 h0 e1⟩
  refine ⟨φ, hsm, hφ, heq, fun t ht h => hb' t ht ?_, fun y hy => ?_, hφends⟩
  · rw [derivWithin_comp_curve (ha.differentiable (by simp) _)
      (hsm.differentiableOn (by simp) t ht) heq ht, h, zero_smul]
  · rcases hφends with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact intermediate_value_Icc zero_le_one hcont (by rwa [e0, e1])
    · exact intermediate_value_Icc' zero_le_one hcont (by rwa [e0, e1])

end Knot
