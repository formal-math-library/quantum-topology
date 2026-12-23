/-
The bracket of a holomorphic vector field with the fields along a holomorphic curve.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Divergence
import Canon.Lemmas.FurtherProofs.LaszloRigidity.StandardLine

/-!
# The bracket along a curve

A holomorphic vector field that is tangent to a holomorphic curve acts on the holomorphic fields of
tangent vectors along this curve by the Lie bracket.

## Main definition

* `LaszloRigidity.lineBracket`

## Main results

* `LaszloRigidity.dComplex_lineBracket`: the derivatives of holomorphic functions;
* `LaszloRigidity.lineBracket_complexMul`: the product rule;
* `LaszloRigidity.vectorIn_lineBracket`: the bracket at a zero.
-/

open Complex Filter FurtherTheory.Faithful Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace LaszloRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable {I} {J : M → E → E} {X : M → E} {m m' : ℂ → M}
  {N : ℕ} {z : OpenPartialHomeomorph M (Fin N → ℂ)} {b : ℂ}

/-- The differentials of holomorphic functions separate tangent vectors. -/
theorem eq_of_dComplex_eq {x : M} (hz : IsHolomorphicChart I J z) (hx : x ∈ z.source) {v w : E}
    (h : ∀ f : M → ℂ, (∀ᶠ y in 𝓝 x, IsHolomorphicFunctionAt I J f y) →
      dComplex I f x v = dComplex I f x w) : v = w :=
  hz.vectorIn_injective hx (funext fun a => h _ (hz.eventually hx a))

/-- The differential of a holomorphic function in coordinates. -/
theorem dComplex_eq_fderiv {x : M} (hz : IsHolomorphicChart I J z) (hx : x ∈ z.source) {f : M → ℂ}
    (hf : IsHolomorphicFunctionAt I J f x) (v : E) :
    dComplex I f x v = fderiv ℂ (fun c => f (z.symm c)) (z x) (vectorIn I z x v) :=
  (hz.dComplex_eq hx hf.1 v).trans (congrArg (fun L : (Fin N → ℂ) →L[ℝ] ℂ => L (vectorIn I z x v))
    ((hz.differentiableAt hx hf).fderiv_restrictScalars ℝ))

/-- **The bracket** of a vector field that is tangent to a holomorphic curve with a field along this
curve. -/
theorem exists_bracket (hX : IsHolomorphicField I J X) (hm : IsHolomorphicInto I J m)
    (hz : IsHolomorphicChart I J z) (hb : m b ∈ z.source) {τ : ℂ → E}
    (hτ : IsHolomorphicAlong I J m τ) {s : ℂ}
    (hs : X (m b) = complexMul J (m b) s (velocity I m b)) :
    ∃ v : E, ∀ f : M → ℂ, (∀ᶠ y in 𝓝 (m b), IsHolomorphicFunctionAt I J f y) →
      dComplex I f (m b) v = s * deriv (fun a => dComplex I f (m a) (τ a)) b -
        dComplex I (fun y => dComplex I f y (X y)) (m b) (τ b) := by
  obtain ⟨w, hwd⟩ : ∃ w : ℂ → Fin N → ℂ, ∀ a, w a = vectorIn I z (m a) (τ a) := ⟨_, fun _ => rfl⟩
  have hw : DifferentiableAt ℂ w b := by
    rw [show w = _ from funext hwd]
    exact differentiableAt_pi.2 fun j => hτ _ b (hz.eventually hb j)
  have hF := hX.analyticAt hz hb
  obtain ⟨v, hv⟩ := hz.exists_dComplex_eq hb
    (s • deriv w b - fderiv ℂ (fieldIn I z X) (z (m b)) (w b))
  refine ⟨v, fun f hf => ?_⟩
  obtain ⟨G, hGd⟩ : ∃ G : (Fin N → ℂ) → ℂ, G = fun c => f (z.symm c) := ⟨_, rfl⟩
  have hG : AnalyticAt ℂ G (z (m b)) := hGd ▸ hz.analyticAt hb hf
  have h1 := hm.1.continuousAt.eventually (hf.and (z.open_source.eventually_mem hb))
  have h2 : (fun a => dComplex I f (m a) (τ a)) =ᶠ[𝓝 b] fun a => fderiv ℂ G (z (m a)) (w a) := by
    filter_upwards [h1] with a ha
    rw [dComplex_eq_fderiv hz ha.2 ha.1, hGd, hwd]
  have h3 : HasDerivAt (fun a => fderiv ℂ G (z (m a)))
      (fderiv ℂ (fderiv ℂ G) (z (m b)) (vectorIn I z (m b) (velocity I m b))) b :=
    HasFDerivAt.comp_hasDerivAt (f := fun a => z (m a)) b hG.fderiv.differentiableAt.hasFDerivAt
      (hasDerivAt_chart hm hz hb)
  have h3 := h3.clm_apply hw.hasDerivAt
  have h4 : (fun c => dComplex I f (z.symm c) (X (z.symm c))) =ᶠ[𝓝 (z (m b))]
      fun c => fderiv ℂ G c (fieldIn I z X c) := by
    have h5 : Tendsto z.symm (𝓝 (z (m b))) (𝓝 (m b)) := z.tendsto_symm hb
    filter_upwards [z.open_target.mem_nhds (z.map_source hb), h5.eventually hf] with c hc hfc
    rw [dComplex_eq_fderiv hz (z.map_target hc) hfc, z.right_inv hc, hGd]
    rfl
  have h5 := hG.fderiv.differentiableAt.hasFDerivAt.clm_apply hF.differentiableAt.hasFDerivAt
  have h6 : fieldIn I z X (z (m b)) = s • vectorIn I z (m b) (velocity I m b) := by
    rw [fieldIn, z.left_inv hb, hs, hz.vectorIn_complexMul hb]
  have h7 : vectorIn I z (m b) v = s • deriv w b - fderiv ℂ (fieldIn I z X) (z (m b)) (w b) :=
    funext hv
  have h8 := (hG.contDiffAt (n := ω)).isSymmSndFDerivAt (by simp)
  rw [dComplex_eq_fderiv hz hb hf.self_of_nhds, dComplex_eq_fderiv hz hb (hX f _ hf).self_of_nhds,
    h4.fderiv_eq, h5.fderiv, h2.deriv_eq, h3.deriv, h7]
  rw [← hGd, ← hwd, h6, h8 _ (w b)]
  simp
  ring

/-- The bracket of a vector field that is tangent to a holomorphic curve, with the coefficient `s`,
and a field `τ` along this curve. -/
def lineBracket (I : ModelWithCorners ℝ E H) (J : M → E → E) (X : M → E) (m : ℂ → M) (s : ℂ → ℂ)
    (τ : ℂ → E) (b : ℂ) : E :=
  Classical.epsilon fun v => ∀ f : M → ℂ, (∀ᶠ y in 𝓝 (m b), IsHolomorphicFunctionAt I J f y) →
    dComplex I f (m b) v = s b * deriv (fun a => dComplex I f (m a) (τ a)) b -
      dComplex I (fun y => dComplex I f y (X y)) (m b) (τ b)

section Bracket

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  (hJ : ∀ x, HasHolomorphicFunctionsAt I J x) (hX : IsHolomorphicField I J X)
  (hm : IsHolomorphicInto I J m) {s : ℂ → ℂ}
  (hs : ∀ b, X (m b) = complexMul J (m b) (s b) (velocity I m b)) {τ τ' : ℂ → E}
  (hτ : IsHolomorphicAlong I J m τ)

include hJ hX hm hs hτ

/-- The derivatives of holomorphic functions along the bracket. -/
theorem dComplex_lineBracket {f : M → ℂ}
    (hf : ∀ᶠ y in 𝓝 (m b), IsHolomorphicFunctionAt I J f y) :
    dComplex I f (m b) (lineBracket I J X m s τ b) =
      s b * deriv (fun a => dComplex I f (m a) (τ a)) b -
        dComplex I (fun y => dComplex I f y (X y)) (m b) (τ b) := by
  obtain ⟨N, z, hb, hz⟩ := exists_chart (hJ (m b))
  exact Classical.epsilon_spec (exists_bracket hX hm hz hb hτ (hs b)) f hf

/-- The bracket is holomorphic. -/
theorem isHolomorphicAlong_lineBracket (hsd : Differentiable ℂ s) :
    IsHolomorphicAlong I J m (lineBracket I J X m s τ) := by
  intro f b hf
  have h1 := hm.1.continuousAt.eventually hf.eventually_nhds
  have h2 : AnalyticAt ℂ (fun a => dComplex I f (m a) (τ a)) b :=
    analyticAt_iff_eventually_differentiableAt.2 (h1.mono fun a ha => hτ f a ha)
  refine (((hsd b).mul h2.deriv.differentiableAt).sub
    (hτ _ b (hX f _ hf))).congr_of_eventuallyEq ?_
  filter_upwards [h1] with a ha using dComplex_lineBracket hJ hX hm hs hτ ha

omit hτ in
/-- A vector is the bracket when the derivatives of holomorphic functions along it are right. -/
theorem lineBracket_eq {v : E} (hτ : IsHolomorphicAlong I J m τ)
    (h : ∀ f : M → ℂ, (∀ᶠ y in 𝓝 (m b), IsHolomorphicFunctionAt I J f y) →
      dComplex I f (m b) v = s b * deriv (fun a => dComplex I f (m a) (τ a)) b -
        dComplex I (fun y => dComplex I f y (X y)) (m b) (τ b)) :
    lineBracket I J X m s τ b = v := by
  obtain ⟨N, z, hb, hz⟩ := exists_chart (hJ (m b))
  exact eq_of_dComplex_eq hz hb fun f hf =>
    (dComplex_lineBracket hJ hX hm hs hτ hf).trans (h f hf).symm

/-- The bracket is additive. -/
theorem lineBracket_add (hτ' : IsHolomorphicAlong I J m τ') (b : ℂ) :
    lineBracket I J X m s (fun b => τ b + τ' b) b =
      lineBracket I J X m s τ b + lineBracket I J X m s τ' b := by
  refine lineBracket_eq hJ hX hm hs (fun f a hf => ?_) fun f hf => ?_
  · simp only [map_add]
    exact (hτ f a hf).add (hτ' f a hf)
  · simp only [map_add]
    rw [deriv_fun_add (hτ f b hf) (hτ' f b hf), dComplex_lineBracket hJ hX hm hs hτ hf,
      dComplex_lineBracket hJ hX hm hs hτ' hf]
    ring

/-- The bracket of a real multiple. -/
theorem lineBracket_smul (r : ℝ) (b : ℂ) :
    lineBracket I J X m s (fun b => r • τ b) b = r • lineBracket I J X m s τ b := by
  refine lineBracket_eq hJ hX hm hs (fun f a hf => ?_) fun f hf => ?_
  · simp only [map_smul]
    exact (hτ f a hf).const_smul r
  · simp only [map_smul]
    rw [deriv_fun_const_smul_field, dComplex_lineBracket hJ hX hm hs hτ hf, mul_smul_comm, smul_sub]

/-- **The product rule** for the bracket. -/
theorem lineBracket_complexMul {u : ℂ → ℂ} (hu : Differentiable ℂ u) (b : ℂ) :
    lineBracket I J X m s (fun b => complexMul J (m b) (u b) (τ b)) b =
      complexMul J (m b) (u b) (lineBracket I J X m s τ b) +
        complexMul J (m b) (s b * deriv u b) (τ b) := by
  refine lineBracket_eq hJ hX hm hs (isHolomorphicAlong_complexMul hm hτ hu) fun f hf => ?_
  have h1 : (fun a => dComplex I f (m a) (complexMul J (m a) (u a) (τ a))) =ᶠ[𝓝 b]
      fun a => u a * dComplex I f (m a) (τ a) := by
    filter_upwards [hm.1.continuousAt.eventually hf] with a ha using dComplex_complexMul ha _ _
  rw [map_add, dComplex_complexMul hf.self_of_nhds, dComplex_complexMul hf.self_of_nhds,
    dComplex_complexMul (hX f _ hf).self_of_nhds, h1.deriv_eq, deriv_fun_mul (hu b) (hτ f b hf),
    dComplex_lineBracket hJ hX hm hs hτ hf]
  ring

/-- Where the vector field vanishes the bracket is the negative of its derivative. -/
theorem vectorIn_lineBracket (hz : IsHolomorphicChart I J z) (hb : m b ∈ z.source) (h0 : s b = 0) :
    vectorIn I z (m b) (lineBracket I J X m s τ b) =
      -fderiv ℂ (fieldIn I z X) (z (m b)) (vectorIn I z (m b) (τ b)) := by
  ext a
  have h1 := hz.eventually hb a
  have h2 := (hX.analyticAt hz hb).differentiableAt
  refine (dComplex_lineBracket hJ hX hm hs hτ h1).trans ?_
  rw [h0, zero_mul, zero_sub, dComplex_eq_fderiv hz hb (hX _ _ h1).self_of_nhds, Pi.neg_apply]
  exact congrArg (fun L : (Fin N → ℂ) →L[ℂ] ℂ => -L (vectorIn I z (m b) (τ b)))
    (hasFDerivAt_pi'.1 h2.hasFDerivAt a).fderiv

end Bracket

/-- A field along a curve with holomorphic coordinates is holomorphic. -/
theorem differentiableAt_dComplex (hm : IsHolomorphicInto I J m) (hz : IsHolomorphicChart I J z)
    (hb : m b ∈ z.source) {σ : ℂ → E}
    (hσ : DifferentiableAt ℂ (fun a => vectorIn I z (m a) (σ a)) b) {f : M → ℂ}
    (hf : ∀ᶠ y in 𝓝 (m b), IsHolomorphicFunctionAt I J f y) :
    DifferentiableAt ℂ (fun a => dComplex I f (m a) (σ a)) b := by
  have h1 : (fun a => dComplex I f (m a) (σ a)) =ᶠ[𝓝 b] fun a =>
      fderiv ℂ (fun c => f (z.symm c)) (z (m a)) (vectorIn I z (m a) (σ a)) := by
    filter_upwards [hm.1.continuousAt.eventually (hf.and (z.open_source.eventually_mem hb))] with a
      ha using dComplex_eq_fderiv hz ha.2 ha.1 _
  have h2 : DifferentiableAt ℂ (fun a => fderiv ℂ (fun c => f (z.symm c)) (z (m a))) b :=
    DifferentiableAt.comp b (hz.analyticAt hb hf).fderiv.differentiableAt
      (hasDerivAt_chart hm hz hb).differentiableAt
  exact (h2.clm_apply hσ).congr_of_eventuallyEq h1

/-- A holomorphic field along a curve that vanishes at `0` is `b` times such a field. -/
theorem exists_eq_complexMul [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hJ : ∀ x, HasHolomorphicFunctionsAt I J x) (hm : IsHolomorphicInto I J m) {τ : ℂ → E}
    (hτ : IsHolomorphicAlong I J m τ) (h0 : τ 0 = 0) :
    ∃ σ, IsHolomorphicAlong I J m σ ∧ ∀ b, τ b = complexMul J (m b) b (σ b) := by
  obtain ⟨N, z, hb, hz⟩ := exists_chart (hJ (m 0))
  have h1 := hm.1.continuousAt.eventually (z.open_source.eventually_mem hb)
  obtain ⟨w, hw⟩ : ∃ w : ℂ → Fin N → ℂ, ∀ a, w a = vectorIn I z (m a) (τ a) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ := hz.exists_dComplex_eq hb (deriv w 0)
  refine ⟨fun b => if b = 0 then v else complexMul J (m b) b⁻¹ (τ b), fun f b hf => ?_, fun b => ?_⟩
  · obtain rfl | hne := eq_or_ne b 0
    · have h2 : (fun a => vectorIn I z (m a) (if a = 0 then v else complexMul J (m a) a⁻¹ (τ a)))
          =ᶠ[𝓝 0] dslope w 0 := by
        filter_upwards [h1] with a ha
        obtain rfl | hne := eq_or_ne a 0
        · rw [if_pos rfl, dslope_same]
          exact funext hv
        · rw [if_neg hne, hz.vectorIn_complexMul ha, dslope_of_ne _ hne, slope_def_module, hw, hw,
            h0]
          have h3 : vectorIn I z (m 0) (0 : E) = 0 := funext fun a => map_zero _
          rw [h3, sub_zero, sub_zero]
      refine differentiableAt_dComplex hm hz hb (DifferentiableAt.congr_of_eventuallyEq ?_ h2) hf
      obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 h1
      have h3 : DifferentiableOn ℂ w U := fun a ha => by
        refine DifferentiableAt.differentiableWithinAt ?_
        rw [show w = _ from funext hw]
        exact differentiableAt_pi.2 fun j => hτ _ a (hz.eventually (hU a ha) j)
      exact ((differentiableOn_dslope (hUo.mem_nhds h0U)).2 h3).differentiableAt (hUo.mem_nhds h0U)
    · have h2 : (fun a => dComplex I f (m a) (if a = 0 then v else complexMul J (m a) a⁻¹ (τ a)))
          =ᶠ[𝓝 b] fun a => a⁻¹ * dComplex I f (m a) (τ a) := by
        filter_upwards [eventually_ne_nhds hne, hm.1.continuousAt.eventually hf] with a ha hfa
        rw [if_neg ha, dComplex_complexMul hfa]
      exact ((differentiableAt_inv hne).mul (hτ f b hf)).congr_of_eventuallyEq h2
  · obtain rfl | hne := eq_or_ne b 0
    · rw [h0]
      simp [complexMul]
    · simp only [if_neg hne]
      obtain ⟨N, z, hb, hz⟩ := exists_chart (hJ (m b))
      refine hz.vectorIn_injective hb ?_
      rw [hz.vectorIn_complexMul hb, hz.vectorIn_complexMul hb, smul_inv_smul₀ hne]

end LaszloRigidity
