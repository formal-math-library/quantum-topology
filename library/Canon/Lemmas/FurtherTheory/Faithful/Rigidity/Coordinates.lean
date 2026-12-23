/-
Holomorphic coordinates from holomorphic functions with independent differentials.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Hadamard
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Holomorphic
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Holomorphic coordinates

Let the tangent spaces of a manifold `M` carry endomorphisms `J`.  When near a point the
differentials of the holomorphic functions separate the tangent vectors, finitely many of them are
coordinates, and every holomorphic function is an analytic function of these.

## Main results

* `FurtherTheory.Faithful.exists_isHolomorphicChart`: the coordinates;
* `FurtherTheory.Faithful.IsHolomorphicChart.analyticAt`: functions of the coordinates.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differentials at `m` of functions that are holomorphic near `m` separate the tangent
vectors. -/
def HasHolomorphicFunctionsAt (J : M → E → E) (m : M) : Prop :=
  ∀ v : E, v ≠ 0 → ∃ f : M → ℂ, (∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) ∧
    dComplex I f m v ≠ 0

/-- The chart `z` has holomorphic coordinates and a smooth inverse. -/
structure IsHolomorphicChart (J : M → E → E) {r : ℕ} (z : OpenPartialHomeomorph M (Fin r → ℂ)) :
    Prop where
  holomorphic : ∀ x ∈ z.source, ∀ a, IsHolomorphicFunctionAt I J (fun y => z y a) x
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, Fin r → ℂ) I ∞ z.symm z.target

/-- The differentials at `m` of functions that are holomorphic near `m`. -/
def holomorphicDifferentials (J : M → E → E) (m : M) : Submodule ℂ (E →ₗ[ℝ] ℂ) where
  carrier := {η | ∃ f : M → ℂ, (∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) ∧
    ∀ v, dComplex I f m v = η v}
  zero_mem' := ⟨fun _ => 0, .of_forall fun _ => .const 0, by simp⟩
  add_mem' := by
    rintro η η' ⟨f, hf, hη⟩ ⟨f', hf', hη'⟩
    refine ⟨fun x => f x + f' x, (hf.and hf').mono fun x h => h.1.add h.2, fun v => ?_⟩
    rw [dComplex_add hf.self_of_nhds.1 hf'.self_of_nhds.1, add_apply, hη, hη',
      LinearMap.add_apply]
  smul_mem' := by
    rintro c η ⟨f, hf, hη⟩
    refine ⟨fun x => c * f x, hf.mono fun x h => h.const_mul c, fun v => ?_⟩
    rw [dComplex_mul contMDiffAt_const hf.self_of_nhds.1, hη]
    simp

variable {I} {J : M → E → E} {m : M}

theorem apply_of_mem_holomorphicDifferentials {η : E →ₗ[ℝ] ℂ}
    (hη : η ∈ holomorphicDifferentials I J m) (v : E) : η (J m v) = Complex.I * η v := by
  obtain ⟨f, hf, h⟩ := hη
  rw [← h, ← h, hf.self_of_nhds.2]

/-- A basis of the differentials of holomorphic functions gives a bijection of the tangent space
with a power of the complex numbers. -/
theorem bijective_basis_holomorphicDifferentials {r : ℕ} (hJ : HasHolomorphicFunctionsAt I J m)
    (b : Basis (Fin r) ℂ (holomorphicDifferentials I J m)) :
    Bijective fun (v : E) a => (b a).1 v := by
  set B : E →ₗ[ℝ] Fin r → ℂ := LinearMap.pi fun a => (b a).1
  have hBv : ∀ v a, B v a = (b a).1 v := fun v a => rfl
  refine ⟨(injective_iff_map_eq_zero B).2 fun v hv => ?_, ?_⟩
  · by_contra h0
    obtain ⟨f, hf, hfv⟩ := hJ v h0
    refine hfv ?_
    have h1 := congrArg (fun η : holomorphicDifferentials I J m => η.1 v)
      (b.sum_repr ⟨(dComplex I f m : E →ₗ[ℝ] ℂ), f, hf, fun _ => rfl⟩)
    refine h1.symm.trans ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_eq_zero fun a _ => by rw [← hBv, hv, Pi.zero_apply, smul_zero]
  · -- the image is a complex subspace
    let R : Submodule ℂ (Fin r → ℂ) :=
      { carrier := range B
        add_mem' := by
          rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
          exact ⟨v + w, map_add B v w⟩
        zero_mem' := ⟨0, map_zero B⟩
        smul_mem' := by
          rintro c _ ⟨v, rfl⟩
          refine ⟨c.re • v + c.im • J m v, funext fun a => ?_⟩
          rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hBv, hBv,
            apply_of_mem_holomorphicDifferentials (b a).2, Pi.smul_apply, hBv, smul_eq_mul,
            Complex.real_smul, Complex.real_smul]
          nth_rw 3 [← Complex.re_add_im c]
          ring }
    by_contra hsurj
    have hR : R < ⊤ := lt_top_iff_ne_top.2 fun h => hsurj fun c =>
      (h ▸ Submodule.mem_top : c ∈ R)
    obtain ⟨φ, hφ, hφR⟩ := Submodule.exists_le_ker_of_lt_top R hR
    set c : Fin r → ℂ := fun a => φ fun j => if a = j then 1 else 0 with hc
    have hφc : ∀ x, φ x = ∑ a, x a * c a := fun x => LinearMap.pi_apply_eq_sum_univ φ x
    have hb : LinearIndependent ℂ fun a => (b a).1 :=
      b.linearIndependent.map' (holomorphicDifferentials I J m).subtype (Submodule.ker_subtype _)
    have h1 : ∑ a, c a • (b a).1 = 0 := by
      refine LinearMap.ext fun v => ?_
      have h2 : φ (B v) = 0 := hφR ⟨v, rfl⟩
      rw [hφc] at h2
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
      exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans h2
    have h3 := Fintype.linearIndependent_iff.1 hb c h1
    exact hφ (LinearMap.ext fun x => by simp [hφc, h3])

/-- Where the differentials of holomorphic functions separate the tangent vectors their number is
half the dimension. -/
theorem finrank_eq_two_mul (hJ : HasHolomorphicFunctionsAt I J m) [FiniteDimensional ℝ E] :
    finrank ℝ E = 2 * finrank ℂ (holomorphicDifferentials I J m) := by
  have h1 := (LinearEquiv.ofBijective (LinearMap.pi fun a =>
    (finBasis ℂ (holomorphicDifferentials I J m) a).1)
      (bijective_basis_holomorphicDifferentials hJ _)).finrank_eq
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Complex.finrank_real_complex, smul_eq_mul] at h1
  omega

/-- **Holomorphic coordinates.** Where the differentials of holomorphic functions separate the
tangent vectors there is a chart with holomorphic coordinates. -/
theorem exists_isHolomorphicChart [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hJ : HasHolomorphicFunctionsAt I J m) {N : ℕ} (hN : finrank ℝ E = 2 * N) :
    ∃ z : OpenPartialHomeomorph M (Fin N → ℂ), m ∈ z.source ∧ IsHolomorphicChart I J z := by
  obtain rfl : finrank ℂ (holomorphicDifferentials I J m) = N := by
    have := finrank_eq_two_mul hJ
    omega
  set b := finBasis ℂ (holomorphicDifferentials I J m)
  have hb := bijective_basis_holomorphicDifferentials hJ b
  choose f hf hfb using fun a => (b a).2
  obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.1 (eventually_all.2 hf)
  have hsm : ContMDiffOn I 𝓘(ℝ, Fin _ → ℂ) ∞ (fun x a => f a x) U := fun x hx =>
    (contMDiffAt_pi_space.2 fun a => (hU x hx a).1).contMDiffWithinAt
  have hmd := (hsm.contMDiffAt (hUo.mem_nhds hmU)).mdifferentiableAt (by simp)
  obtain ⟨e, hme, hes, hev, -, hei⟩ :=
    Manifold.exists_openPartialHomeomorph_of_bijective_fderiv hUo hmU hsm (by
      have h1 : ∀ v, fderiv ℝ ((fun x a => f a x) ∘ (extChartAt I m).symm) (extChartAt I m m) v =
          (id (mfderiv I 𝓘(ℝ, Fin _ → ℂ) (fun x a => f a x) m v) : Fin _ → ℂ) := fun v => by
        rw [hmd.mfderiv, I.range_eq_univ, fderivWithin_univ]
        rfl
      have h2 : ∀ v a, (id (mfderiv I 𝓘(ℝ, Fin _ → ℂ) (fun x a => f a x) m v) : Fin _ → ℂ) a =
          (b a).1 v := fun v a => (congrArg (fun L : E →L[ℝ] ℂ => L v)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin _ => ℂ) a).hasMFDerivAt.comp m
          hmd.hasMFDerivAt).mfderiv).symm.trans (hfb a v)
      convert hb using 1
      exact funext fun v => (h1 v).trans (funext (h2 v)))
  refine ⟨e, hme, fun x hx a => (hU x (hes hx).1 a).congr_of_eventuallyEq ?_, hei⟩
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrFun (hev y hy) a

/-- A function with a complex linear real derivative is complex differentiable. -/
theorem differentiableAt_of_fderiv_I_smul {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {F : V → W} {c : V} (hF : DifferentiableAt ℝ F c)
    (h : ∀ w, fderiv ℝ F c (Complex.I • w) = Complex.I • fderiv ℝ F c w) :
    DifferentiableAt ℂ F c := by
  let L : V →L[ℂ] W :=
    { toFun := fderiv ℝ F c
      map_add' := map_add _
      map_smul' := fun a w => by
        rw [RingHom.id_apply, ← Complex.re_add_im a, add_smul, add_smul, mul_smul, mul_smul,
          map_add, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
          map_smul, map_smul, h]
      cont := (fderiv ℝ F c).continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) hF.hasFDerivAt rfl).differentiableAt

namespace IsHolomorphicChart

variable {N : ℕ} {z : OpenPartialHomeomorph M (Fin N → ℂ)} (hz : IsHolomorphicChart I J z)
  {f : M → ℂ}

include hz

/-- The inverse of a holomorphic chart is smooth at every point of the target. -/
theorem contMDiffAt_symm (hm : m ∈ z.source) :
    ContMDiffAt 𝓘(ℝ, Fin N → ℂ) I ∞ z.symm (z m) :=
  hz.contMDiffOn_symm.contMDiffAt (z.open_target.mem_nhds (z.map_source hm))

/-- The differentials of the coordinates take all values. -/
theorem exists_dComplex_eq (hm : m ∈ z.source) (w : Fin N → ℂ) :
    ∃ v : E, ∀ a, dComplex I (fun y => z y a) m v = w a := by
  refine ⟨(id (mfderiv 𝓘(ℝ, Fin N → ℂ) I z.symm (z m) w) : E), fun a => ?_⟩
  have h0 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => z y a) (z.symm (z m)) := by
    rw [z.left_inv hm]
    exact (hz.holomorphic m hm a).1.mdifferentiableAt (by simp)
  have h1 := (h0.hasMFDerivAt.comp (z m)
    ((hz.contMDiffAt_symm hm).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h2 : (fun y => z y a) ∘ z.symm =ᶠ[𝓝 (z m)]
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) a := by
    filter_upwards [z.open_target.mem_nhds (z.map_source hm)] with c hc
    exact congrFun (z.right_inv hc) a
  rw [h2.mfderiv_eq, (ContinuousLinearMap.hasMFDerivAt _).mfderiv] at h1
  have h3 := (congrArg (fun L : (Fin N → ℂ) →L[ℝ] ℂ => L w) h1).symm
  have h4 : dComplex I (fun y => z y a) (z.symm (z m)) = dComplex I (fun y => z y a) m := by
    rw [z.left_inv hm]
  exact (congrArg (fun L : E →L[ℝ] ℂ => L _) h4).symm.trans h3

/-- The differential of a function in terms of the coordinates. -/
theorem dComplex_eq (hm : m ∈ z.source) (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f m) (v : E) :
    dComplex I f m v =
      fderiv ℝ (fun c => f (z.symm c)) (z m) fun a => dComplex I (fun y => z y a) m v := by
  have h0 : f =ᶠ[𝓝 m] fun x => f (z.symm (z x)) := by
    filter_upwards [z.open_source.mem_nhds hm] with x hx
    rw [z.left_inv hx]
  have h1 : ContMDiffAt 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℂ) ∞ (fun c => f (z.symm c)) (z m) := by
    refine ContMDiffAt.comp (z m) ?_ (hz.contMDiffAt_symm hm)
    rwa [z.left_inv hm]
  rw [dComplex_congr h0]
  exact dComplex_comp (F := fun c => f (z.symm c)) (fun a => (hz.holomorphic m hm a).1)
    (h1.contDiffAt.differentiableAt (by simp)) v

/-- A function that is holomorphic at a point is a complex differentiable function of the
coordinates. -/
theorem differentiableAt (hm : m ∈ z.source) (hf : IsHolomorphicFunctionAt I J f m) :
    DifferentiableAt ℂ (fun c => f (z.symm c)) (z m) := by
  have h1 : ContMDiffAt 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℂ) ∞ (fun c => f (z.symm c)) (z m) := by
    refine ContMDiffAt.comp (z m) ?_ (hz.contMDiffAt_symm hm)
    rw [z.left_inv hm]
    exact hf.1
  refine differentiableAt_of_fderiv_I_smul (h1.contDiffAt.differentiableAt (by simp)) fun w => ?_
  obtain ⟨v, hv⟩ := hz.exists_dComplex_eq hm w
  have h2 := hf.2 v
  rw [hz.dComplex_eq hm hf.1, hz.dComplex_eq hm hf.1] at h2
  simp only [(hz.holomorphic m hm _).2, hv] at h2
  exact h2

/-- A function that is holomorphic near a point is an analytic function of the coordinates. -/
theorem analyticAt (hm : m ∈ z.source) (hf : ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) :
    AnalyticAt ℂ (fun c => f (z.symm c)) (z m) := by
  obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.1 hf
  refine StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn
    (z.isOpen_inter_preimage_symm hUo) (fun c hc => ?_) (z m)
    ⟨z.map_source hm, by rwa [mem_preimage, z.left_inv hm]⟩
  have h1 := hz.differentiableAt (z.map_target hc.1) (hU _ hc.2)
  rw [z.right_inv hc.1] at h1
  exact h1.differentiableWithinAt

/-- The coordinates are holomorphic near every point of the source. -/
theorem eventually (hm : m ∈ z.source) (a : Fin N) :
    ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J (fun y => z y a) x := by
  filter_upwards [z.open_source.mem_nhds hm] with x hx using hz.holomorphic x hx a

/-- An analytic function of the coordinates is holomorphic. -/
theorem eventually_comp (hm : m ∈ z.source) {F : (Fin N → ℂ) → ℂ} (hF : AnalyticAt ℂ F (z m)) :
    ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J (fun y => F (z y)) x := by
  filter_upwards [(z.continuousAt hm).eventually hF.eventually_analyticAt,
    z.open_source.mem_nhds hm] with x hx hxs
  exact .comp hx fun a => hz.holomorphic x hxs a

end IsHolomorphicChart

section Consequences

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] {f : M → ℂ}

/-- **Hadamard's lemma.** A function that is holomorphic near `m` and vanishes at `m` together with
its differential is a sum of products of two holomorphic functions that vanish at `m`. -/
theorem exists_eq_sum_mul (hJ : HasHolomorphicFunctionsAt I J m)
    (hf : ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) (h0 : f m = 0)
    (hd : dComplex I f m = 0) :
    ∃ (N : ℕ) (g h : Fin N → M → ℂ), (∀ a, ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J (g a) x) ∧
      (∀ a, ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J (h a) x) ∧ (∀ a, g a m = 0) ∧
      (∀ a, h a m = 0) ∧ ∀ᶠ x in 𝓝 m, f x = ∑ a, g a x * h a x := by
  obtain ⟨z, hm, hz⟩ := exists_isHolomorphicChart hJ (finrank_eq_two_mul hJ)
  obtain ⟨G, hG, hGm, hev⟩ := exists_eq_add_apply_sub (hz.analyticAt hm hf)
  have hG0 : G (z m) = 0 := by
    rw [hGm]
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, hv⟩ := hz.exists_dComplex_eq hm w
    have h1 := hz.dComplex_eq hm hf.self_of_nhds.1 v
    rw [hd, (hz.differentiableAt hm hf.self_of_nhds).fderiv_restrictScalars ℝ] at h1
    simp only [hv] at h1
    exact h1.symm
  refine ⟨_, fun a x => z x a - z m a, fun a x => G (z x) fun j => if a = j then 1 else 0,
    fun a => (hz.eventually hm a).mono fun x hx => hx.sub (.const _), fun a =>
      hz.eventually_comp hm (F := fun c => G c fun j => if a = j then 1 else 0)
        (((ContinuousLinearMap.apply ℂ ℂ fun j => if a = j then (1 : ℂ) else 0).analyticAt _).comp
          hG), fun a => sub_self _, fun a => by simp only [hG0, zero_apply], ?_⟩
  filter_upwards [(z.continuousAt hm).eventually hev, z.open_source.mem_nhds hm] with x hx hxs
  rw [z.left_inv hxs, z.left_inv hm, h0, zero_add] at hx
  rw [hx]
  exact LinearMap.pi_apply_eq_sum_univ (G (z x)).toLinearMap _

/-- **The maximum principle.** A holomorphic function whose absolute value has a local maximum at
`m` is constant near `m`. -/
theorem eventually_eq_of_isLocalMax_norm (hJ : HasHolomorphicFunctionsAt I J m)
    (hf : ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) (hmax : IsLocalMax (fun x => ‖f x‖) m) :
    ∀ᶠ x in 𝓝 m, f x = f m := by
  obtain ⟨z, hm, hz⟩ := exists_isHolomorphicChart hJ (finrank_eq_two_mul hJ)
  have h1 : ∀ᶠ c in 𝓝 (z m), DifferentiableAt ℂ (fun c => f (z.symm c)) c :=
    (hz.analyticAt hm hf).eventually_analyticAt.mono fun c hc => hc.differentiableAt
  have h2 : IsLocalMax (norm ∘ fun c => f (z.symm c)) (z m) := by
    have hs : Tendsto z.symm (𝓝 (z m)) (𝓝 m) := z.tendsto_symm hm
    filter_upwards [hs.eventually hmax] with c hc
    rw [comp_apply, comp_apply, z.left_inv hm]
    exact hc
  filter_upwards [(z.continuousAt hm).eventually (Complex.eventually_eq_of_isLocalMax_norm h1 h2),
    z.open_source.mem_nhds hm] with x hx hxs
  rwa [z.left_inv hxs, z.left_inv hm] at hx

/-- **Liouville's theorem.** On a compact connected manifold holomorphic functions are constant. -/
theorem exists_forall_eq_of_isHolomorphicFunctionAt [CompactSpace M] [PreconnectedSpace M]
    (hJ : ∀ m, HasHolomorphicFunctionsAt I J m) (hf : ∀ m, IsHolomorphicFunctionAt I J f m) :
    ∃ c, ∀ m, f m = c := by
  cases isEmpty_or_nonempty M
  · exact ⟨0, fun m => isEmptyElim m⟩
  have hc : Continuous f := continuous_iff_continuousAt.2 fun m => (hf m).1.continuousAt
  obtain ⟨m₀, -, hm₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.norm.continuousOn
  have hclopen : IsClopen {m | f m = f m₀} := by
    refine ⟨isClosed_eq hc continuous_const, isOpen_iff_mem_nhds.2 fun m (hm : f m = f m₀) => ?_⟩
    have hmax : IsLocalMax (fun x => ‖f x‖) m := .of_forall fun x =>
      (hm₀ (mem_univ x)).trans_eq (congrArg norm hm.symm)
    filter_upwards [eventually_eq_of_isLocalMax_norm (hJ m) (.of_forall hf) hmax] with x hx
    exact hx.trans hm
  exact ⟨f m₀, fun m => (hclopen.eq_univ ⟨m₀, rfl⟩ ▸ mem_univ m : m ∈ {m | f m = f m₀})⟩

end Consequences

end FurtherTheory.Faithful

end
