/-
From trigonometric solutions to families of operators.
-/
import Canon.Algebra.Lie.YangBaxter.Trichotomy
import Canon.Lemmas.Lie.TrigonometricRMatrix.GaugeTransform
import Canon.Lemmas.Lie.TrigonometricRMatrix.PeriodicKernel
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Reduction of trigonometric solutions

A trigonometric solution is neither elliptic nor equivalent to a rational map, for its poles form
the multiples of one number. When it is equivalent to a rational map of an exponential, the gauge
that does this, a scale and a scalar turn the monodromy into an automorphism of finite order and the
operator of the solution into the kernel of a family with the loop equations on the eigenspaces of
that automorphism.

## Main results

* `LieAlgebra.exists_gauge_of_trichotomy`: the trichotomy leaves the rational maps of an
  exponential.
* `LieAlgebra.BelavinDrinfeld.exists_isLoopCayley_of_monodromy`: the family.
* `LieAlgebra.BelavinDrinfeld.exists_isLoopCayley_of_trigonometric`: the family of a solution with
  inner monodromy.
-/

noncomputable section

open TensorProduct Module Module.End Filter Topology Set Complex

namespace LieAlgebra

/-- A property that holds codiscretely holds near every point, that point excepted. -/
theorem eventually_nhdsNE_of_codiscrete {P : ℂ → Prop} (h : ∀ᶠ z in codiscrete ℂ, P z) (u : ℂ) :
    ∀ᶠ z in 𝓝[≠] u, P z := by
  have h := disjoint_principal_right.1 (mem_codiscrete.1 h u)
  rwa [compl_compl] at h

/-- An affine change of the variable keeps punctured neighbourhoods. -/
theorem tendsto_affine_nhdsNE {μ : ℂ} (hμ : μ ≠ 0) (c z : ℂ) :
    Tendsto (fun s => μ * s + c) (𝓝[≠] z) (𝓝[≠] (μ * z + c)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((((continuous_const_mul μ).add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simpa [hμ] using hs

/-- Scaling the element scales the parameter of `exp (u ad a)`. -/
theorem expAdjoint_smul {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] (a : g)
    (ν u : ℂ) : expAdjoint (ν • a) u = expAdjoint a (ν * u) := by
  unfold expAdjoint
  rw [map_smul, smul_smul, mul_comm]

section Poles

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A map that agrees near a point with a map regular there has no pole at it. -/
theorem notMem_poleSet_of_eventuallyEq {r s : ℂ → V} {u : ℂ} (hs : IsRegularAt s u)
    (h : r =ᶠ[𝓝[≠] u] s) : u ∉ poleSet r := by
  rintro ⟨φ, hφ⟩
  rw [meromorphicOrderAt_congr (f₂ := fun z => φ (s z)) (h.mono fun z hz => by simp [hz])] at hφ
  exact hφ.not_ge (hs φ).meromorphicOrderAt_nonneg

/-- A translation followed by an injective linear map keeps the poles. -/
theorem add_mem_poleSet {r : ℂ → V} {γ ω : ℂ} (T : V →ₗ[ℂ] V) (hT : Function.Injective T)
    (h : ∀ᶠ z in 𝓝[≠] γ, r (z + ω) = T (r z)) (hγ : γ ∈ poleSet r) : γ + ω ∈ poleSet r := by
  obtain ⟨φ, hφ⟩ := hγ
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hT)
  refine ⟨φ ∘ₗ S, ?_⟩
  rw [← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  rw [meromorphicOrderAt_congr (f₂ := fun z => φ (r z))]
  · exact hφ
  filter_upwards [h] with z hz
  simp only [Function.comp_apply, LinearMap.comp_apply, hz]
  exact congrArg φ (LinearMap.congr_fun hS (r z))

end Poles

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

omit [FiniteDimensional ℂ g] in
/-- A meromorphic map annihilated by an element near every point is annihilated at regular
points. -/
theorem lie_eq_zero_of_eventually {r : ℂ → g ⊗[ℂ] g} {a : g} {u : ℂ} (hr : IsRegularAt r u)
    (h : ∀ᶠ z in 𝓝[≠] u, ⁅a, r z⁆ = 0) : ⁅a, r u⁆ = 0 :=
  IsRegularAt.eq_of_eventuallyEq (r := fun z => ⁅a, r z⁆) (r' := fun _ => 0)
    (fun ψ => hr (ψ ∘ₗ LieModule.toEnd ℂ g (g ⊗[ℂ] g) a)) (fun _ => analyticAt_const) h

/-- A trigonometric solution for which the trichotomy holds is carried by a gauge to a rational
map of an exponential. -/
theorem exists_gauge_of_trichotomy {r R : ℂ → g ⊗[ℂ] g} {p : ℂ} (hp : p ≠ 0)
    (hpole : poleSet r = AddSubgroup.zmultiples p)
    (hR : IsMeromorphicMapOn R univ) (hrR : r =ᶠ[codiscrete ℂ] R)
    (htri : (∃ (ω₁ ω₂ : ℂ) (A₁ A₂ : g ≃ₗ⁅ℂ⁆ g), LinearIndependent ℝ ![ω₁, ω₂] ∧
        (fun u => R (u + ω₁)) =ᶠ[codiscrete ℂ]
          (fun u => LinearMap.rTensor g (A₁ : g →ₗ[ℂ] g) (R u)) ∧
        (fun u => R (u + ω₂)) =ᶠ[codiscrete ℂ]
          (fun u => LinearMap.rTensor g (A₂ : g →ₗ[ℂ] g) (R u))) ∨
      (∃ (k : ℂ) (f : ℂ → g ⊗[ℂ] g), k ≠ 0 ∧ IsRationalMap f ∧
        IsGaugeStep R fun u => f (exp (k * u))) ∨
      ∃ f : ℂ → g ⊗[ℂ] g, IsRationalMap f ∧ IsGaugeStep R f) :
    ∃ (k c lam : ℂ) (σ : g ≃ₗ⁅ℂ⁆ g) (a : g) (f : ℂ → g ⊗[ℂ] g),
      k ≠ 0 ∧ c ≠ 0 ∧ lam ≠ 0 ∧ IsRationalMap f ∧
      (∀ u, IsRegularAt r u → ⁅a, r u⁆ = 0) ∧
      ∀ z, ∀ᶠ u in 𝓝[≠] z, f (exp (k * u)) = c • TensorProduct.map (σ : g →ₗ[ℂ] g)
        (σ : g →ₗ[ℂ] g) (LinearMap.rTensor g (expAdjoint a u) (r (lam * u))) := by
  have hrR' := eventually_nhdsNE_of_codiscrete hrR
  have hann : ∀ {a : g}, (∀ u, IsRegularAt R u → ⁅a, R u⁆ = 0) →
      ∀ u, IsRegularAt r u → ⁅a, r u⁆ = 0 := fun ha u hu =>
    lie_eq_zero_of_eventually hu <| by
      filter_upwards [hrR' u, (eventually_isRegularAt u).2 hR] with z hz hz'
      rw [hz, ha z hz']
  have hgauge : ∀ {F : ℂ → g ⊗[ℂ] g}, IsGaugeStep R F →
      ∃ (c lam : ℂ) (σ : g ≃ₗ⁅ℂ⁆ g) (a : g), c ≠ 0 ∧ lam ≠ 0 ∧
        (∀ u, IsRegularAt r u → ⁅a, r u⁆ = 0) ∧
        ∀ z, ∀ᶠ u in 𝓝[≠] z, F u = c • TensorProduct.map (σ : g →ₗ[ℂ] g)
          (σ : g →ₗ[ℂ] g) (LinearMap.rTensor g (expAdjoint a u) (r (lam * u))) := by
    rintro F ⟨c, lam, σ, a, ha, heq⟩
    refine ⟨c, lam, σ, a, c.ne_zero, lam.ne_zero, hann ha, fun z => ?_⟩
    have ht : Tendsto (fun u : ℂ => lam * u) (𝓝[≠] z) (𝓝[≠] (lam * z)) := by
      simpa using tendsto_affine_nhdsNE lam.ne_zero 0 z
    filter_upwards [eventually_nhdsNE_of_codiscrete heq z, ht.eventually (hrR' (lam * z))]
      with u hu hu'
    rw [hu, hu', Units.smul_def]
  rcases htri with ⟨ω₁, ω₂, A₁, A₂, hω, h₁, h₂⟩ | ⟨k, f, hk, hf, hF⟩ | ⟨f, hf, hF⟩
  · exfalso
    have h0 : (0 : ℂ) ∈ poleSet r := by
      rw [hpole]
      exact zero_mem (AddSubgroup.zmultiples p)
    have hper : ∀ {ω : ℂ} (A : g ≃ₗ⁅ℂ⁆ g), (fun u => R (u + ω)) =ᶠ[codiscrete ℂ]
        (fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (R u)) → ω ∈ poleSet r := fun {ω} A h => by
      rw [← zero_add ω]
      refine add_mem_poleSet (LinearMap.rTensor g (A : g →ₗ[ℂ] g)) ?_ ?_ h0
      · exact (LinearEquiv.rTensor g A.toLinearEquiv).injective
      have ht : Tendsto (fun s => s + ω) (𝓝[≠] (0 : ℂ)) (𝓝[≠] ω) := by
        simpa using tendsto_affine_nhdsNE one_ne_zero ω 0
      filter_upwards [eventually_nhdsNE_of_codiscrete h 0, hrR' 0, ht.eventually (hrR' ω)]
        with z hz hz0 hzω
      rw [hzω, hz0]
      exact hz
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hpole ▸ hper A₁ h₁)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hpole ▸ hper A₂ h₂)
    obtain ⟨-, hm0⟩ := LinearIndependent.pair_iff.1 hω (n : ℝ) (-(m : ℝ)) (by
      rw [← hm, ← hn]
      simp only [zsmul_eq_mul, Complex.real_smul]
      push_cast
      ring)
    have hm' : m = 0 := by exact_mod_cast neg_eq_zero.1 hm0
    exact hω.ne_zero 0 (by simpa [hm'] using hm.symm)
  · obtain ⟨c, lam, σ, a, hc, hlam, ha, heq⟩ := hgauge hF
    exact ⟨k, c, lam, σ, a, f, hk, hc, hlam, hf, ha, heq⟩
  · exfalso
    obtain ⟨c, lam, σ, a, hc, hlam, -, heq⟩ := hgauge hF
    obtain ⟨φ, hφ, hφ0, hφd⟩ := exists_expAdjoint_path a
    obtain ⟨q, P, hq, hf⟩ := hf
    obtain ⟨n, hn⟩ : ∃ n : ℕ, q.eval ((n : ℂ) * p * lam⁻¹) ≠ 0 := by
      by_contra! h
      refine hq (Polynomial.eq_zero_of_infinite_isRoot q (Set.Infinite.mono ?_
        (Set.infinite_range_of_injective (f := fun n : ℕ => (n : ℂ) * p * lam⁻¹)
          fun m n hmn => ?_)))
      · rintro _ ⟨n, rfl⟩
        exact h n
      · simpa [hlam, hp] using hmn
    set u₀ := (n : ℂ) * p * lam⁻¹
    have hmem : (n : ℂ) * p ∈ poleSet r := by
      rw [hpole]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩
    refine notMem_poleSet_of_eventuallyEq
      (s := fun w => c⁻¹ • TensorProduct.map (((φ (-(lam⁻¹ * w))) : g →ₗ[ℂ] g)) LinearMap.id
        (TensorProduct.map (σ.symm : g →ₗ[ℂ] g) (σ.symm : g →ₗ[ℂ] g) (f (lam⁻¹ * w))))
      ?_ ?_ hmem
    · have hfreg : IsRegularAt f u₀ := fun ψ => by
        have h : AnalyticAt ℂ (fun z => (q.eval z)⁻¹ * P.sum fun i v => z ^ i * ψ v) u₀ :=
          ((q.differentiable.analyticAt u₀).fun_inv hn).mul
            (Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_id.pow i).mul analyticAt_const)
        refine h.congr ?_
        filter_upwards [q.continuous.continuousAt.eventually_ne hn] with z hz
        simp [hf z hz, map_finsuppSum, smul_eq_mul]
      have hin : IsRegularAt (fun w => f (lam⁻¹ * w)) ((n : ℂ) * p) := by
        have h : IsRegularAt f (0 + lam⁻¹ * ((n : ℂ) * p)) := by
          rw [zero_add, mul_comm]
          exact hfreg
        simpa using IsRegularAt.comp_affine h
      have hin' : IsRegularAt (fun w => TensorProduct.map (σ.symm : g →ₗ[ℂ] g)
          (σ.symm : g →ₗ[ℂ] g) (f (lam⁻¹ * w))) ((n : ℂ) * p) := fun ψ =>
        hin (ψ ∘ₗ TensorProduct.map (σ.symm : g →ₗ[ℂ] g) (σ.symm : g →ₗ[ℂ] g))
      intro ψ
      refine (hin'.map_path (fun w => φ (-(lam⁻¹ * w))) (fun _ => φ 0)
        (fun x ξ => (hφd x ξ).comp ((differentiable_id.const_mul _).fun_neg))
        (fun _ _ => differentiable_const _) (c⁻¹ • ψ)).congr (Eventually.of_forall fun w => ?_)
      simp [show (φ 0 : g →ₗ[ℂ] g) = LinearMap.id from LinearMap.ext hφ0]
    · have ht : Tendsto (fun w => lam⁻¹ * w) (𝓝[≠] ((n : ℂ) * p)) (𝓝[≠] u₀) := by
        have h := tendsto_affine_nhdsNE (inv_ne_zero hlam) 0 ((n : ℂ) * p)
        simp only [add_zero] at h
        rwa [mul_comm lam⁻¹] at h
      filter_upwards [ht.eventually (heq u₀)] with w hw
      rw [hw, map_smul, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        ← mul_assoc lam, mul_inv_cancel₀ hlam, one_mul, LinearMap.rTensor, ← hφ,
        ← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply,
        ← TensorProduct.map_comp, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
      have hid : (σ.symm : g →ₗ[ℂ] g) ∘ₗ (σ : g →ₗ[ℂ] g) = LinearMap.id :=
        LinearMap.ext σ.symm_apply_apply
      have hfirst : (((φ (-(lam⁻¹ * w)) : g →ₗ[ℂ] g) ∘ₗ (σ.symm : g →ₗ[ℂ] g)) ∘ₗ
          (σ : g →ₗ[ℂ] g)) ∘ₗ (φ (lam⁻¹ * w) : g →ₗ[ℂ] g) = LinearMap.id := by
        refine LinearMap.ext fun x => ?_
        rw [LinearMap.comp_assoc _ _ (φ (-(lam⁻¹ * w)) : g →ₗ[ℂ] g), hid, LinearMap.comp_id,
          hφ, hφ, LinearMap.comp_apply,
          ← (hasDerivAt_expAdjoint a x 0 (-(lam⁻¹ * w))).2.2, neg_add_cancel]
        exact (hasDerivAt_expAdjoint a x 0 0).2.1
      simp only [LinearMap.comp_id, LinearMap.id_comp, hfirst, hid, TensorProduct.map_id,
        LinearMap.id_apply]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- Applying an analytic family of operators to a meromorphic map gives a meromorphic map. -/
theorem meromorphicAt_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : ℂ → E →L[ℂ] E} {f : ℂ → E} {z : ℂ} (hW : AnalyticAt ℂ W z) (hf : MeromorphicAt f z) :
    MeromorphicAt (fun u => W u (f u)) z := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, (analyticAt_apply hW hn).congr (Eventually.of_forall fun u => by simp)⟩

/-- An entire family of automorphisms is entire as a family of continuous operators. -/
theorem differentiable_clm_path (φ : ℂ → g ≃ₗ⁅ℂ⁆ g)
    (hφ : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) :
    Differentiable ℂ fun u => LinearMap.toContinuousLinearMap (φ u : g →ₗ[ℂ] g) := by
  let b := Module.finBasis ℂ (g →L[ℂ] g)
  let b' := Module.finBasis ℂ g
  have hb : ∀ i, Differentiable ℂ
      fun u => b.coord i (LinearMap.toContinuousLinearMap (φ u : g →ₗ[ℂ] g)) := fun i => by
    let L : Module.End ℂ g →ₗ[ℂ] ℂ := b.coord i ∘ₗ
      (LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] g) ≃ₗ[ℂ] (g →L[ℂ] g)).toLinearMap
    let bE := b'.end
    have h : (fun u => b.coord i (LinearMap.toContinuousLinearMap (φ u : g →ₗ[ℂ] g))) =
        fun u => ∑ jk, b'.coord jk.1 (φ u (b' jk.2)) * L (bE jk) := by
      funext u
      change L (φ u : g →ₗ[ℂ] g) = _
      conv_lhs => rw [← bE.sum_repr (φ u : g →ₗ[ℂ] g), map_sum]
      refine Finset.sum_congr rfl fun jk _ => ?_
      rw [map_smul, smul_eq_mul, show bE.repr (φ u : g →ₗ[ℂ] g) jk =
        LinearMap.toMatrix b' b' (φ u : g →ₗ[ℂ] g) jk.1 jk.2 from rfl, LinearMap.toMatrix_apply]
      rfl
    rw [h]
    exact Differentiable.fun_sum fun jk _ => (hφ _ _).mul_const _
  have h : (fun u => LinearMap.toContinuousLinearMap (φ u : g →ₗ[ℂ] g)) = fun u =>
      ∑ i, b.coord i (LinearMap.toContinuousLinearMap (φ u : g →ₗ[ℂ] g)) • b i :=
    funext fun u => (b.sum_repr _).symm
  rw [h]
  exact Differentiable.fun_sum fun i _ => (hb i).smul_const _

namespace BelavinDrinfeld

variable [IsSimple ℂ g]

/-- The operators of a solution commute, near every point, with the monodromy,
which commutes with the exponentials of `ad` of an element annihilating the solution. -/
theorem monodromy_commute {r : ℂ → g ⊗[ℂ] g} (hr : IsDifferenceYangBaxterSolution r univ)
    (hnd : IsNondegenerateOn r univ) {p : ℂ} {A₁ : g ≃ₗ⁅ℂ⁆ g}
    (hmon : ∀ z, ∀ᶠ w in 𝓝[≠] z, ∀ η,
      killingContract ℂ g (r (w + p)) η = A₁ (killingContract ℂ g (r w) η))
    {a : g} (ha : ∀ u, IsRegularAt r u → ⁅a, r u⁆ = 0) {φ : ℂ → g ≃ₗ⁅ℂ⁆ g}
    (hφ : ∀ u, (φ u : g →ₗ[ℂ] g) = expAdjoint a u) :
    (∀ v x, φ v (A₁ x) = A₁ (φ v x)) ∧
      ∀ z, ∀ᶠ w in 𝓝[≠] z, ∀ η,
        killingContract ℂ g (r w) (A₁ η) = A₁ (killingContract ℂ g (r w) η) := by
  have hsol := isSolutionOn_contractCLM isOpen_univ isPreconnected_univ (mem_univ 0) hr hnd
  have hreg := fun z => (eventually_isRegularAt (r := r) z).2 hr.1
  have hshift : ∀ c z : ℂ, Tendsto (fun w => w + c) (𝓝[≠] z) (𝓝[≠] (z + c)) := fun c z => by
    simpa using tendsto_affine_nhdsNE one_ne_zero c z
  have hneg : ∀ c z : ℂ, Tendsto (fun w => -(w + c)) (𝓝[≠] z) (𝓝[≠] (-(z + c))) := fun c z => by
    simpa [neg_add, add_comm] using tendsto_affine_nhdsNE (neg_ne_zero.2 one_ne_zero) (-c) z
  have hneg0 : ∀ z : ℂ, Tendsto (fun w => -w) (𝓝[≠] z) (𝓝[≠] (-z)) := fun z => by
    simpa using hneg 0 z
  have hRφ : ∀ w, IsRegularAt r w → ∀ v x, killingContract ℂ g (r w) (φ v x) =
      φ v (killingContract ℂ g (r w) x) := fun w hw =>
    killingContract_comm_expAdjoint hφ (ha w hw)
  refine ⟨fun v => ?_, fun z => ?_⟩
  · obtain ⟨w, ⟨⟨hwb, hw⟩, hwp⟩, hwm⟩ := (((hsol.nondegenerate.and (hreg 0)).and
      ((hshift p 0).eventually (hreg _))).and (hmon 0)).exists
    intro x
    obtain ⟨y, rfl⟩ := hwb.2 x
    rw [contractCLM_apply, ← hwm, ← hRφ _ hwp, hwm, hRφ _ hw]
  · have hunit : ∀ w, IsRegularAt r w → IsRegularAt r (-w) → ∀ η θ,
        killingForm ℂ g (killingContract ℂ g (r w) η) θ =
          -killingForm ℂ g η (killingContract ℂ g (r (-w)) θ) := fun w hw hw' η θ => by
      have h := hsol.killingAdjoint_neg (mem_univ w) (mem_univ _)
        (analyticAt_contractCLM_iff.2 hw) (analyticAt_contractCLM_iff.2 hw')
      have h' := killingForm_killingAdjoint_left (contractCLM g (r (-w))) η θ
      rw [h] at h'
      simpa [contractCLM_apply, neg_eq_iff_eq_neg] using h'
    filter_upwards [hreg z, (hneg0 z).eventually (hreg _), (hshift p z).eventually (hreg _),
      (hneg p z).eventually ((hreg _).and (hmon _)), hmon z]
      with w hw hw' hwp ⟨hwp', hm'⟩ hm η
    have hw0 : -(w + p) + p = -w := by ring
    refine killingForm_ext fun x => ?_
    rw [LieModule.traceForm_comm ℂ g g _ x, LieModule.traceForm_comm ℂ g g _ x]
    have h1 := hunit (-(w + p)) hwp' (by simpa using hwp) x η
    rw [neg_neg, hm] at h1
    have h2 := hunit (-w) hw' (by simpa using hw) x (A₁ η)
    rw [neg_neg, ← hw0, hm', killingForm_of_equiv_apply] at h2
    exact neg_injective (h2.symm.trans h1)

/-- A trigonometric solution is, up to holomorphic equivalence, the tensor of a family with the loop
equations on the eigenspaces of an automorphism of finite order, which is the monodromy followed by an
automorphism on an entire path from the identity, up to conjugation. The last hypothesis is the
trichotomy for the solution. -/
theorem exists_isLoopCayley_of_monodromy {r : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ)
    (htrig : IsTrigonometric r) {p : ℂ} {A₁ : g ≃ₗ⁅ℂ⁆ g}
    (hpole : poleSet r = AddSubgroup.zmultiples p)
    (hAp : (fun u => r (u + p)) =ᶠ[codiscrete ℂ]
      fun u => LinearMap.rTensor g (A₁ : g →ₗ[ℂ] g) (r u))
    {R : ℂ → g ⊗[ℂ] g} (hR : IsMeromorphicMapOn R univ) (hrR : r =ᶠ[codiscrete ℂ] R)
    (htri : (∃ (ω₁ ω₂ : ℂ) (A₁ A₂ : g ≃ₗ⁅ℂ⁆ g), LinearIndependent ℝ ![ω₁, ω₂] ∧
        (fun u => R (u + ω₁)) =ᶠ[codiscrete ℂ]
          (fun u => LinearMap.rTensor g (A₁ : g →ₗ[ℂ] g) (R u)) ∧
        (fun u => R (u + ω₂)) =ᶠ[codiscrete ℂ]
          (fun u => LinearMap.rTensor g (A₂ : g →ₗ[ℂ] g) (R u))) ∨
      (∃ (k : ℂ) (f : ℂ → g ⊗[ℂ] g), k ≠ 0 ∧ IsRationalMap f ∧
        IsGaugeStep R fun u => f (exp (k * u))) ∨
      ∃ f : ℂ → g ⊗[ℂ] g, IsRationalMap f ∧ IsGaugeStep R f) :
    ∃ (N : ℕ) (F : ℤ → Module.End ℂ g) (B σ : g ≃ₗ⁅ℂ⁆ g) (φ : ℂ → g ≃ₗ⁅ℂ⁆ g)
      (r' : ℂ → g ⊗[ℂ] g),
      IsLoopCayley (killingForm ℂ g) N
        (fun n => eigenspace (B : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / N) ^ n)) F ∧
      (B : g →ₗ[ℂ] g) ^ N = 1 ∧ (∀ x, φ 0 x = x) ∧
      (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) ∧
      (∀ x, B (σ x) = σ (φ 1 (A₁ x))) ∧
      (∀ s, LinearMap.BilinForm.tensorOperator (killingForm ℂ g)
        (TensorProduct.comm ℂ g g (r' s)) = loopKernel N
          (fun n => eigenspace (B : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / N) ^ n)) F s) ∧
      IsHolomorphicallyEquivalent r r' := by
  have hp : p ≠ 0 := by
    rintro rfl
    obtain ⟨q, hq0, hq⟩ := htrig.2
    have h : q ∈ AddSubgroup.zmultiples (0 : ℂ) :=
      SetLike.mem_coe.1 (hpole ▸ hq ▸ AddSubgroup.mem_zmultiples q)
    simp only [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at h
    exact hq0 h
  obtain ⟨k, c, lam, σ, a, f, hk, hc, hlam, hf, ha, hgauge⟩ :=
    exists_gauge_of_trichotomy hp hpole hR hrR htri
  have hsol := isSolutionOn_contractCLM isOpen_univ isPreconnected_univ (mem_univ 0) hr hnd
  have hreg := fun z => (eventually_isRegularAt (r := r) z).2 hr.1
  set K : ℂ → g →ₗ[ℂ] g := fun w => killingContract ℂ g (r w) with hKdef
  obtain ⟨φ, hφ, hφ0, hφd⟩ := exists_expAdjoint_path a
  have hadd : ∀ u v x, φ (u + v) x = φ u (φ v x) := fun u v x => by
    have h : ∀ w y, φ w y = expAdjoint a w y := fun w y => LinearMap.congr_fun (hφ w) y
    rw [h, h, h]
    exact (hasDerivAt_expAdjoint a x 0 u).2.2 v
  have hmon : ∀ z, ∀ᶠ w in 𝓝[≠] z, ∀ η, K (w + p) η = A₁ (K w η) := fun z => by
    filter_upwards [eventually_nhdsNE_of_codiscrete hAp z] with w hw η
    rw [hKdef]
    simp only [hw, killingContract_rTensor]
    rfl
  have hKφ : ∀ w, IsRegularAt r w → ∀ v x, K w (φ v x) = φ v (K w x) := fun w hw =>
    killingContract_comm_expAdjoint hφ (ha w hw)
  obtain ⟨hAφ, hKA⟩ := monodromy_commute hr hnd hmon ha hφ
  -- periods of the rational map of the exponential
  have hgaugeK : ∀ z, ∀ᶠ u in 𝓝[≠] z, ∀ η,
      killingContract ℂ g (f (exp (k * u))) η = c • σ (φ u (K (lam * u) (σ.symm η))) := fun z => by
    filter_upwards [hgauge z] with u hu η
    rw [hu, map_smul, LinearMap.smul_apply, killingContract_map_lieEquiv, ← hφ,
      killingContract_rTensor]
    rfl
  have hshift : ∀ c z : ℂ, Tendsto (fun w => w + c) (𝓝[≠] z) (𝓝[≠] (z + c)) := fun c z => by
    simpa using tendsto_affine_nhdsNE one_ne_zero c z
  have hscale : ∀ {d : ℂ}, d ≠ 0 → ∀ z, Tendsto (fun w => d * w) (𝓝[≠] z) (𝓝[≠] (d * z)) :=
    fun hd z => by simpa using tendsto_affine_nhdsNE hd 0 z
  have hper : ∀ ε, exp (k * ε) = 1 → ∀ z, ∀ᶠ w in 𝓝[≠] z, ∀ η,
      K (w + lam * ε) η = φ (-ε) (K w η) := fun ε hε z => by
    filter_upwards [(hscale (inv_ne_zero hlam) z).eventually (hgaugeK _),
      ((hshift ε (lam⁻¹ * z)).comp (hscale (inv_ne_zero hlam) z)).eventually (hgaugeK _)]
      with w h1 h2 η
    have h := (h2 (σ η)).symm.trans
      ((congrArg (fun e => killingContract ℂ g (f e) (σ η))
        (show exp (k * (lam⁻¹ * w + ε)) = exp (k * (lam⁻¹ * w)) by
          rw [mul_add, exp_add, hε, mul_one])).trans (h1 (σ η)))
    simp only [Function.comp_apply, LieEquiv.symm_apply_apply, mul_add,
      mul_inv_cancel_left₀ hlam] at h
    have h' := σ.injective (smul_right_injective g hc h)
    have h'' := congrArg (φ (-(lam⁻¹ * w + ε))) h'
    rw [← hadd, ← hadd, neg_add_cancel, hφ0, neg_add, neg_add_cancel_comm, ] at h''
    exact h''
  set T : ℂ := 2 * Real.pi * I / k with hTdef
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hkT : k * T = 2 * Real.pi * I := by rw [hTdef, mul_div_cancel₀ _ hk]
  have hT : exp (k * T) = 1 := by rw [hkT, exp_two_pi_mul_I]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m • p = lam * T := by
    refine AddSubgroup.mem_zmultiples_iff.1 (SetLike.mem_coe.1 (hpole ▸ ?_))
    rw [← zero_add (lam * T)]
    refine add_mem_poleSet (LinearMap.rTensor g (φ (-T) : g →ₗ[ℂ] g))
      (LinearEquiv.rTensor g (φ (-T)).toLinearEquiv).injective ?_
      (hpole ▸ zero_mem (AddSubgroup.zmultiples p))
    filter_upwards [hper T hT 0] with w hw
    refine killingContract_injective (K := ℂ) (LinearMap.ext fun η => ?_)
    rw [killingContract_rTensor]
    exact hw η
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hm
    exact mul_ne_zero hlam (div_ne_zero h2pi hk) hm.symm
  set N : ℕ := m.natAbs with hN
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.2 hm0
  obtain ⟨e, he, hme⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ m = e * N := by
    rcases Int.natAbs_eq m with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul]; exact h⟩
  set p' := p / lam with hp'
  set ν := p' / (2 * Real.pi * I) with hν
  set μ := lam * ν with hμdef
  have hp'0 : p' ≠ 0 := div_ne_zero hp hlam
  have hν0 : ν ≠ 0 := div_ne_zero hp'0 h2pi
  have hμ0 : μ ≠ 0 := mul_ne_zero hlam hν0
  have hντ : ν * (2 * Real.pi * I) = p' := div_mul_cancel₀ _ h2pi
  have hμτ : μ * (2 * Real.pi * I) = p := by
    rw [hμdef, mul_assoc, hντ, hp', mul_div_cancel₀ _ hlam]
  have hTp : T = e * N * p' := by
    rw [hp', mul_div_assoc', eq_div_iff hlam, mul_comm T, ← hm, zsmul_eq_mul, hme]
    push_cast
    ring
  have hkν : k * ν = e / N := by
    have hee : (e : ℂ) * e = 1 := by rcases he with rfl | rfl <;> norm_num
    rw [eq_div_iff (Nat.cast_ne_zero.2 hN0), hν]
    field_simp
    have h := hkT
    rw [hTp] at h
    linear_combination (norm := ring_nf) (e : ℂ) * h - k * p' * N * hee
  -- the monodromy becomes an automorphism of finite order
  have hpow : ∀ (j : ℕ) z, ∀ᶠ w in 𝓝[≠] z, ∀ η,
      K (w + j * p) η = ((A₁ : g →ₗ[ℂ] g) ^ j) (K w η) := fun j => by
    induction j with
    | zero => exact fun z => Eventually.of_forall fun w η => by simp
    | succ j ih =>
      intro z
      filter_upwards [ih z, (hshift (j * p) z).eventually (hmon _)] with w h1 h2 η
      rw [show w + ((j + 1 : ℕ) : ℂ) * p = w + j * p + p by push_cast; ring, h2, h1, pow_succ',
        Module.End.mul_apply]
      rfl
  have hAN : ∀ x, φ (N * p') (((A₁ : g →ₗ[ℂ] g) ^ N) x) = x := by
    have hε : exp (k * (N * p')) = 1 := by
      rw [exp_eq_one_iff]
      refine ⟨e, ?_⟩
      have hee : (e : ℂ) * e = 1 := by rcases he with rfl | rfl <;> norm_num
      rw [← hkT, hTp]
      linear_combination -(k * N * p') * hee
    obtain ⟨w, ⟨hb, hw⟩, hw'⟩ := ((hsol.nondegenerate.and (hpow N 0)).and (hper _ hε 0)).exists
    intro x
    obtain ⟨y, rfl⟩ := hb.2 x
    change φ _ (((A₁ : g →ₗ[ℂ] g) ^ N) (K w y)) = K w y
    rw [← hw, show (N : ℂ) * p = lam * (N * p') by rw [hp']; field_simp, hw', ← hadd,
      add_neg_cancel, hφ0]
  set B : g ≃ₗ⁅ℂ⁆ g := σ.symm.trans (A₁.trans ((φ p').trans σ))
  have hB : ∀ x, B x = σ (φ p' (A₁ (σ.symm x))) := fun x => rfl
  have hBpow : ∀ (j : ℕ) x, ((B : g →ₗ[ℂ] g) ^ j) x =
      σ (φ (j * p') (((A₁ : g →ₗ[ℂ] g) ^ j) (σ.symm x))) := fun j => by
    induction j with
    | zero => exact fun x => by simp [hφ0]
    | succ j ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      change B _ = _
      rw [hB, LieEquiv.symm_apply_apply, ← hAφ, ← hadd,
        show p' + (j : ℂ) * p' = ((j + 1 : ℕ) : ℂ) * p' by push_cast; ring]
      rfl
  have hBN : (B : g →ₗ[ℂ] g) ^ N = 1 := LinearMap.ext fun x => by
    rw [hBpow, hAN, LieEquiv.apply_symm_apply, Module.End.one_apply]
  -- the operators in the new gauge
  obtain ⟨cR, H, hcR, hH, hH0, hRH⟩ := hsol.exists_residue
  set c₀ := μ / cR
  have hc₀ : c₀ ≠ 0 := div_ne_zero hμ0 hcR
  set t := gaugeTransform c₀ μ σ (fun u => φ (ν * u)) r with ht
  set G : ℂ → g →L[ℂ] g := fun u => contractCLM g (t u) with hGdef
  have hG : ∀ u η, G u η = c₀ • σ (φ (ν * u) (K (μ * u) (σ.symm η))) := fun u η =>
    killingContract_gaugeTransform c₀ μ σ _ r u η
  let toC : Module.End ℂ g →ₗ[ℂ] g →L[ℂ] g :=
    (LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] g) ≃ₗ[ℂ] (g →L[ℂ] g)).toLinearMap
  let W : ℂ → (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) := fun u =>
    (c₀ • ContinuousLinearMap.compL ℂ g g g (toC ((φ (ν * u)).trans σ : g →ₗ[ℂ] g))).comp
      ((ContinuousLinearMap.compL ℂ g g g).flip (toC (σ.symm : g →ₗ[ℂ] g)))
  have hW : Differentiable ℂ W := by
    have h : Differentiable ℂ fun u => toC ((φ (ν * u)).trans σ : g →ₗ[ℂ] g) :=
      differentiable_clm_path (fun u => (φ (ν * u)).trans σ) fun x ξ =>
        differentiable_comp_path (fun _ => σ) (fun u => φ (ν * u))
          (fun _ _ => differentiable_const _)
          (fun y η => (hφd y η).comp (differentiable_id.const_mul ν)) x ξ
    exact (((ContinuousLinearMap.compL ℂ g g g).differentiable.comp h).const_smul c₀).clm_comp
      (differentiable_const _)
  have hGW : ∀ u, G u = W u (contractCLM g (r (μ * u))) := fun u =>
    ContinuousLinearMap.ext fun η => (hG u η).trans rfl
  have hmer : ∀ z, MeromorphicAt G z := fun z => by
    refine MeromorphicAt.congr (meromorphicAt_clm_apply (hW.analyticAt z)
      (MeromorphicAt.comp_analyticAt (g := fun u => μ * u)
        (meromorphicOn_contractCLM hr.1 (μ * z) (mem_univ _))
        (analyticAt_const.mul analyticAt_id))) (Eventually.of_forall fun u => (hGW u).symm)
  have hres : ∃ H₁, AnalyticAt ℂ H₁ 0 ∧ H₁ 0 = ContinuousLinearMap.id ℂ g ∧
      ∀ᶠ y in 𝓝[≠] (0 : ℂ), G y = y⁻¹ • H₁ y := by
    refine ⟨fun u => μ⁻¹ • W u (H (μ * u)), AnalyticAt.fun_smul analyticAt_const ?_, ?_, ?_⟩
    · exact analyticAt_apply (hW.analyticAt 0)
        (hH.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero μ))
    · refine ContinuousLinearMap.ext fun η => ?_
      simp [W, toC, hH0, hφ0, smul_smul, c₀]
      rw [show μ⁻¹ * (cR * (μ / cR)) = 1 by field_simp, one_smul]
    · have h0 : Tendsto (fun u => μ * u) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) := by
        simpa using hscale hμ0 0
      filter_upwards [h0.eventually hRH] with u hu
      rw [hGW, hu, map_smul, smul_smul, mul_inv, mul_comm]
  have hoff : ∀ z, exp z ≠ 1 → 0 ≤ meromorphicOrderAt G z := fun z hz => by
    set Rn := toMeromorphicNFOn (fun w => contractCLM g (r w)) univ
    have hnf := meromorphicNFOn_toMeromorphicNFOn (fun w => contractCLM g (r w)) univ
      (mem_univ (μ * z))
    have hev := (meromorphicOn_contractCLM hr.1).toMeromorphicNFOn_eq_self_on_nhdsNE
      (mem_univ (μ * z))
    have han : AnalyticAt ℂ Rn (μ * z) := by
      by_contra h
      have := (mem_poleSet_iff_not_analyticAt hnf hev.symm).2 h
      rw [hpole, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at this
      obtain ⟨n, hn⟩ := this
      refine hz (exp_eq_one_iff.2 ⟨n, mul_left_cancel₀ hμ0 ?_⟩)
      rw [← hn, zsmul_eq_mul, ← hμτ]
      ring
    rw [meromorphicOrderAt_congr (f₂ := fun u => W u (Rn (μ * u)))]
    · exact (analyticAt_apply (hW.analyticAt z)
        (han.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl)).meromorphicOrderAt_nonneg
    filter_upwards [(hscale hμ0 z).eventually hev] with u hu
    rw [hGW, ← hu]
  have hquasi : ∀ z, ∀ᶠ s in 𝓝[≠] z, ∀ η, G (s + 2 * Real.pi * I) η = B (G s η) := fun z => by
    filter_upwards [(hscale hμ0 z).eventually (hmon _)] with u hu η
    rw [hG, hG, mul_add, mul_add, hντ, hμτ, hu, map_smul, hB, LieEquiv.symm_apply_apply,
      ← hAφ, ← hadd, add_comm p']
  have hcomm : ∀ z, ∀ᶠ s in 𝓝[≠] z, ∀ η, G s (B η) = B (G s η) := fun z => by
    filter_upwards [(hscale hμ0 z).eventually ((hreg _).and (hKA _))] with u ⟨hu, hu'⟩ η
    rw [hG, hG, hB, LieEquiv.symm_apply_apply, hKφ _ hu, hu', map_smul, hB,
      LieEquiv.symm_apply_apply, ← hAφ, ← hadd, ← hadd, add_comm]
  have hrat : ∀ ψ : (g →L[ℂ] g) →ₗ[ℂ] ℂ, ∃ q P : Polynomial ℂ, q ≠ 0 ∧ ∀ z, ∀ᶠ s in 𝓝[≠] z,
      q.eval (loopExp N e s) * ψ (G s) = P.eval (loopExp N e s) := by
    intro ψ
    obtain ⟨q, P, hq, hfq⟩ := hf
    refine ⟨q, P.sum fun i v => Polynomial.C (c₀ / c * ψ (contractCLM g v)) * Polynomial.X ^ i,
      hq, fun z => ?_⟩
    have hne : ∀ᶠ s in 𝓝[≠] z, q.eval (loopExp N e s) ≠ 0 := by
      have hd : HasDerivAt (loopExp N e) (loopExp N e z * (e / N)) z := by
        have h := ((hasDerivAt_id z).const_mul (e : ℂ)).div_const (N : ℂ) |>.cexp
        simpa [loopExp] using! h
      have hd0 : loopExp N e z * ((e : ℂ) / N) ≠ 0 := by
        refine mul_ne_zero (exp_ne_zero _) (div_ne_zero ?_ (Nat.cast_ne_zero.2 hN0))
        rcases he with rfl | rfl <;> norm_num
      have h := (eventually_all_finset q.roots.toFinset).2 fun x _ =>
        hd.eventually_ne hd0 (c := x)
      filter_upwards [h] with s hs h0
      exact hs _ (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq).2 h0)) rfl
    filter_upwards [(hscale hν0 z).eventually (hgaugeK _), hne] with s hs hs0
    have hexp : exp (k * (ν * s)) = loopExp N e s := by
      rw [← mul_assoc, hkν, loopExp]
      ring_nf
    have hGf : G s = (c₀ / c) • contractCLM g (f (loopExp N e s)) :=
      ContinuousLinearMap.ext fun η => by
        rw [hG, _root_.smul_apply, contractCLM_apply, ← hexp, hs, smul_smul,
          div_mul_cancel₀ _ hc, ← mul_assoc lam, ← hμdef]
    simp only [hGf, hfq _ hs0, map_smul, Polynomial.eval_finsetSum, Finsupp.sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  obtain ⟨F, hmem, ⟨D, hD⟩, hL⟩ :=
    exists_loopKernel_eq B hN0 hBN hmer hres hoff hquasi hcomm e he hrat
  set V : ℤ → Submodule ℂ g := fun n =>
    eigenspace (B : g →ₗ[ℂ] g) (exp (2 * Real.pi * I / N) ^ n) with hVdef
  have hV : IsPeriodicGrading (killingForm ℂ g) N V := isPeriodicGrading_eigenspace B hN0 hBN
  set r' : ℂ → g ⊗[ℂ] g := fun s => (contractCLM g).symm (toC (loopKernel N V F s)) with hr'
  have hr'K : ∀ s, contractCLM g (r' s) = toC (loopKernel N V F s) := fun s =>
    (contractCLM g).apply_symm_apply _
  have hLan : ∀ u, exp u ≠ 1 → AnalyticAt ℂ (fun s => toC (loopKernel N V F s)) u := fun u hu => by
    simp only [← hr'K]
    refine analyticAt_contractCLM_iff.2 fun ψ => ?_
    exact (analyticAt_loopKernel (fun n x _ => hD n x)
      (ψ ∘ₗ (contractCLM g).symm.toLinearMap ∘ₗ toC) u).2 hu
  -- the equations at generic points pass to all points
  have hgood : ∀ z, ∀ᶠ s in 𝓝[≠] z, IsRegularAt r (μ * s) ∧ IsRegularAt r (μ * -s) ∧
      toC (loopKernel N V F s) = G s ∧ toC (loopKernel N V F (-s)) = G (-s) := fun z => by
    have hn : Tendsto (fun s : ℂ => -s) (𝓝[≠] z) (𝓝[≠] (-z)) := by
      simpa using tendsto_affine_nhdsNE (neg_ne_zero.2 one_ne_zero) 0 z
    filter_upwards [(hscale hμ0 z).eventually (hreg _),
      hn.eventually ((hscale hμ0 _).eventually (hreg _)), hL z, hn.eventually (hL _)]
      with s h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hunitK : ∀ w, IsRegularAt r w → IsRegularAt r (-w) →
      killingAdjoint (contractCLM g (r (-w))) = -contractCLM g (r w) := fun w hw hw' =>
    hsol.killingAdjoint_neg (mem_univ w) (mem_univ _) (analyticAt_contractCLM_iff.2 hw)
      (analyticAt_contractCLM_iff.2 hw')
  have hunit : ∀ u : ℂ, u.re < 0 → ∀ η θ, killingForm ℂ g (loopKernel N V F u η) θ +
      killingForm ℂ g η (loopKernel N V F (-u) θ) = 0 := by
    intro u hu η θ
    have hL1 := analyticAt_apply (hLan u (exp_ne_one_of_re_neg hu)) (analyticAt_const (v := η))
    have hL2 : AnalyticAt ℂ (fun s => toC (loopKernel N V F (-s)) θ) u :=
      analyticAt_apply ((hLan (-u) (by rw [exp_neg, ne_eq, inv_eq_one]
                                       exact exp_ne_one_of_re_neg hu)).comp_of_eq
        analyticAt_id.neg rfl) analyticAt_const
    have hcont := (((LinearMap.toContinuousLinearMap ((killingForm ℂ g).flip θ)).analyticAt _).comp
      hL1).add (((LinearMap.toContinuousLinearMap (killingForm ℂ g η)).analyticAt _).comp hL2)
    refine (eq_zero_and_deriv_eq_zero hcont ?_).1
    filter_upwards [hgood u] with s ⟨h1, h2, h3, h4⟩
    simp only [Pi.add_apply, Function.comp_apply, LinearMap.coe_toContinuousLinearMap', h3, h4,
      LinearMap.BilinForm.flip_apply]
    rw [hG, hG, mul_neg, mul_neg]
    have h := killingForm_killingAdjoint_left (contractCLM g (r (-(μ * s))))
      (σ.symm η) (φ (-(ν * s)) (σ.symm θ))
    rw [hunitK _ h1 (by simpa using h2), neg_apply, map_neg, LinearMap.neg_apply,
      contractCLM_apply, contractCLM_apply, hKφ _ (by simpa using h2)] at h
    conv_lhs =>
      rw [map_smul, map_smul, LinearMap.smul_apply, ← σ.apply_symm_apply θ,
        killingForm_of_equiv_apply, LieEquiv.symm_apply_apply, ← σ.apply_symm_apply η,
        killingForm_of_equiv_apply, LieEquiv.symm_apply_apply]
    have h' := killingForm_of_equiv_apply (φ (ν * s)) (K (μ * s) (σ.symm η))
      (φ (-(ν * s)) (σ.symm θ))
    rw [← hadd, add_neg_cancel, hφ0] at h'
    rw [h', ← h, smul_neg, add_neg_cancel]
  have heq : ∀ x y : ℂ, x.re < 0 → y.re < 0 → LoopEquation (loopKernel N V F) x y := by
    have hstep : ∀ x y, (IsRegularAt r (μ * x) ∧ IsRegularAt r (μ * -x) ∧
          toC (loopKernel N V F x) = G x ∧ toC (loopKernel N V F (-x)) = G (-x)) →
        (IsRegularAt r (μ * y) ∧ IsRegularAt r (μ * -y) ∧
          toC (loopKernel N V F y) = G y ∧ toC (loopKernel N V F (-y)) = G (-y)) →
        (IsRegularAt r (μ * (x + y)) ∧ IsRegularAt r (μ * -(x + y)) ∧
          toC (loopKernel N V F (x + y)) = G (x + y) ∧
          toC (loopKernel N V F (-(x + y))) = G (-(x + y))) →
        LoopEquation (loopKernel N V F) x y := by
      rintro x y ⟨hx, hx', hxL, -⟩ ⟨hy, hy', hyL, hyL'⟩ ⟨hxy, -, hxyL, -⟩ η ζ
      have hKeq : LoopEquation K (μ * x) (μ * y) := fun η ζ => by
        have h := hsol.equation (μ * x) (μ * y) (mem_univ _) (mem_univ _) (mem_univ _)
          (analyticAt_contractCLM_iff.2 hx) (analyticAt_contractCLM_iff.2 hy)
          (analyticAt_contractCLM_iff.2 (by rwa [← mul_add])) η ζ
        have hn := hunitK (-(μ * y)) (by rwa [← mul_neg]) (by simpa using hy)
        rw [neg_neg] at hn
        rw [hn, neg_apply, neg_lie, map_neg, ← sub_eq_add_neg] at h
        exact h
      have h := loopEquation_gaugeTransform c₀ μ σ (φ := fun u => φ (ν * u))
        (fun u v x => by rw [mul_add, hadd]) (fun x => by rw [mul_zero, hφ0]) (r := r)
        (fun z hz v w => hKφ z (by
          rcases hz with rfl | rfl | rfl
          exacts [hxy, hy', hy]) _ _) hKeq η ζ
      have hval : ∀ {s}, toC (loopKernel N V F s) = G s → ∀ v,
          killingContract ℂ g (t s) v = loopKernel N V F s v := fun hs v =>
        (congrArg (fun S : g →L[ℂ] g => S v) hs).symm
      simp only [← ht, hval hxL, hval hxyL, hval hyL, hval hyL'] at h
      exact h
    set Φ : ℂ → ℂ → g → g → g := fun x y η ζ =>
      adCLM (toC (loopKernel N V F x) η) (toC (loopKernel N V F (x + y)) ζ) +
        toC (loopKernel N V F x) (adCLM (toC (loopKernel N V F y) ζ) η) -
        toC (loopKernel N V F (x + y)) (adCLM (toC (loopKernel N V F (-y)) η) ζ) with hΦ
    have hΦ' : ∀ {x y}, LoopEquation (loopKernel N V F) x y ↔ ∀ η ζ, Φ x y η ζ = 0 := Iff.rfl
    intro x y hx hy
    have hxy : (x + y).re < 0 := by simp only [add_re]; linarith
    have hx1 := hLan x (exp_ne_one_of_re_neg hx)
    have hy1 := hLan y (exp_ne_one_of_re_neg hy)
    have hy2 := hLan (-y) (by rw [exp_neg, ne_eq, inv_eq_one]; exact exp_ne_one_of_re_neg hy)
    have hxy1 := hLan (x + y) (exp_ne_one_of_re_neg hxy)
    refine hΦ'.2 fun η ζ => (eq_zero_and_deriv_eq_zero (Z := fun v => Φ x v η ζ) ?_ ?_).1
    · have a3 : AnalyticAt ℂ (fun v => toC (loopKernel N V F (x + v))) y :=
        hxy1.comp_of_eq (analyticAt_const.add analyticAt_id) rfl
      have a4 : AnalyticAt ℂ (fun v => toC (loopKernel N V F (-v))) y :=
        hy2.comp_of_eq analyticAt_id.neg rfl
      exact ((analyticAt_lie analyticAt_const (analyticAt_apply a3 analyticAt_const)).add
        (analyticAt_apply analyticAt_const
          (analyticAt_lie (analyticAt_apply hy1 analyticAt_const) analyticAt_const))).sub
        (analyticAt_apply a3
          (analyticAt_lie (analyticAt_apply a4 analyticAt_const) analyticAt_const))
    filter_upwards [hgood y, eventually_nhdsWithin_of_eventually_nhds
      ((continuous_re.tendsto y).eventually (gt_mem_nhds hy))] with v hv hvre
    have hxv : (x + v).re < 0 := by simp only [add_re]; linarith
    refine (eq_zero_and_deriv_eq_zero (Z := fun u => Φ u v η ζ) ?_ ?_).1
    · have a1 : AnalyticAt ℂ (fun u => toC (loopKernel N V F (u + v))) x :=
        (hLan (x + v) (exp_ne_one_of_re_neg hxv)).comp_of_eq
          (analyticAt_id.add analyticAt_const) rfl
      exact ((analyticAt_lie (analyticAt_apply hx1 analyticAt_const)
        (analyticAt_apply a1 analyticAt_const)).add
        (analyticAt_apply hx1 analyticAt_const)).sub (analyticAt_apply a1 analyticAt_const)
    filter_upwards [hgood x, (hshift v x).eventually (hgood _)] with u hu huv
    exact hΦ'.1 (hstep u v hu hv huv) η ζ
  refine ⟨N, F, B, σ, fun u => φ (u * p'), r',
    isLoopCayley_of_loopKernel hV (IsKilling.killingForm_nondegenerate ℂ g)
      hmem ⟨D, fun n x _ => hD n x⟩ heq hunit, hBN, fun x => by simp only [zero_mul, hφ0],
    differentiable_comp_affine φ hφd p', fun x => by simp only [hB, σ.symm_apply_apply, one_mul],
    fun s => ?_, ?_⟩
  · rw [tensorOperator_comm_eq_killingContract]
    exact congrArg (fun S : g →L[ℂ] g => (S : g →ₗ[ℂ] g)) (hr'K s)
  refine IsGaugeStep.isHolomorphicallyEquivalent
    ⟨.mk0 c₀ hc₀, .mk0 μ hμ0, σ, ν • a, fun u hu => by rw [smul_lie, ha u hu, smul_zero], ?_⟩
  refine mem_codiscrete.2 fun z => ?_
  rw [disjoint_principal_right, compl_compl]
  filter_upwards [hL z] with s hs
  refine (contractCLM g).injective ?_
  rw [hr'K, show toC (loopKernel N V F s) = G s from hs, hGdef]
  simp only [ht, gaugeTransform, expAdjoint_smul, LinearMap.rTensor, ← hφ]
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  rfl

/-- A trigonometric solution with monodromy on an entire path from the identity is, up to
holomorphic equivalence, the tensor of a family with the loop equations on the eigenspaces of an
automorphism of finite order on such a path. The last hypothesis is the trichotomy for the
solution. -/
theorem exists_isLoopCayley_of_trigonometric {r : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ)
    (htrig : IsTrigonometric r) {p : ℂ} {A : ℂ → g ≃ₗ⁅ℂ⁆ g}
    (hpole : poleSet r = AddSubgroup.zmultiples p) (hA0 : ∀ x, A 0 x = x)
    (hAd : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (A u x))
    (hAp : (fun u => r (u + p)) =ᶠ[codiscrete ℂ]
      fun u => LinearMap.rTensor g (A 1 : g →ₗ[ℂ] g) (r u))
    {R : ℂ → g ⊗[ℂ] g} (hR : IsMeromorphicMapOn R univ) (hrR : r =ᶠ[codiscrete ℂ] R)
    (htri : (∃ (ω₁ ω₂ : ℂ) (A₁ A₂ : g ≃ₗ⁅ℂ⁆ g), LinearIndependent ℝ ![ω₁, ω₂] ∧
        (fun u => R (u + ω₁)) =ᶠ[codiscrete ℂ]
          (fun u => LinearMap.rTensor g (A₁ : g →ₗ[ℂ] g) (R u)) ∧
        (fun u => R (u + ω₂)) =ᶠ[codiscrete ℂ]
          (fun u => LinearMap.rTensor g (A₂ : g →ₗ[ℂ] g) (R u))) ∨
      (∃ (k : ℂ) (f : ℂ → g ⊗[ℂ] g), k ≠ 0 ∧ IsRationalMap f ∧
        IsGaugeStep R fun u => f (exp (k * u))) ∨
      ∃ f : ℂ → g ⊗[ℂ] g, IsRationalMap f ∧ IsGaugeStep R f) :
    ∃ (N : ℕ) (V : ℤ → Submodule ℂ g) (F : ℤ → Module.End ℂ g) (A' : ℂ → g ≃ₗ⁅ℂ⁆ g)
      (r' : ℂ → g ⊗[ℂ] g), IsLoopCayley (killingForm ℂ g) N V F ∧ (∀ x, A' 0 x = x) ∧
      (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (A' u x)) ∧
      (A' 1 : g →ₗ[ℂ] g) ^ N = 1 ∧ (∀ x, A' 1 x = x ↔ x ∈ V 0) ∧
      (∀ s, LinearMap.BilinForm.tensorOperator (killingForm ℂ g)
        (TensorProduct.comm ℂ g g (r' s)) = loopKernel N V F s) ∧
      IsHolomorphicallyEquivalent r r' := by
  obtain ⟨N, F, B, σ, φ, r', hF, hBN, hφ0, hφd, hB, hr', he⟩ :=
    exists_isLoopCayley_of_monodromy hr hnd htrig hpole hAp hR hrR htri
  have hB' : σ.symm.trans ((A 1).trans ((φ 1).trans σ)) = B := LieEquiv.ext fun x => by
    simpa using (hB (σ.symm x)).symm
  refine ⟨N, _, F, fun s => σ.symm.trans ((A s).trans ((φ s).trans σ)), r', hF,
    fun x => by simp [hA0, hφ0], fun x ξ => ?_, by simp only [hB', hBN], fun x => ?_, hr', he⟩
  · exact differentiable_comp_path (fun _ => σ) (fun u => (A u).trans (φ u))
      (fun _ _ => differentiable_const _)
      (fun y η => differentiable_comp_path φ A hφd hAd y η) (σ.symm x) ξ
  · simp only [hB', zpow_zero, mem_eigenspace_iff, one_smul]
    rfl

end BelavinDrinfeld

end LieAlgebra
