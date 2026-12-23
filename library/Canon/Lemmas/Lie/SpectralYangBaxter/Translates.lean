/-
The translates of the numerator of a solution with a cyclic group of poles.
-/
import Canon.Lemmas.Lie.SpectralYangBaxter.MixedInvariant
import Canon.Lemmas.Lie.SpectralYangBaxter.NormalForm

/-!
# The translates of the numerator

Let the poles of `G` be the zeros of a degenerate sine `h`, and let `H` be the entire map `h G`.
Differentiating the Killing product of translates shows that `h (x + v) H (v - x)`, and so also
`exp (k (x + v)) H (v - x)`, is a sum of products of maps of `x` and of `v`.  Hence the translates
of `H` span a finite-dimensional space.

## Main results

* `LieAlgebra.IsSolutionOn.exists_numerator`: the entire numerator.
* `LieAlgebra.IsSolutionOn.finiteDimensional_translates`: few translates.
* `LieAlgebra.IsSolutionOn.exists_normalForm_of_cyclic`: the normal form for cyclic poles.
-/

noncomputable section

open Module Filter Topology Set

/-- The exponential in terms of the degenerate sine and cosine. -/
theorem degenerateCosine_add_mul_degenerateSine (k u : ℂ) :
    degenerateCosine k u + k * degenerateSine k u = Complex.exp (k * u) := by
  by_cases hk : k = 0
  · simp [degenerateCosine, hk]
  · rw [degenerateCosine, degenerateSine, if_neg hk, mul_div_cancel₀ _ hk, Complex.cosh_add_sinh]

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

namespace IsSolutionOn

variable {G H : ℂ → g →L[ℂ] g} {k : ℂ}

/-- The numerator `h G` extends to an entire map. -/
theorem exists_numerator (h : IsSolutionOn G univ) (hN : MeromorphicNFOn G univ)
    (hk : HasDegenerateSine G k) :
    ∃ H : ℂ → g →L[ℂ] g, Differentiable ℂ H ∧
      ∀ u, degenerateSine k u ≠ 0 → H u = degenerateSine k u • G u := by
  obtain ⟨c, F, -, hF, -, hR⟩ := h.exists_residue
  obtain ⟨ρ, hρ, -, hsρ⟩ := exists_degenerateSine_eq_mul k
  have hreg : ∀ p, degenerateSine k p ≠ 0 →
      AnalyticAt ℂ (fun u => degenerateSine k u • G u) p := fun p hp =>
    ((differentiable_degenerateSine k).analyticAt p).smul ((hk.analyticAt_iff p).2 hp)
  have hremov : ∀ p, ∃ H : ℂ → g →L[ℂ] g, AnalyticAt ℂ H p ∧
      (fun u => degenerateSine k u • G u) =ᶠ[𝓝[≠] p] H := by
    intro p
    by_cases hp : degenerateSine k p = 0
    · obtain ⟨A, hA⟩ := mem_quasiPeriods.1
        ((h.mem_quasiPeriods_iff hN).2 fun hA => (hk.analyticAt_iff p).1 hA hp)
      let Λ : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) :=
        ContinuousLinearMap.compL ℂ g g g (LinearMap.toContinuousLinearMap (A : g →ₗ[ℂ] g))
      refine ⟨fun u => (degenerateCosine k p * ρ (u - p)) • Λ (F (u - p)), ?_, ?_⟩
      · exact (analyticAt_const.mul
          (hρ.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self p))).smul
          ((Λ.analyticAt _).comp (hF.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self p)))
      have ht : Tendsto (fun u => u - p) (𝓝[≠] p) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_sub_right p).tendsto' p 0 (sub_self p)).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_ne_zero.2 hu
      filter_upwards [ht.eventually hR, self_mem_nhdsWithin] with u hu hup
      have hne : u - p ≠ 0 := sub_ne_zero.2 hup
      have hG : G u = Λ (G (u - p)) := ContinuousLinearMap.ext fun η => by
        conv_lhs => rw [← sub_add_cancel u p, hA]
        rfl
      conv_lhs => rw [hG, hu, ← sub_add_cancel u p, degenerateSine_add, hp, mul_zero, add_zero,
        hsρ, sub_add_cancel, map_smul, smul_smul]
      congr 1
      field_simp
    · exact ⟨_, hreg p hp, EventuallyEq.rfl⟩
  obtain ⟨H, hH, -, hHeq⟩ := exists_differentiable_extension hremov
  exact ⟨H, hH, fun u hu => hHeq u (hreg u hu).continuousAt⟩

variable (h : IsSolutionOn G univ) (hN : MeromorphicNFOn G univ) (hk : HasDegenerateSine G k)
  (hH : Differentiable ℂ H)
  (hHG : ∀ u, degenerateSine k u ≠ 0 → H u = degenerateSine k u • G u)
include h hN hk hH hHG

/-- The differentiated Killing product of translates, cleared of the poles. -/
theorem killingForm_numerator_translate {c : ℂ} {F : ℂ → g →L[ℂ] g} (hF : AnalyticAt ℂ F 0)
    (hF0 : F 0 = c • ContinuousLinearMap.id ℂ g)
    (hR : ∀ᶠ t in 𝓝[≠] (0 : ℂ), G t = t⁻¹ • F t) (η ζ : g) (x y : ℂ) :
    -c * degenerateSine k (2 * x + y) * killingCLM η (H y ζ) =
      killingCLM ((degenerateSine k x • deriv H x - degenerateCosine k x • H x) η)
          ((degenerateSine k (x + y) • H (x + y)) ζ) +
        killingCLM ((degenerateSine k x • H x) η)
          ((degenerateSine k (x + y) • deriv H (x + y) -
            degenerateCosine k (x + y) • H (x + y)) ζ) := by
  set σ := degenerateSine k with hσ
  set γ := degenerateCosine k with hγ
  have hσc : Continuous σ := (differentiable_degenerateSine k).continuous
  have hγc : Continuous γ := (differentiable_degenerateCosine k).continuous
  have hHc := hH.continuous
  have hH'c : Continuous (deriv H) := (hH.contDiff (n := 1)).continuous_deriv le_rfl
  set Z : ℂ → ℂ → ℂ := fun x y => -c * σ (2 * x + y) * killingCLM η (H y ζ) -
    (killingCLM ((σ x • deriv H x - γ x • H x) η) ((σ (x + y) • H (x + y)) ζ) +
      killingCLM ((σ x • H x) η) ((σ (x + y) • deriv H (x + y) - γ (x + y) • H (x + y)) ζ))
    with hZ
  suffices ∀ y, σ y ≠ 0 → ∀ x, Z x y = 0 from sub_eq_zero.1 <|
    h.eq_zero_of_eq_zero_off_poles hk.analyticAt_iff (Z := fun y => Z x y) (by
      rw [hZ]; fun_prop) 0 (fun v hv _ => this v hv x) y
  intro y hy
  refine h.eq_zero_of_eq_zero_off_poles hk.analyticAt_iff (Z := fun x => Z x y)
    (by rw [hZ]; fun_prop) y fun x hx hxy => ?_
  have hax : AnalyticAt ℂ G x := (hk.analyticAt_iff x).2 hx
  have haxy : AnalyticAt ℂ G (x + y) := (hk.analyticAt_iff _).2 hxy
  obtain ⟨C, hC⟩ := h.exists_killingForm_translate_eq hN hk hF hF0 hR
    ((hk.analyticAt_iff y).2 hy) η ζ
  have hG' : ∀ u, σ u ≠ 0 → σ u • deriv H u - γ u • H u = (σ u * σ u) • deriv G u := fun u hu => by
    have hev : H =ᶠ[𝓝 u] fun v => σ v • G v :=
      (hσc.continuousAt.eventually_ne hu).mono fun v hv => hHG v hv
    have hd : HasDerivAt (fun v => σ v • G v) _ u := (hasDerivAt_degenerateSine k u).smul
      ((hk.analyticAt_iff u).2 hu).differentiableAt.hasDerivAt
    rw [hev.deriv_eq, hd.deriv, hHG u hu]
    module
  have hGd : ∀ (v : g) (u : ℂ), AnalyticAt ℂ G u →
      HasDerivAt (fun z => G z v) (deriv G u v) u := fun v u hu => by
    simpa using hu.differentiableAt.hasDerivAt.clm_apply (hasDerivAt_const u v)
  have hLd : ∀ u, σ u ≠ 0 → HasDerivAt (fun z => γ z / σ z) (-(σ u * σ u)⁻¹) u := fun u hu => by
    refine ((hasDerivAt_degenerateCosine k u).div (hasDerivAt_degenerateSine k u) hu).congr_deriv ?_
    have := degenerateCosine_sq k u
    rw [← hσ, ← hγ] at this ⊢
    field_simp
    linear_combination -this
  have hl : HasDerivAt (fun z => killingCLM (G z η) (G (z + y) ζ)) _ x :=
    (killingCLM.hasFDerivAt.comp_hasDerivAt x (hGd η x hax)).clm_apply
      ((hGd ζ (x + y) haxy).comp_add_const x y)
  have hr : HasDerivAt (fun z => C + c * (γ z / σ z - γ (z + y) / σ (z + y)) *
      killingForm ℂ g η (G y ζ)) _ x :=
    (((((hLd x hx).sub ((hLd (x + y) hxy).comp_add_const x y)).const_mul c).mul_const
      (killingForm ℂ g η (G y ζ))).const_add C)
  have hev : (fun z => killingCLM (G z η) (G (z + y) ζ)) =ᶠ[𝓝 x]
      fun z => C + c * (γ z / σ z - γ (z + y) / σ (z + y)) * killingForm ℂ g η (G y ζ) := by
    filter_upwards [hax.eventually_analyticAt,
      ((continuous_add_const y).tendsto x).eventually haxy.eventually_analyticAt] with z hz hzy
    rw [killingCLM_apply]
    exact hC z hz hzy
  have hD := hl.unique (hr.congr_of_eventuallyEq hev)
  have hS := degenerateSine_sub_mul_add k x (x + y)
  rw [show x - (x + y) = -y by ring, degenerateSine_neg, show x + (x + y) = 2 * x + y by ring,
    ← hσ] at hS
  have hx' : σ x ≠ 0 := hx
  have hxy' : σ (x + y) ≠ 0 := hxy
  simp only [hZ]
  rw [hG' x hx, hG' (x + y) hxy]
  simp only [hHG _ hxy, hHG _ hx, hHG y hy, smul_smul, _root_.smul_apply, map_smul, smul_eq_mul]
  simp only [Function.comp_apply, killingCLM_apply] at hD
  simp only [killingCLM_apply]
  linear_combination (norm := skip) (-(σ x * σ x * (σ (x + y) * σ (x + y)))) * hD +
    c * killingForm ℂ g η (G y ζ) * hS
  field_simp
  ring

/-- **Few translates**: the translates of the numerator span a finite-dimensional space. -/
theorem finiteDimensional_translates :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun b u => H (u + b))) := by
  obtain ⟨c, F, hc, hF, hF0, hR⟩ := h.exists_residue
  set σ := degenerateSine k with hσ
  set γ := degenerateCosine k with hγ
  have hH' : Differentiable ℂ (deriv H) := (hH.contDiff (n := 2)).differentiable_deriv_two
  have hσd : Differentiable ℂ σ := differentiable_degenerateSine k
  have hγd : Differentiable ℂ γ := differentiable_degenerateCosine k
  set p : ℂ → g →L[ℂ] g := fun u => σ u • H u with hp
  set q : ℂ → g →L[ℂ] g := fun u => σ u • deriv H u - γ u • H u with hq
  have hpd : Differentiable ℂ p := hσd.smul hH
  have hqd : Differentiable ℂ q := (hσd.smul hH').sub (hγd.smul hH)
  set Λ : ((g →L[ℂ] g) × (g →L[ℂ] g) × (g →L[ℂ] g) × (g →L[ℂ] g)) →ₗ[ℂ] (ℂ → g →L[ℂ] g) :=
    { toFun := fun M u => Complex.exp (-(k * u)) •
        (M.1.comp (p u) + M.2.1.comp (q u) + M.2.2.1.comp (deriv p u) + M.2.2.2.comp (deriv q u))
      map_add' := fun M N => by
        funext u
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ContinuousLinearMap.add_comp]
        module
      map_smul' := fun a M => by
        funext u
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
          ContinuousLinearMap.smul_comp]
        module } with hΛ
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range Λ) (Submodule.span_le.2 ?_)
  rintro _ ⟨b, rfl⟩
  set A := killingAdjoint (g := g)
  refine ⟨(-c)⁻¹ • Complex.exp (k * b) •
    (k • A (q (-b)) + (2 : ℂ)⁻¹ • A (deriv q (-b)), k • A (p (-b)) + (2 : ℂ)⁻¹ • A (deriv p (-b)),
      (2 : ℂ)⁻¹ • A (q (-b)), (2 : ℂ)⁻¹ • A (p (-b))), funext fun u => ?_⟩
  refine ContinuousLinearMap.ext fun ζ => killingForm_ext fun η => ?_
  rw [LieModule.traceForm_comm, LieModule.traceForm_comm ℂ g g (H (u + b) ζ)]
  have hE := fun x => h.killingForm_numerator_translate hN hk hH hHG hF hF0 hR η ζ x (u + b)
  have hap : ∀ (f : ℂ → g →L[ℂ] g) (v : g), Differentiable ℂ f → ∀ z,
      HasDerivAt (fun z => f z v) (deriv f z v) z := fun f v hf z => by
    simpa using (hf z).hasDerivAt.clm_apply (hasDerivAt_const z v)
  have hprod : ∀ (f₁ f₂ : ℂ → g →L[ℂ] g), Differentiable ℂ f₁ → Differentiable ℂ f₂ →
      HasDerivAt (fun x => killingCLM (f₁ x η) (f₂ (x + (u + b)) ζ))
        (killingCLM (deriv f₁ (-b) η) (f₂ u ζ) + killingCLM (f₁ (-b) η) (deriv f₂ u ζ)) (-b) := by
    intro f₁ f₂ hf₁ hf₂
    have hu : -b + (u + b) = u := by ring
    have := (killingCLM.hasFDerivAt.comp_hasDerivAt (-b) (hap f₁ η hf₁ (-b))).clm_apply
      ((hap f₂ ζ hf₂ (-b + (u + b))).comp_add_const (-b) (u + b))
    simpa [hu] using this
  have hl : HasDerivAt (fun x => -c * σ (2 * x + (u + b)) * killingCLM η (H (u + b) ζ))
      (-c * (γ (2 * -b + (u + b)) * 2) * killingCLM η (H (u + b) ζ)) (-b) := by
    refine ((((hasDerivAt_degenerateSine k _).comp (-b) (?_ : HasDerivAt
      (fun x => 2 * x + (u + b)) 2 (-b))).const_mul (-c)).mul_const _)
    simpa using ((hasDerivAt_id' (-b)).const_mul (2 : ℂ)).add_const (u + b)
  have hD := hl.unique (((hprod q p hqd hpd).add (hprod p q hpd hqd)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => hE x))
  have h0 := hE (-b)
  have hexp := degenerateCosine_add_mul_degenerateSine k (u - b)
  simp only [show 2 * -b + (u + b) = u - b by ring, show -b + (u + b) = u by ring,
    killingCLM_apply, ← hσ, ← hγ] at hD h0 hexp
  have hsplit : Complex.exp (k * (u - b)) * (Complex.exp (-(k * u)) * Complex.exp (k * b)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  simp only [hΛ, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.add_comp, _root_.smul_apply,
    _root_.add_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul,
    Pi.smul_apply, A, killingForm_killingAdjoint_right]
  have hmain : Complex.exp (k * (u - b)) * (-c * killingForm ℂ g η (H (u + b) ζ)) =
      k * (killingForm ℂ g (q (-b) η) (p u ζ) + killingForm ℂ g (p (-b) η) (q u ζ)) +
        (2 : ℂ)⁻¹ * ((killingForm ℂ g (deriv q (-b) η) (p u ζ) +
          killingForm ℂ g (q (-b) η) (deriv p u ζ)) + (killingForm ℂ g (deriv p (-b) η) (q u ζ) +
          killingForm ℂ g (p (-b) η) (deriv q u ζ))) := by
    rw [← hexp]
    linear_combination k * h0 + (2 : ℂ)⁻¹ * hD
  refine mul_left_cancel₀ (Complex.exp_ne_zero (k * (u - b)))
    (mul_left_cancel₀ (neg_ne_zero.2 hc) ?_)
  rw [mul_left_comm (-c) _ (killingForm ℂ g η (H (u + b) ζ)), hmain]
  field_simp [hc]
  linear_combination (norm := ring_nf) (k * 2 * (killingForm ℂ g (q (-b) η) (p u ζ) +
    killingForm ℂ g (p (-b) η) (q u ζ)) + ((killingForm ℂ g (deriv q (-b) η) (p u ζ) +
      killingForm ℂ g (q (-b) η) (deriv p u ζ)) + (killingForm ℂ g (deriv p (-b) η) (q u ζ) +
      killingForm ℂ g (p (-b) η) (deriv q u ζ)))) * hsplit

omit hH hHG in
/-- **The normal form for a cyclic group of poles.** -/
theorem exists_normalForm_of_hasDegenerateSine :
    ∃ (H : ℂ → g →L[ℂ] g) (a : g), Differentiable ℂ H ∧
      (∀ u, degenerateSine k u ≠ 0 → H u = degenerateSine k u • G u) ∧
      (∀ u, AnalyticAt ℂ G u → ∀ η, ⁅a, G u η⁆ = G u ⁅a, η⁆) ∧
      (k = 0 → ∃ P : ℕ →₀ (g →L[ℂ] g), ∀ u,
        (NormedSpace.exp (-u • adCLM a)).comp (H u) = P.sum fun i v => u ^ i • v) ∧
      (k ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ ∃ P : ℤ →₀ (g →L[ℂ] g), ∀ u,
        (NormedSpace.exp (-u • adCLM a)).comp (H u) =
          P.sum fun i v => Complex.exp (i * k * u / n) • v) := by
  obtain ⟨H, hH, hHG⟩ := h.exists_numerator hN hk
  have := h.finiteDimensional_translates hN hk hH hHG
  obtain ⟨a, ha, h0, h1⟩ := h.exists_normalForm hk.analyticAt_iff hH hHG
  exact ⟨H, a, hH, hHG, ha, h0, h1⟩

omit hk hH hHG in
/-- **Cyclic poles**: if the poles form a cyclic group they are the zeros of a degenerate sine and
the solution has a normal form. -/
theorem exists_normalForm_of_cyclic {ω : ℂ} (hω : quasiPeriods G = AddSubgroup.zmultiples ω) :
    ∃ (k : ℂ) (H : ℂ → g →L[ℂ] g) (a : g), (∀ u, AnalyticAt ℂ G u ↔ degenerateSine k u ≠ 0) ∧
      Differentiable ℂ H ∧ (∀ u, degenerateSine k u ≠ 0 → H u = degenerateSine k u • G u) ∧
      (∀ u, AnalyticAt ℂ G u → ∀ η, ⁅a, G u η⁆ = G u ⁅a, η⁆) ∧
      (k = 0 → ∃ P : ℕ →₀ (g →L[ℂ] g), ∀ u,
        (NormedSpace.exp (-u • adCLM a)).comp (H u) = P.sum fun i v => u ^ i • v) ∧
      (k ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ ∃ P : ℤ →₀ (g →L[ℂ] g), ∀ u,
        (NormedSpace.exp (-u • adCLM a)).comp (H u) =
          P.sum fun i v => Complex.exp (i * k * u / n) • v) := by
  obtain ⟨k, hk, hinv⟩ := h.exists_degenerateSine hN hω
  obtain ⟨H, a, hrest⟩ := h.exists_normalForm_of_hasDegenerateSine hN ⟨hk, hinv⟩
  exact ⟨k, H, a, hk, hrest⟩

end IsSolutionOn

end LieAlgebra
