/-
Solutions with a cyclic group of poles: the degenerate sine.
-/
import Canon.Lemmas.Analysis.Complex.DegenerateWeierstrass
import Canon.Lemmas.Lie.SpectralYangBaxter.Invariants

/-!
# Solutions with a cyclic group of poles

If the poles of a solution `G` form the group `ℤ ω`, the trace of `(G u)ᵗ (G u)` is an even
function with period `ω` and a double pole, and the bound on invariants makes its squared
derivative a cubic in it.  So the poles are the zeros of a degenerate sine `h`, and `h⁻²` and
`h' h⁻³`, shifted, are invariants.

## Main results

* `exists_sub_smul_pow_hasPoleAtMost`: an even function loses two orders at a time.
* `LieAlgebra.IsSolutionOn.exists_degenerateSine`: the degenerate sine.
-/

noncomputable section

open Module Filter Topology Set

/-- An even function with a pole of order at most `2 (m + 1)` differs from a multiple of the power
`ψ ^ (m + 1)` of an even function with a double pole by one with a pole of order at most `2 m`;
the factor is the limit of `t ^ (2 (m + 1)) f t`. -/
theorem exists_sub_smul_pow_hasPoleAtMost {f ψ : ℂ → ℂ} {m : ℕ}
    (hf : HasPoleAtMost (2 * (m + 1)) f 0) (hψ : HasPoleAtMost 2 ψ 0)
    (hlim : Tendsto (fun t => t ^ 2 * ψ t) (𝓝[≠] 0) (𝓝 1))
    (hfe : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f (-t) = f t) (hψe : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ψ (-t) = ψ t) :
    ∃ a : ℂ, Tendsto (fun t => t ^ (2 * (m + 1)) * f t) (𝓝[≠] 0) (𝓝 a) ∧
      HasPoleAtMost (2 * m) (fun t => f t - a * ψ t ^ (m + 1)) 0 := by
  obtain ⟨H, hH, hHe⟩ := hf
  obtain ⟨Q, hQ, hQe⟩ := hψ
  have hH' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ^ (2 * (m + 1)) * f t = H t := by
    filter_upwards [hHe, self_mem_nhdsWithin] with t ht ht0
    rw [ht, sub_zero, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ ht0)]
  have hQ' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ^ 2 * ψ t = Q t := by
    filter_upwards [hQe, self_mem_nhdsWithin] with t ht ht0
    rw [ht, sub_zero, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ ht0)]
  have hneg : Tendsto (fun t : ℂ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  have hQ0 : Q 0 = 1 := tendsto_nhds_unique (l := 𝓝[≠] (0 : ℂ))
    (hQ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hlim.congr' hQ')
  set a := H 0 with ha
  set Z : ℂ → ℂ := fun t => H t - a * Q t ^ (m + 1) with hZ
  have hZan : AnalyticAt ℂ Z 0 := hH.sub (analyticAt_const.mul (hQ.pow _))
  have hZe : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Z (-t) = Z t := by
    filter_upwards [hH', hQ', hneg.eventually hH', hneg.eventually hQ', hfe, hψe]
      with t h1 h2 h3 h4 h5 h6
    simp only [hZ]
    rw [← h1, ← h2, ← h3, ← h4, h5, h6, pow_mul (-t), pow_mul t, neg_sq]
  have hd : deriv Z 0 = 0 := by
    have hev : (fun t => Z (-t)) =ᶠ[𝓝 0] Z := by
      filter_upwards [eventually_nhdsWithin_iff.1 hZe] with t ht
      by_cases h0 : t = 0
      · simp [h0]
      · exact ht h0
    have hdn : HasDerivAt (fun t => Z (-t)) (deriv Z 0 * -1) 0 :=
      HasDerivAt.comp_of_eq 0 hZan.differentiableAt.hasDerivAt (hasDerivAt_id' (0 : ℂ)).neg
        (by simp)
    have := (hdn.congr_of_eventuallyEq hev.symm).unique hZan.differentiableAt.hasDerivAt
    linear_combination (-1 / 2 : ℂ) * this
  obtain ⟨p, hp⟩ := hZan
  set D := dslope Z 0 with hD
  have hDan : AnalyticAt ℂ D 0 := ⟨_, hp.has_fpower_series_dslope_fslope⟩
  obtain ⟨q, hq⟩ := hDan
  refine ⟨a, (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (hH'.mono fun t ht => ht.symm), dslope D 0, ⟨_, hq.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [hH', hQ', self_mem_nhdsWithin] with t h1 h2 ht0
  have ht : t ≠ 0 := ht0
  have e1 : t * D t = Z t := by
    have := sub_smul_dslope Z 0 t
    rwa [sub_zero, smul_eq_mul, show Z 0 = 0 by simp [hZ, hQ0, ha], sub_zero] at this
  have e2 : t * dslope D 0 t = D t := by
    have := sub_smul_dslope D 0 t
    rwa [sub_zero, smul_eq_mul, show D 0 = 0 by rw [hD, dslope_same, hd], sub_zero] at this
  rw [sub_zero, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ ht),
    ← mul_right_inj' (pow_ne_zero 2 ht), pow_two, mul_assoc t t (dslope D 0 t), e2, e1]
  simp only [hZ, ← h1, ← h2]
  ring

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- The trace of `Mᵗ M` is a combination of Killing products of values of `M`. -/
theorem exists_trace_killingAdjoint_comp (d : ℕ) (hd : d = finrank ℂ g) :
    ∃ e f : Fin d → g, ∀ M : g →L[ℂ] g,
      LinearMap.trace ℂ g (((killingAdjoint M).comp M : g →L[ℂ] g) : g →ₗ[ℂ] g) =
        ∑ i, killingForm ℂ g (M (e i)) (M (f i)) := by
  subst hd
  set b := finBasis ℂ g with hb
  refine ⟨fun i => (LinearMap.BilinForm.toDual (killingForm ℂ g) killingForm_nondegenerate').symm
    (b.coord i), b, fun M => ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← killingForm_killingAdjoint_right, LinearMap.BilinForm.apply_toDual_symm_apply]
  simp [LinearMap.toMatrix_apply]

variable {G : ℂ → g →L[ℂ] g}

namespace IsSolutionOn

/-- The poles are symmetric about the origin. -/
theorem analyticAt_neg_iff (h : IsSolutionOn G univ) (hN : MeromorphicNFOn G univ) (u : ℂ) :
    AnalyticAt ℂ G (-u) ↔ AnalyticAt ℂ G u := by
  rw [← not_iff_not, ← h.mem_quasiPeriods_iff hN, ← h.mem_quasiPeriods_iff hN, neg_mem_iff]

/-- **The degenerate sine**: for a cyclic group of poles the poles are the zeros of a degenerate
sine `h`, and the shifts of `h⁻²` and `h' h⁻³` agree with invariants on the regular set. -/
theorem exists_degenerateSine (h : IsSolutionOn G univ) (hN : MeromorphicNFOn G univ) {ω : ℂ}
    (hω : quasiPeriods G = AddSubgroup.zmultiples ω) :
    ∃ k : ℂ, (∀ u, AnalyticAt ℂ G u ↔ degenerateSine k u ≠ 0) ∧
      ∀ (S : Finset ℂ), ∀ s ∈ S,
        (∃ τ ∈ invariants G S,
          EqOn τ (fun z => (degenerateSine k (z + s) ^ 2)⁻¹) (regularSet G S)) ∧
        ∃ τ ∈ invariants G S,
          EqOn τ (fun z => degenerateCosine k (z + s) / degenerateSine k (z + s) ^ 3)
            (regularSet G S) := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  obtain ⟨c, F, hc, hF, hF0, hR⟩ := h.exists_residue
  obtain ⟨e, f, hef⟩ := exists_trace_killingAdjoint_comp (g := g) _ rfl
  set C : ℂ := (c ^ 2 * (finrank ℂ g : ℂ))⁻¹ with hC
  have hcd : c ^ 2 * (finrank ℂ g : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hc) (Nat.cast_ne_zero.2 finrank_pos.ne')
  set ψ : ℂ → ℂ := fun z => C * ∑ i, killingForm ℂ g (G z (e i)) (G z (f i)) with hψdef
  set φ : ℂ → ℂ := fun z => C * ∑ i, (killingForm ℂ g (deriv G z (e i)) (G z (f i)) +
    killingForm ℂ g (G z (e i)) (deriv G z (f i))) with hφdef
  set B : g →L[ℂ] g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (g →L[ℂ] ℂ)).toLinearMap ∘ₗ
      killingForm ℂ g) with hB
  have hder : ∀ u, AnalyticAt ℂ G u → HasDerivAt ψ (φ u) u := fun u hu => by
    refine ((HasDerivAt.fun_sum fun i _ => ?_).const_mul C)
    have hap : ∀ v : g, HasDerivAt (fun z => G z v) (deriv G u v) u := fun v => by
      simpa using hu.differentiableAt.hasDerivAt.clm_apply (hasDerivAt_const u v)
    simpa [hB] using (B.hasFDerivAt.comp_hasDerivAt u (hap (e i))).clm_apply (hap (f i))
  have hψeq : ∀ u, ψ u =
      C * LinearMap.trace ℂ g (((killingAdjoint (G u)).comp (G u) : g →L[ℂ] g) : g →ₗ[ℂ] g) :=
    fun u => by rw [hef]
  have hΓ : ∀ u, u ∈ AddSubgroup.zmultiples ω ↔ ¬AnalyticAt ℂ G u := fun u => by
    rw [← hω, h.mem_quasiPeriods_iff hN]
  have hper : Function.Periodic ψ ω := fun u => by
    obtain ⟨A, hA⟩ := mem_quasiPeriods.1 (hω ▸ AddSubgroup.mem_zmultiples ω : ω ∈ quasiPeriods G)
    simp [hψdef, hA, killingForm_of_equiv_apply]
  have heven : ∀ u, ψ (-u) = ψ u := fun u => by
    by_cases hu : AnalyticAt ℂ G u
    · rw [hψeq, hψeq, h.killingAdjoint_neg (mem_univ _) (mem_univ _) hu
        ((h.analyticAt_neg_iff hN u).2 hu)]
      have := h.killingAdjoint_neg (mem_univ (-u)) (mem_univ _)
        ((h.analyticAt_neg_iff hN u).2 hu) (by rwa [neg_neg])
      rw [neg_neg] at this
      rw [this]
      congr 1
      simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.toLinearMap_neg,
        ContinuousLinearMap.toLinearMap_comp, map_neg]
      exact congrArg Neg.neg (LinearMap.trace_mul_comm ℂ _ _)
    · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hΓ u).2 hu)
      rw [← hn, ← neg_zsmul, ← zero_add ((-n) • ω), ← zero_add (n • ω),
        hper.zsmul (-n) 0, hper.zsmul n 0]
  have hdisc : ∀ p, ∀ᶠ u in 𝓝[≠] p, u ∉ AddSubgroup.zmultiples ω := fun p =>
    (h.eventually_analyticAt_univ p).mono fun u hu h' => (hΓ u).1 h' hu
  -- the pole at the origin
  have hψpole : HasPoleAtMost 2 ψ 0 ∧ Tendsto (fun t => t ^ 2 * ψ t) (𝓝[≠] 0) (𝓝 1) := by
    set H : ℂ → ℂ := fun t => C * ∑ i, B (F t (e i)) (F t (f i)) with hH
    have hHan : AnalyticAt ℂ H 0 := by
      refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ => ?_)
      exact (B.analyticAt_bilinear (F 0 (e i), F 0 (f i))).comp₂
        (analyticAt_apply hF analyticAt_const) (analyticAt_apply hF analyticAt_const)
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ψ t = ((t - 0) ^ 2)⁻¹ • H t := by
      filter_upwards [hR] with t ht
      simp only [hψdef, hH, ht, _root_.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hB]
      ring
    have hH0 : H 0 = 1 := by
      have := hef (c • ContinuousLinearMap.id ℂ g)
      simp only [map_smul, killingAdjoint_id] at this
      simp only [hH, hF0, hB]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe]
      rw [← this]
      simp [LinearMap.trace_id, hC]
      field_simp [hc, Nat.cast_ne_zero.2 (finrank_pos (R := ℂ) (M := g)).ne']
    refine ⟨⟨H, hHan, hev⟩, ?_⟩
    refine ((hH0 ▸ hHan.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
    rw [ht, sub_zero, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ ht0)]
  obtain ⟨hψ2, hψlim⟩ := hψpole
  -- membership in the invariants
  have hmem : ∀ (S : Finset ℂ), ∀ s ∈ S, (fun z => ψ (z + s)) ∈ invariants G S ∧
      (fun z => φ (z + s)) ∈ invariants G S := by
    intro S s hs
    have h0 : ∀ v : g, (fun z => G (z + s) v) ∈ germSpan G S := fun v => by
      exact derivApply_mem (i := 0) v hs
    have h1 : ∀ v : g, (fun z => deriv G (z + s) v) ∈ germSpan G S := fun v => by
      have h' := derivApply_mem (G := G) (i := 1) v hs
      rwa [show derivApply G 1 s v = fun z => deriv G (z + s) v from
        funext fun z => by simp [derivApply, iteratedDeriv_one]] at h'
    have hsum : ∀ (u : Fin (finrank ℂ g) → ℂ → ℂ), (∀ i, u i ∈ invariants G S) →
        (fun z => C * ∑ i, u i z) ∈ invariants G S := fun u hu => by
      have : (fun z => C * ∑ i, u i z) = C • ∑ i, u i := by funext z; simp
      rw [this]
      exact (invariants G S).smul_mem (sum_mem fun i _ => hu i) C
    exact ⟨hsum _ fun i => killingForm_mem_invariants (h0 (e i)) (h0 (f i)),
      hsum _ fun i => add_mem (killingForm_mem_invariants (h1 (e i)) (h0 (f i)))
        (killingForm_mem_invariants (h0 (e i)) (h1 (f i)))⟩
  have hψmem : ψ ∈ invariants G {0} := by simpa using (hmem {0} 0 (by simp)).1
  have hφmem : φ ∈ invariants G {0} := by simpa using (hmem {0} 0 (by simp)).2
  have hreg : ∀ {z : ℂ}, z ∈ regularSet G {0} ↔ AnalyticAt ℂ G z := by simp [regularSet]
  -- the differential equation
  have hφodd : ∀ u, AnalyticAt ℂ G u → φ (-u) = -φ u := fun u hu => by
    have h1 : HasDerivAt (fun z => ψ (-z)) (φ (-u) * -1) u :=
      HasDerivAt.comp (h := fun z : ℂ => -z) u (hder (-u) ((h.analyticAt_neg_iff hN u).2 hu))
        (hasDerivAt_id' u).neg
    rw [show (fun z => ψ (-z)) = ψ from funext heven] at h1
    have := h1.unique (hder u hu)
    linear_combination -this
  obtain ⟨a₃, ha₃, h₂⟩ : ∃ a, a = 4 ∧ HasPoleAtMost 4 (fun t => φ t ^ 2 - a * ψ t ^ 3) 0 := by
    obtain ⟨H, hHan, hHev⟩ := id hψ2
    have hH0 : H 0 = 1 := by
      refine tendsto_nhds_unique (l := 𝓝[≠] (0 : ℂ))
        (hHan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hψlim.congr' ?_)
      filter_upwards [hHev, self_mem_nhdsWithin] with t ht ht0
      rw [ht, sub_zero, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ ht0)]
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), φ t = ((t - 0) ^ 3)⁻¹ • (t * deriv H t - 2 * H t) := by
      filter_upwards [h.eventually_analyticAt_univ 0, self_mem_nhdsWithin,
        eventually_eventually_nhdsWithin.2 hHev,
        eventually_nhdsWithin_of_eventually_nhds hHan.eventually_analyticAt] with t ht ht0 hev hHt
      have ht0' : t ≠ 0 := ht0
      rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds ht0')] at hev
      have hd : HasDerivAt (fun z : ℂ => ((z - 0) ^ 2)⁻¹ • H z) _ t :=
        (((hasDerivAt_id' t).sub_const 0).pow 2).inv (by simpa using ht0') |>.smul
          hHt.differentiableAt.hasDerivAt
      rw [(hder t ht).unique (hd.congr_of_eventuallyEq hev)]
      simp only [sub_zero, smul_eq_mul, Pi.pow_apply, Pi.inv_apply, Nat.cast_ofNat]
      field_simp
      ring
    have hφ3 : HasPoleAtMost 3 φ 0 := ⟨_, ((analyticAt_id.mul hHan.deriv).sub
      (analyticAt_const.mul hHan)), hev⟩
    have hφ6 : HasPoleAtMost (2 * (2 + 1)) (fun t => φ t ^ 2) 0 := by
      simpa [pow_two] using hφ3.smul hφ3
    obtain ⟨a, ha, hp⟩ := exists_sub_smul_pow_hasPoleAtMost hφ6 hψ2 hψlim
      ((h.eventually_analyticAt_univ 0).mono fun t ht => by rw [hφodd t ht, neg_sq])
      (Eventually.of_forall heven)
    refine ⟨a, ?_, hp⟩
    have hlim : Tendsto (fun t => (t * deriv H t - 2 * H t) ^ 2) (𝓝[≠] 0) (𝓝 4) := by
      have hc0 : ContinuousAt (fun t => (t * deriv H t - 2 * H t) ^ 2) 0 := by
        have hHc := hHan.continuousAt
        have hHd := hHan.deriv.continuousAt
        fun_prop
      have := hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rw [hH0] at this
      norm_num at this
      exact this
    refine tendsto_nhds_unique ha (hlim.congr' ?_)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    rw [ht, sub_zero, smul_eq_mul]
    field_simp
    norm_num [mul_comm]
  subst ha₃
  have hev₂ : ∀ᶠ t in 𝓝[≠] (0 : ℂ), φ (-t) ^ 2 - 4 * ψ (-t) ^ 3 = φ t ^ 2 - 4 * ψ t ^ 3 :=
    (h.eventually_analyticAt_univ 0).mono fun t ht => by rw [hφodd t ht, heven, neg_sq]
  obtain ⟨a₂, -, h₁⟩ := exists_sub_smul_pow_hasPoleAtMost (m := 1) h₂ hψ2 hψlim hev₂
    (Eventually.of_forall heven)
  obtain ⟨a₁, -, h₀⟩ := exists_sub_smul_pow_hasPoleAtMost (m := 0) h₁ hψ2 hψlim
    (hev₂.mono fun t ht => by rw [ht, heven]) (Eventually.of_forall heven)
  obtain ⟨a₀, ha₀⟩ := h.eq_const_of_hasPoleAtMost_zero (S := {0}) (by simp) (by simp)
    (τ := fun t => φ t ^ 2 - 4 * ψ t ^ 3 - a₂ * ψ t ^ 2 - a₁ * ψ t) (by
      have : (fun t => φ t ^ 2 - 4 * ψ t ^ 3 - a₂ * ψ t ^ 2 - a₁ * ψ t) =
          φ ^ 2 - (4 : ℂ) • ψ ^ 3 - a₂ • ψ ^ 2 - a₁ • ψ := by funext t; simp
      rw [this]
      exact sub_mem (sub_mem (sub_mem (pow_mem hφmem 2)
        (Subalgebra.smul_mem _ (pow_mem hψmem 3) _)) (Subalgebra.smul_mem _ (pow_mem hψmem 2) _))
        (Subalgebra.smul_mem _ hψmem _))
    (by simpa using h₀)
  set P : Polynomial ℂ := Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
    Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ with hP
  have hDW : Complex.IsDegenerateWeierstrass ψ φ ω :=
    { hasDerivAt := fun u hu => hder u (by simpa [hΓ] using hu)
      discrete := hdisc
      periodic := hper
      even := heven
      tendsto := hψlim
      meromorphic := hψ2.meromorphicAt
      cubic := ⟨P, Polynomial.natDegree_cubic (by norm_num),
        Polynomial.leadingCoeff_cubic (by norm_num), fun u hu => by
          have := ha₀ u (hreg.2 (by simpa [hΓ] using hu))
          simp only [hP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          linear_combination this⟩ }
  obtain ⟨k, a, hk, hψk⟩ := hDW.exists_degenerateSine
  have hiff : ∀ u, AnalyticAt ℂ G u ↔ degenerateSine k u ≠ 0 := fun u => by
    rw [Ne, ← hk u, hΓ, not_not]
  refine ⟨k, hiff, fun S s hs => ⟨⟨_, sub_mem (hmem S s hs).1
    ((invariants G S).algebraMap_mem a), fun z hz => ?_⟩, ⟨_, (invariants G S).smul_mem
      (hmem S s hs).2 (-(1 / 2 : ℂ)), fun z hz => ?_⟩⟩⟩
  · simp [hψk (z + s) (fun h' => (hΓ _).1 h' (hz s hs))]
  · have hz0 : degenerateSine k (z + s) ≠ 0 := (hiff _).1 (hz s hs)
    have hd1 : HasDerivAt (fun u => (degenerateSine k u ^ 2)⁻¹ + a) _ (z + s) :=
      (((hasDerivAt_degenerateSine k (z + s)).pow 2).inv (pow_ne_zero 2 hz0)).add_const a
    have hev : ψ =ᶠ[𝓝 (z + s)] fun u => (degenerateSine k u ^ 2)⁻¹ + a :=
      ((hz s hs).eventually_analyticAt).mono fun u hu => hψk u fun h' => (hΓ u).1 h' hu
    simp only [Pi.smul_apply, smul_eq_mul, (hder _ (hz s hs)).unique
      (hd1.congr_of_eventuallyEq hev), Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp

end IsSolutionOn

end LieAlgebra
