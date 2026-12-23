/-
Potentials for which a field of complex linear maps intertwines two Cauchy-Riemann operators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SameMap

/-!
# Potentials for an intertwining field

Let a smooth field `M` of complex linear maps carry the frame of `r` to that of `r'`, be invertible
off finitely many points and holomorphic in complex frames near these.  Then `r` and `r'` have
potentials for which `M` carries the one operator to the other: near the points those for which the
frames are holomorphic, elsewhere the second is the first conjugated by `M`.

## Main definitions

* `HeegaardFloer.SphereSplicing.withPotential`: a representative with another potential.
* `HeegaardFloer.SphereSplicing.holomorphicPotential`: the potential that makes a frame holomorphic.

## Main results

* `HeegaardFloer.SphereSplicing.hasEnd_conjugate`: the conjugated potential at the ends.
* `HeegaardFloer.SphereSplicing.exists_potentials`: the potentials.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ}

private theorem conjugate_identity {R : Type*} [Ring R]
    {I A A' M Ms Mt C Cs Ct C' Cs' Ct' N Ns Nt D D' : R}
    (hI : I * I = -1) (hN : I * Ns = Nt) (hMA : M * A = A' * M) (hC : C * D = 1)
    (hND : N * D = D' * M) (hA' : A' * C' = C' * I) (hs : C' * Ns + Cs' * N = M * Cs + Ms * C)
    (ht : C' * Nt + Ct' * N = M * Ct + Mt * C) :
    Ms + A' * Mt + -((Cs' + A' * Ct') * D') * M = M * -((Cs + A * Ct) * D) := by
  have h1 : A' * (C' * Nt) = -(C' * Ns) := by
    rw [← mul_assoc, hA', mul_assoc, ← hN, ← mul_assoc I, hI, neg_one_mul, mul_neg]
  have h2 : Cs' * N = M * Cs + Ms * C - C' * Ns := eq_sub_of_add_eq' hs
  have h3 : A' * (Ct' * N) = M * A * Ct + A' * Mt * C + C' * Ns := by
    rw [eq_sub_of_add_eq' ht, mul_sub, h1, mul_add, hMA, mul_assoc, mul_assoc, sub_neg_eq_add]
  have h4 : (Cs' + A' * Ct') * D' * M = M * (Cs + A * Ct) * D + (Ms + A' * Mt) * (C * D) := by
    rw [mul_assoc, ← hND, ← mul_assoc, add_mul, mul_assoc A', h2, h3]
    noncomm_ring
  rw [neg_mul, h4, hC, mul_one, mul_neg, ← mul_assoc]
  abel

/-- The potential for which the columns of `C` solve the equation with leading coefficient `A`. -/
def holomorphicPotential (A C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  -((fderiv ℝ C q (1, 0) + A q * fderiv ℝ C q (0, 1)) * Ring.inverse (C q))

/-- The potential of a smooth frame is smooth. -/
theorem contDiffAt_holomorphicPotential {A C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ}
    (hA : ContDiffAt ℝ ∞ A q) (hC : ContDiffAt ℝ ∞ C q) (hu : IsUnit (C q)) :
    ContDiffAt ℝ ∞ (holomorphicPotential A C) q := by
  have hd : ∀ v, ContDiffAt ℝ ∞ (fun q => fderiv ℝ C q v) q := fun v =>
    (hC.fderiv_right le_rfl).clm_apply contDiffAt_const
  obtain ⟨u, hu⟩ := hu
  have hi : ContDiffAt ℝ ∞ (fun q => Ring.inverse (C q)) q :=
    (hu ▸ contDiffAt_clm_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (C q)).comp q hC
  exact (((hd (1, 0)).add (hA.clm_mul (hd (0, 1)))).clm_mul hi).neg

/-- A field of complex linear maps that is holomorphic in two complex frames carries the one
operator to the other, for the potentials of the frames. -/
theorem holomorphicPotential_mul {A A' C C' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hM : ContDiffOn ℝ ∞ M U)
    (hMJ : ∀ q ∈ U, M q * A q = A' q * M q) (hC : ContDiffOn ℝ ∞ C U) (hC' : ContDiffOn ℝ ∞ C' U)
    (hCu : ∀ q ∈ U, IsUnit (C q) ∧ A q * C q = C q * Gauge.mulI d)
    (hCu' : ∀ q ∈ U, IsUnit (C' q) ∧ A' q * C' q = C' q * Gauge.mulI d)
    (hN : ∀ q ∈ U, Gauge.mulI d * fderiv ℝ (fun q => Ring.inverse (C' q) * M q * C q) q (1, 0) =
      fderiv ℝ (fun q => Ring.inverse (C' q) * M q * C q) q (0, 1)) {q : ℝ × ℝ} (hq : q ∈ U) :
    fderiv ℝ M q (1, 0) + A' q * fderiv ℝ M q (0, 1) + holomorphicPotential A' C' q * M q =
      M q * holomorphicPotential A C q := by
  have hUq := hU.mem_nhds hq
  have hd : ∀ {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ F U →
      DifferentiableAt ℝ F q := fun hF => (hF.contDiffAt hUq).differentiableAt (by simp)
  set N := fun q => Ring.inverse (C' q) * M q * C q with hNdef
  have hNd : ContDiffOn ℝ ∞ N U := by
    refine ContDiffOn.clm_mul (ContDiffOn.clm_mul (fun x hx => ?_) hM) hC
    obtain ⟨u, hu⟩ := (hCu' x hx).1
    exact (hu ▸ contDiffAt_clm_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (C' x)
      ).comp_contDiffWithinAt x (hC' x hx)
  have hprod : ∀ x ∈ U, C' x * N x = M x * C x := fun x hx => by
    rw [hNdef, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ (hCu' x hx).1, one_mul]
  have key : ∀ v, C' q * fderiv ℝ N q v + fderiv ℝ C' q v * N q =
      M q * fderiv ℝ C q v + fderiv ℝ M q v * C q := fun v => by
    have h1 := DFunLike.congr_fun
      ((hd hC').hasFDerivAt.clm_comp (hd hNd).hasFDerivAt).fderiv v
    have h2 := DFunLike.congr_fun ((hd hM).hasFDerivAt.clm_comp (hd hC).hasFDerivAt).fderiv v
    have h3 : (fun x => (C' x).comp (N x)) =ᶠ[𝓝 q] fun x => (M x).comp (C x) := by
      filter_upwards [hUq] with x hx using hprod x hx
    rw [h3.fderiv_eq, h2] at h1
    exact h1.symm
  refine conjugate_identity (I := Gauge.mulI d) (ContinuousLinearMap.ext fun v => ?_) (hN q hq)
    (hMJ q hq) (Ring.mul_inverse_cancel _ (hCu q hq).1) ?_ (hCu' q hq).2 (key (1, 0)) (key (0, 1))
  · simp [Gauge.mulI, smul_smul]
  · rw [hNdef, mul_assoc, Ring.mul_inverse_cancel _ (hCu q hq).1, mul_one]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The representative with another potential. -/
def withPotential (r : StripRep d X) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : StripRep d X :=
  (r.map, r.frame, r.coframe, B)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ φ' : WhitneyClass Tα Tβ x y}

/-- The potential of `r`, conjugated by a field that changes the frame of `r` to that of `r'` late,
has the limit of that of `r'`. -/
theorem hasEnd_conjugate (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {r r' : StripRep d X}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') {M B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ}
    {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) (he' : r'.HasEnd z σ)
    (h : ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → r'.map q = r.map q ∧
      M q = (r'.coframe q).comp (r.frame q) ∧ B q = (M q * r.potential q -
        (fderivWithin ℝ M strip q (1, 0) + lead r' J q * fderivWithin ℝ M strip q (0, 1))) *
          Ring.inverse (M q)) :
    (withPotential r' B).HasEnd z σ := by
  obtain ⟨R, l, hR, hl, -, hf, hp⟩ := exists_rep_end hr he
  obtain ⟨R', l', hR', hl', hm', hf', -⟩ := exists_rep_end hr' he'
  obtain ⟨a, ha⟩ := exists_endLimit_lead hr' he' hJ
  refine hasEnd_of_endLimits hR' hl' hm' hf' ?_
  set X' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => Ring.inverse (l' s) * l s with hX
  have hM : EndLimit M X' σ :=
    ((hf'.inverse hl').mul hf).congr (T₀ := max R' T) fun q hq hqR => by
      obtain ⟨h1, h2, -⟩ := h q hq ((le_max_right _ _).trans hqR)
      have h3 := frameChange_eq_chart (r := r) (c := 0) hr' hq (by simpa using h1)
        (hR' q hq ((le_max_left _ _).trans hqR))
      rw [h2]
      simpa [frameChange] using h3
  have htime : EndLimit (fun q => fderivWithin ℝ M strip q (0, 1)) (fun _ => 0) σ :=
    (hM.fderivWithin_apply (0, 1)).congr_limit fun s _ => by
      show (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = (0 : ℝ) • _
      exact (zero_smul ℝ (derivWithin X' (Icc 0 1) s)).symm
  have hXu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (X' s) := fun s hs => (hl' s hs).ringInverse.mul (hl s hs)
  refine (((((hM.mul hp).prodMk ((hM.fderivWithin_apply (1, 0)).add
    (ha.mul htime))).comp_contDiff
      (contDiff_fst.sub contDiff_snd)).mul (hM.inverse hXu)).congr (T₀ := T)
        fun q hq hqR => (h q hq hqR).2.2).congr_limit fun s hs => ?_
  have hu := uniqueDiffOn_Icc zero_lt_one s hs
  have hld := (hf'.contDiffOn_limit.differentiableOn (by simp)) s hs
  have hXd := (hM.contDiffOn_limit.differentiableOn (by simp)) s hs
  have hprod : ∀ t ∈ Icc (0 : ℝ) 1, l' t * X' t = l t := fun t ht => by
    rw [hX, ← mul_assoc, Ring.mul_inverse_cancel _ (hl' t ht), one_mul]
  have hd : derivWithin l' (Icc 0 1) s * X' s + l' s * derivWithin X' (Icc 0 1) s =
      derivWithin l (Icc 0 1) s := by
    rw [← (hld.hasDerivWithinAt.mul hXd.hasDerivWithinAt).derivWithin hu]
    exact derivWithin_congr hprod (hprod s hs)
  have hX' : derivWithin X' (Icc 0 1) s = Ring.inverse (l' s) *
      (derivWithin l (Icc 0 1) s - derivWithin l' (Icc 0 1) s * X' s) := by
    rw [← hd, add_sub_cancel_left, ← mul_assoc, Ring.inverse_mul_cancel _ (hl' s hs), one_mul]
  dsimp only
  simp only [one_smul, mul_zero, add_zero]
  rw [hX',
    show X' s * (Ring.inverse (l s) * derivWithin l (Icc 0 1) s) =
      Ring.inverse (l' s) * derivWithin l (Icc 0 1) s by
    rw [hX, mul_assoc, ← mul_assoc (l s), Ring.mul_inverse_cancel _ (hl s hs), one_mul],
    ← mul_sub, sub_sub_cancel, mul_assoc (Ring.inverse (l' s)),
    mul_assoc (derivWithin l' (Icc 0 1) s), Ring.mul_inverse_cancel _ (hXu s hs), mul_one]

/-- **The potentials.**  A field `M` of complex linear maps that changes the frame late, is
invertible off finitely many points and holomorphic near these in the complex frames `C`, `C'`,
carries the operator of `r` to that of `r'` for some potentials. -/
theorem exists_potentials (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {r r' : StripRep d X}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') {n : ℕ} {p : Fin n → ℝ × ℝ}
    {M C C' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ} {U : Set (ℝ × ℝ)}
    (hM : ContDiffOn ℝ ∞ M strip)
    (hMJ : ∀ q ∈ strip, M q * lead r J q = lead r' J q * M q)
    (hMu : ∀ q ∈ strip, q ∉ range p → IsUnit (M q))
    (hout : ∀ q ∈ strip, T ≤ |q.2| → r'.map q = r.map q ∧ M q = (r'.coframe q).comp (r.frame q))
    (hU : IsOpen U) (hUs : U ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (hUp : ∀ k, p k ∈ U)
    (hC : ContDiffOn ℝ ∞ C U) (hC' : ContDiffOn ℝ ∞ C' U)
    (hCu : ∀ q ∈ U, IsUnit (C q) ∧ lead r J q * C q = C q * Gauge.mulI d)
    (hCu' : ∀ q ∈ U, IsUnit (C' q) ∧ lead r' J q * C' q = C' q * Gauge.mulI d)
    (hN : ∀ q ∈ U, Gauge.mulI d * fderiv ℝ (fun q => Ring.inverse (C' q) * M q * C q) q (1, 0) =
      fderiv ℝ (fun q => Ring.inverse (C' q) * M q * C q) q (0, 1)) :
    ∃ B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (withPotential r B).IsOver φ ∧ (withPotential r' B').IsOver φ' ∧
      ∀ ξ ∈ stripSections d, (withPotential r' B').operator J (fun q => M q (ξ q)) =
        fun q => M q ((withPotential r B).operator J ξ q) := by
  classical
  have hUstrip : U ⊆ strip := fun q hq => ⟨Ioo_subset_Icc_self (hUs hq).1, mem_univ _⟩
  have hnhds : ∀ {q}, q ∈ U → strip ∈ 𝓝 q := fun hq => mem_of_superset (hU.mem_nhds hq) hUstrip
  have hA : ContDiffOn ℝ ∞ (lead r J) strip :=
    ((hasUniformDerivBounds_coefficients hr hJ).1.1 ()).of_le le_rfl
  have hA' : ContDiffOn ℝ ∞ (lead r' J) strip :=
    ((hasUniformDerivBounds_coefficients hr' hJ).1.1 ()).of_le le_rfl
  set S := holomorphicPotential (lead r J) C
  set S' := holomorphicPotential (lead r' J) C'
  have hS : ∀ q ∈ U, ContDiffAt ℝ ∞ S q := fun q hq =>
    contDiffAt_holomorphicPotential (hA.contDiffAt (hnhds hq)) (hC.contDiffAt (hU.mem_nhds hq))
      (hCu q hq).1
  have hS' : ∀ q ∈ U, ContDiffAt ℝ ∞ S' q := fun q hq =>
    contDiffAt_holomorphicPotential (hA'.contDiffAt (hnhds hq)) (hC'.contDiffAt (hU.mem_nhds hq))
      (hCu' q hq).1
  -- the derivatives of the field
  set Ds : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => fderivWithin ℝ M strip q (1, 0) +
    lead r' J q * fderivWithin ℝ M strip q (0, 1)
  have hDs : ContDiffOn ℝ ∞ Ds strip := by
    have hd : ∀ v, ContDiffOn ℝ ∞ (fun q => fderivWithin ℝ M strip q v) strip := fun v =>
      (hM.fderivWithin uniqueDiffOn_strip le_rfl).clm_apply contDiffOn_const
    exact (hd (1, 0)).add (hA'.clm_mul (hd (0, 1)))
  have hSM : ∀ q ∈ U, Ds q + S' q * M q = M q * S q := fun q hq => by
    have h := holomorphicPotential_mul hU (hM.mono hUstrip) (fun q hq => hMJ q (hUstrip hq)) hC hC'
      hCu hCu' hN hq
    simpa only [Ds, fderivWithin_of_mem_nhds (hnhds hq)] using h
  -- the cut-off
  have hpc : IsCompact (range p) := (finite_range p).isCompact
  obtain ⟨L, hL, hpL, hLU⟩ := exists_compact_between hpc hU (range_subset_iff.2 hUp)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, ℝ × ℝ) hpc.isClosed hpL
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  set B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => χ q • S q + (1 - χ q) • r.potential q
  have hB0 : ∀ q ∉ L, B q = r.potential q := fun q hq => by
    simp only [B, hχ0 q hq]
    module
  have hB1 : ∀ k, ∀ᶠ q in 𝓝 (p k), B q = S q := fun k => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet (mem_range_self k))] with q hq
    simp only [B, hq]
    module
  have hBs : ContDiffOn ℝ ∞ B strip := fun q hq => by
    by_cases hqU : q ∈ U
    · exact (hχ.contDiffAt.smul (hS q hqU)).contDiffWithinAt.add
        ((contDiff_const.sub hχ).contDiffAt.contDiffWithinAt.smul (hr.2.2.2.1 q hq))
    · have hqL : q ∉ L := fun h => hqU (hLU h)
      refine (hr.2.2.2.1 q hq).congr_of_eventuallyEq ?_ (hB0 q hqL)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hL.isClosed.isOpen_compl.mem_nhds hqL)] with x hx
        using hB0 x hx
  set B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    if q ∈ range p then S' q else (M q * B q - Ds q) * Ring.inverse (M q)
  have hB' : ∀ q ∈ strip, Ds q + B' q * M q = M q * B q := fun q hq => by
    by_cases hqp : q ∈ range p
    · obtain ⟨k, rfl⟩ := hqp
      rw [show B' (p k) = S' (p k) from if_pos (mem_range_self k), (hB1 k).self_of_nhds]
      exact hSM _ (hUp k)
    · rw [show B' q = (M q * B q - Ds q) * Ring.inverse (M q) from if_neg hqp, mul_assoc,
        Ring.inverse_mul_cancel _ (hMu q hq hqp), mul_one, add_sub_cancel]
  have hB's : ContDiffOn ℝ ∞ B' strip := fun q hq => by
    by_cases hqp : q ∈ range p
    · obtain ⟨k, rfl⟩ := hqp
      refine ((hS' _ (hUp k)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hB1 k, hU.mem_nhds (hUp k)] with x hx hxU
      by_cases hxp : x ∈ range p
      · exact if_pos hxp
      · rw [show B' x = (M x * B x - Ds x) * Ring.inverse (M x) from if_neg hxp, hx, ← hSM x hxU,
          add_sub_cancel_left, mul_assoc, Ring.mul_inverse_cancel _ (hMu x (hUstrip hxU) hxp),
          mul_one]
    · obtain ⟨u, hu⟩ := hMu q hq hqp
      have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (M q)) strip q :=
        (hu ▸ contDiffAt_clm_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (M q)
          ).comp_contDiffWithinAt q (hM q hq)
      refine ((((hM q hq).clm_mul (hBs q hq)).sub (hDs q hq)).clm_mul hi).congr_of_eventuallyEq ?_
        (if_neg hqp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hpc.isClosed.isOpen_compl.mem_nhds hqp)] with x hx
        using if_neg hx
  -- the late values
  obtain ⟨T₁, hT₁⟩ := hL.isBounded.exists_norm_le
  have hlate : ∀ {σ : ℤˣ} {q : ℝ × ℝ}, max T (T₁ + 1) ≤ ((σ : ℤ) : ℝ) * q.2 → T ≤ |q.2| ∧ q ∉ L :=
    fun {σ q} hq => by
      have habs : ((σ : ℤ) : ℝ) * q.2 ≤ |q.2| := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
      refine ⟨(le_max_left _ _).trans (hq.trans habs), fun h => ?_⟩
      have h1 := hT₁ q h
      have h2 : |q.2| ≤ ‖q‖ := norm_snd_le q
      have h3 := (le_max_right T (T₁ + 1)).trans (hq.trans habs)
      linarith
  have hBe : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → (withPotential r B).HasEnd z σ := fun he =>
    hasEnd_of_eq_late hr he (R := max T (T₁ + 1)) fun q _ hqR => ⟨rfl, rfl, hB0 q (hlate hqR).2⟩
  have hB'e : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → r'.HasEnd z σ →
      (withPotential r' B').HasEnd z σ := fun he he' => by
    refine hasEnd_conjugate hJ hr hr' (M := M) (T := max T (T₁ + 1)) he he' fun q hq hqR => ?_
    obtain ⟨h1, h2⟩ := hlate hqR
    refine ⟨(hout q hq h1).1, (hout q hq h1).2, ?_⟩
    have hqp : q ∉ range p := fun h => h2 (interior_subset (hpL h))
    rw [show B' q = (M q * B q - Ds q) * Ring.inverse (M q) from if_neg hqp, hB0 q h2]
  refine ⟨B, B', ⟨hr.1, hr.2.1, hr.2.2.1, hBs, hr.2.2.2.2.1, hBe hr.2.2.2.2.2.1,
    hBe hr.2.2.2.2.2.2⟩, ⟨hr'.1, hr'.2.1, hr'.2.2.1, hB's, hr'.2.2.2.2.1,
      hB'e hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1, hB'e hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2⟩, fun ξ hξ => ?_⟩
  rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
  exact fieldOperator_fieldMul hM hξ.1.2.1
    (fun q hq v => (DFunLike.congr_fun (hMJ q hq) v).symm) fun q hq v =>
      DFunLike.congr_fun (hB' q hq) v

end HeegaardFloer.SphereSplicing
