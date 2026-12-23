/-
Common zeros of holomorphic functions along a line, eliminated.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.LogDerivIntegral
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Elimination of a variable from holomorphic equations

Let `q (y, w)` be holomorphic, without zeros on a circle over `y₀`. Over the points `y` near `y₀`
the function `q (y, ·)` has the same number of zeros inside the circle, and for `h` holomorphic the
product of `h (y, ·)` over these zeros is holomorphic in `y`: sums of powers are given by the
argument principle, and the product is a polynomial in them.

## Main results

* `FurtherTheory.exists_zeros_differentiableOn_prod`
-/

open Set Filter Topology Metric StableMappingClass.Moduli

noncomputable section

namespace FurtherTheory

/-- The zeros of a holomorphic function in a disc, with multiplicity, and the argument principle
for them. -/
theorem exists_fin_zeros {U : Set ℂ} {R : ℝ} (hR : 0 < R) (hU : IsOpen U)
    (hK : closedBall 0 R ⊆ U) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U)
    (hS : ∀ z ∈ sphere (0 : ℂ) R, h z ≠ 0) :
    ∃ (d : ℕ) (b : Fin d → ℂ), (∀ i, ‖b i‖ < R ∧ h (b i) = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) R, h z = 0 → z ∈ range b) ∧
      (∀ z ∈ closedBall (0 : ℂ) R, Nat.card {i // b i = z} = analyticOrderAt h z) ∧
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U →
        (∮ z in C(0, R), g z * deriv h z / h z) = 2 * Real.pi * Complex.I * ∑ i, g (b i) := by
  classical
  have ha : AnalyticOnNhd ℂ h (closedBall 0 R) := fun z hz =>
    hh.analyticAt (hU.mem_nhds (hK hz))
  have hR' : (R : ℂ) ∈ sphere (0 : ℂ) R := by simp [abs_of_pos hR]
  have hfr : ∀ z ∈ closedBall (0 : ℂ) R, ¬ ∃ᶠ w in 𝓝[≠] z, h w = 0 := fun z hz hf =>
    hS R hR' (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_closedBall _ _).isPreconnected hz hf (sphere_subset_closedBall hR'))
  have hfin : (closedBall (0 : ℂ) R ∩ h ⁻¹' {0}).Finite := by
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall 0 R) inter_subset_left
    exact hfr z hz ((accPt_iff_frequently_nhdsNE.1 hacc).mono fun w hw => hw.2)
  set s := hfin.toFinset
  have hsmem : ∀ w, w ∈ s ↔ w ∈ closedBall (0 : ℂ) R ∧ h w = 0 := fun w => by simp [s]
  have hsR : ∀ w ∈ s, ‖w‖ < R := fun w hw =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 ((hsmem w).1 hw).1) fun h0 =>
      hS w (mem_sphere_zero_iff_norm.2 h0) ((hsmem w).1 hw).2
  have hn : ∀ w ∈ s, analyticOrderAt h w = (analyticOrderAt h w).toNat := fun w hw => by
    refine (ENat.natCast_toNat fun htop => hfr w ((hsmem w).1 hw).1 ?_).symm
    exact ((analyticOrderAt_eq_top.1 htop).filter_mono nhdsWithin_le_nhds).frequently
  let T := Σ w : s, Fin (analyticOrderAt h w).toNat
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun i => (e i).1, fun i => ⟨hsR _ (e i).1.2, ((hsmem _).1 (e i).1.2).2⟩,
    fun z hz h0 => ?_, fun z hz => ?_, fun g hg => ?_⟩
  · have hzs : z ∈ s := (hsmem z).2 ⟨hz, h0⟩
    have hpos : 0 < (analyticOrderAt h z).toNat := by
      refine Nat.pos_of_ne_zero fun h1 => ?_
      have h2 := hn z hzs
      rw [h1, Nat.cast_zero] at h2
      exact ((ha z hz).analyticOrderAt_eq_zero.1 h2) h0
    exact ⟨e.symm ⟨⟨z, hzs⟩, ⟨0, hpos⟩⟩, by simp⟩
  · by_cases h0 : h z = 0
    · have hzs : z ∈ s := (hsmem z).2 ⟨hz, h0⟩
      rw [hn z hzs, Nat.card_congr ((e.subtypeEquiv (q := fun t : T => t.1 = ⟨z, hzs⟩) fun i => by
        simp [Subtype.ext_iff]).trans (Equiv.sigmaSubtype _)), Nat.card_fin]
    · have : IsEmpty {i // ((e i).1 : ℂ) = z} :=
        ⟨fun i => h0 (i.2 ▸ ((hsmem _).1 (e i.1).1.2).2)⟩
      rw [(ha z hz).analyticOrderAt_eq_zero.2 h0, Nat.card_of_isEmpty, Nat.cast_zero]
  · have key := circleIntegral_logDeriv_sub_eq_sum le_rfl hR.le hU (sdiff_subset.trans hK) hg hh s
      (fun w => (analyticOrderAt h w).toNat) (fun w hw => ⟨hsR w hw, Or.inl rfl⟩) hn
      fun z hz h0 => (hsmem z).2 ⟨hz.1, h0⟩
    rw [circleIntegral.integral_radius_zero, sub_zero] at key
    rw [key, e.sum_comp (fun t : T => g t.1), Fintype.sum_sigma]
    simp [← Finset.sum_coe_sort s]

/-- A product is a polynomial in the sums of powers, so it is differentiable if they are. -/
theorem differentiableOn_prod_of_sum_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set E} {d : ℕ} {c : E → Fin d → ℂ}
    (hc : ∀ k : ℕ, DifferentiableOn ℂ (fun y => ∑ i, c y i ^ k) W) :
    DifferentiableOn ℂ (fun y => ∏ i, c y i) W := by
  have key : ∀ k, DifferentiableOn ℂ
      (fun y => MvPolynomial.aeval (c y) (MvPolynomial.esymm (Fin d) ℂ k)) W := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      have hN : ∀ y, MvPolynomial.aeval (c y) (MvPolynomial.esymm (Fin d) ℂ k) =
          (k : ℂ)⁻¹ * ((-1) ^ (k + 1) * ∑ a ∈ Finset.antidiagonal k with a.1 < k,
            (-1) ^ a.1 * MvPolynomial.aeval (c y) (MvPolynomial.esymm (Fin d) ℂ a.1) *
              ∑ i, c y i ^ a.2) := by
        intro y
        have h := congrArg (MvPolynomial.aeval (c y)) (MvPolynomial.mul_esymm_eq_sum (Fin d) ℂ k)
        simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
          MvPolynomial.psum, MvPolynomial.aeval_X] at h
        rw [← h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hk)]
      simp only [hN]
      refine DifferentiableOn.const_mul (DifferentiableOn.const_mul
        (DifferentiableOn.fun_sum fun a ha => ?_) _) _
      exact ((ih a.1 (Finset.mem_filter.1 ha).2).const_mul _).mul (hc a.2)
  refine (key d).congr fun y _ => ?_
  rw [MvPolynomial.esymm, map_sum]
  have hd := Finset.powersetCard_self (Finset.univ : Finset (Fin d))
  rw [Finset.card_fin] at hd
  simp [hd]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

/-- **Elimination of a variable.** If `q` has no zero on a circle over `y₀`, its zeros inside the
circle over the points near `y₀` are equally many, and products over them are holomorphic. -/
theorem exists_zeros_differentiableOn_prod {U : Set (B × ℂ)} (hU : IsOpen U) {q : B × ℂ → ℂ}
    (hq : DifferentiableOn ℂ q U) {y₀ : B} {r : ℝ} (hr : 0 < r)
    (hK : ∀ w ∈ closedBall (0 : ℂ) r, (y₀, w) ∈ U) (hS : ∀ w ∈ sphere (0 : ℂ) r, q (y₀, w) ≠ 0) :
    ∃ W : Set B, IsOpen W ∧ y₀ ∈ W ∧ ∃ (d : ℕ) (b : B → Fin d → ℂ),
      (∀ y ∈ W, ∀ i, ‖b y i‖ < r ∧ (y, b y i) ∈ U ∧ q (y, b y i) = 0) ∧
      (∀ y ∈ W, ∀ w ∈ closedBall (0 : ℂ) r, q (y, w) = 0 → w ∈ range (b y)) ∧
      (∀ y ∈ W, ∀ w ∈ closedBall (0 : ℂ) r,
        Nat.card {i // b y i = w} = analyticOrderAt (fun w => q (y, w)) w) ∧
      ∀ h : B × ℂ → ℂ, DifferentiableOn ℂ h U →
        DifferentiableOn ℂ (fun y => ∏ i, h (y, b y i)) W := by
  set G := U ∩ q ⁻¹' {0}ᶜ
  have hG : IsOpen G := hq.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  set W₁ : Set B := {y | (∀ w ∈ closedBall (0 : ℂ) r, (y, w) ∈ U) ∧
    ∀ w ∈ sphere (0 : ℂ) r, (y, w) ∈ G}
  have hW₁ : IsOpen W₁ := isOpen_iff_eventually.2 fun y hy =>
    ((isCompact_closedBall 0 r).eventually_forall_of_forall_eventually fun w hw =>
      hU.eventually_mem (hy.1 w hw)).and (eventually_forall_sphere hG hy.2)
  have hy₀ : y₀ ∈ W₁ := ⟨hK, fun w hw => ⟨hK w (sphere_subset_closedBall hw), hS w hw⟩⟩
  set P : (B × ℂ → ℂ) → B → ℂ := fun g y => (2 * Real.pi * Complex.I)⁻¹ *
    ∮ w in C(0, r), g (y, w) * fderiv ℂ q (y, w) (0, 1) * (q (y, w))⁻¹
  have hP : ∀ g, DifferentiableOn ℂ g U → DifferentiableOn ℂ (P g) W₁ := fun g hg y hy => by
    obtain ⟨L, hL, -⟩ := hasFDerivAt_circleIntegral_param
      (Φ := fun p => g p * fderiv ℂ q p (0, 1) * (q p)⁻¹) hG
      (((hg.fun_mul (differentiableOn_fderiv_apply hU hq (0, 1))).mono inter_subset_left).fun_mul
        ((hq.mono inter_subset_left).fun_inv fun p hp => hp.2)) hr.le hy.2
    exact (hL.differentiableAt.const_mul _).differentiableWithinAt
  have hz : ∀ y ∈ W₁, ∃ (d : ℕ) (b : Fin d → ℂ),
      (∀ i, ‖b i‖ < r ∧ (y, b i) ∈ U ∧ q (y, b i) = 0) ∧
      (∀ w ∈ closedBall (0 : ℂ) r, q (y, w) = 0 → w ∈ range b) ∧
      (∀ w ∈ closedBall (0 : ℂ) r,
        Nat.card {i // b i = w} = analyticOrderAt (fun w => q (y, w)) w) ∧
      ∀ g, DifferentiableOn ℂ g U → P g y = ∑ i, g (y, b i) := by
    intro y hy
    have hUy : IsOpen ((fun w : ℂ => (y, w)) ⁻¹' U) := hU.preimage (by fun_prop)
    have hcomp : ∀ g : B × ℂ → ℂ, DifferentiableOn ℂ g U →
        DifferentiableOn ℂ (fun w => g (y, w)) ((fun w : ℂ => (y, w)) ⁻¹' U) := fun g hg =>
      hg.comp (by fun_prop) fun w hw => hw
    obtain ⟨d, b, hb, hb', hcard, hsum⟩ := exists_fin_zeros hr hUy hy.1 (hcomp q hq)
      fun w hw => (hy.2 w hw).2
    refine ⟨d, b, fun i => ⟨(hb i).1, hy.1 _ (mem_closedBall_zero_iff.2 (hb i).1.le), (hb i).2⟩,
      hb', hcard, fun g hg => ?_⟩
    have hder : ∀ w ∈ sphere (0 : ℂ) r, deriv (fun w => q (y, w)) w = fderiv ℂ q (y, w) (0, 1) :=
      fun w hw => (((hq _ (hy.2 w hw).1).differentiableAt
        (hU.mem_nhds (hy.2 w hw).1)).hasFDerivAt.comp_hasDerivAt w
          (hasFDerivAt_prodMk_right y w).hasDerivAt).deriv
    have h1 := hsum _ (hcomp g hg)
    rw [circleIntegral.integral_congr hr.le fun w hw => by
      rw [hder w hw, div_eq_mul_inv]] at h1
    simp only [P]
    rw [h1, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero])]
  have hcard : ∀ y ∈ W₁, ∀ (d : ℕ) (b : Fin d → ℂ),
      (∀ g, DifferentiableOn ℂ g U → P g y = ∑ i, g (y, b i)) → P (fun _ => 1) y = d :=
    fun y _ d b h => by simpa using h (fun _ => 1) (differentiableOn_const 1)
  obtain ⟨d, b₀, -, -, -, hb₀⟩ := hz y₀ hy₀
  have hd := hcard y₀ hy₀ d b₀ hb₀
  refine ⟨W₁ ∩ P (fun _ => 1) ⁻¹' ball (d : ℂ) 1,
    (hP _ (differentiableOn_const 1)).continuousOn.isOpen_inter_preimage hW₁ isOpen_ball,
    ⟨hy₀, by simp [hd]⟩, d, ?_⟩
  have hz' : ∀ y ∈ W₁ ∩ P (fun _ => 1) ⁻¹' ball (d : ℂ) 1, ∃ b : Fin d → ℂ,
      (∀ i, ‖b i‖ < r ∧ (y, b i) ∈ U ∧ q (y, b i) = 0) ∧
      (∀ w ∈ closedBall (0 : ℂ) r, q (y, w) = 0 → w ∈ range b) ∧
      (∀ w ∈ closedBall (0 : ℂ) r,
        Nat.card {i // b i = w} = analyticOrderAt (fun w => q (y, w)) w) ∧
      ∀ g, DifferentiableOn ℂ g U → P g y = ∑ i, g (y, b i) := by
    rintro y ⟨hy, hyd⟩
    obtain ⟨e, b, hb⟩ := hz y hy
    have he := hcard y hy e b hb.2.2.2
    rw [mem_preimage, he, mem_ball, dist_eq_norm] at hyd
    have hed : e = d := by
      have h1 : ‖(((e : ℤ) - (d : ℤ) : ℤ) : ℂ)‖ < 1 := by simpa using hyd
      rw [Complex.norm_intCast] at h1
      have h2 : |(e : ℤ) - d| < 1 := by exact_mod_cast h1
      have h3 := Int.abs_lt_one_iff.1 h2
      omega
    subst hed
    exact ⟨b, hb⟩
  choose! b hb using hz'
  refine ⟨b, fun y hy => (hb y hy).1, fun y hy => (hb y hy).2.1, fun y hy => (hb y hy).2.2.1,
    fun h hh => ?_⟩
  refine differentiableOn_prod_of_sum_pow fun k => ?_
  exact ((hP _ (hh.pow k)).mono inter_subset_left).congr fun y hy => by
    simpa using ((hb y hy).2.2.2 _ (hh.pow k)).symm

end FurtherTheory
