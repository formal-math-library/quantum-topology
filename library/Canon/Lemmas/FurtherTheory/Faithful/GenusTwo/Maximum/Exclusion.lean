/-
No largest values near the reducible classes of the moduli space of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameLinear
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Disc
import Mathlib.Analysis.Complex.AbsMax

/-!
# No largest values near the reducible classes

If there are discs around the reducible classes of the moduli space of genus two, in homogeneous
coordinates, then the product of the absolute value of a homogeneous polynomial with the exponential
of a multiple of `Tip.kink` has no maximum near these classes.  This holds uniformly in the
polynomial, in its degree and in the complex structure.

## Main results

* `FurtherTheory.Faithful.HasDisc.eventually_lt`: the discs around the classes near the given one,
  for the complex structures near the given one.
* `FurtherTheory.Faithful.IsMovingFrame.exists_isOpen_of_hasDisc`: the maxima lie off an open set.
-/

open FlatConnection QuantumRep.SUn Filter Set Topology
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The absolute value of a polynomial at the centre of a disc is at most that at some point of the
boundary. -/
theorem exists_norm_eval_le_of_disc {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (z v : Fin m → ℂ) {r : ℝ}
    (hr : 0 < r) : ∃ s : ℂ, ‖s‖ = r ∧
      ‖MvPolynomial.eval z P‖ ≤ ‖MvPolynomial.eval (z + s • v) P‖ := by
  have h1 : Differentiable ℂ fun s : ℂ => MvPolynomial.eval (z + s • v) P := fun s =>
    DifferentiableAt.comp (g := fun z => MvPolynomial.eval z P) (f := fun s : ℂ => z + s • v) s
      (AnalyticOnNhd.eval_mvPolynomial P (z + s • v) trivial).differentiableAt (by fun_prop)
  obtain ⟨s, hs, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := r)) ⟨0, Metric.mem_ball_self hr⟩ h1.diffContOnCl
  rw [frontier_ball _ hr.ne', mem_sphere_zero_iff_norm] at hs
  refine ⟨s, hs, ?_⟩
  simpa using hmax (subset_closure (Metric.mem_ball_self hr))

variable {E : Type*} [TopologicalSpace E] {Q : QuantumModuli 2 2 0} {Z : E → Q.Total → Fin 4 → ℂ}
  {y₀ : E} {p₀ : Q.Total} {ψ : SpecialUnitaryModuli 2 2 0 → ℝ} {ζ : ℝ}

/-- **Discs around nearby classes**, for nearby complex structures: their boundaries are longer than
the growth of a function allows that is a multiple of `Tip.kink` near the given class. -/
theorem HasDisc.eventually_lt (hD : HasDisc Q (Z y₀) p₀)
    (hZ : ∀ p, ContinuousAt (fun x : E × Q.Total => Z x.1 x.2) (y₀, p)) (h0 : ∀ p, Z y₀ p ≠ 0)
    (hinj : ∀ p p' (a : ℂ), Z y₀ p' = a • Z y₀ p → Q.proj p' = Q.proj p) (hψ : Continuous ψ)
    (hζ : 0 < ζ) (hψζ : ∀ᶠ m in 𝓝 (Q.proj p₀), ψ m = ζ * Tip.kink m) :
    ∃ (v : Fin 4 → ℂ) (r : ℝ), 0 < r ∧ ∀ᶠ x in 𝓝 (y₀, p₀), ∀ s : ℂ, ‖s‖ = r → ∀ (a : ℂ) p,
      Z x.1 x.2 + s • v = a • Z x.1 p → ‖a‖ < Real.exp (ψ (Q.proj p) - ψ (Q.proj x.2)) := by
  have hZ₀ : Continuous (Z y₀) := continuous_iff_continuousAt.2 fun p =>
    (hZ p).comp (Continuous.prodMk_right y₀).continuousAt
  have hpr : Continuous Q.proj := Q.isQuotientMap_proj.continuous
  obtain ⟨v, hv⟩ := hD ζ hζ
  obtain ⟨N, hN, hNo, hN₀⟩ := eventually_nhds_iff.1 hψζ
  -- the points far from the given one are not on small discs
  set S : Set (Fin 4 → ℂ) := (fun q : ℂ × Q.Total => q.1 • Z y₀ q.2) '' (univ ×ˢ (Q.proj ⁻¹' N)ᶜ)
  have hS : IsClosed S := isClosedMap_smul hZ₀ h0 _
    (isClosed_univ.prod (hNo.preimage hpr).isClosed_compl)
  have hpS : Z y₀ p₀ ∉ S := by
    rintro ⟨⟨a, p⟩, ⟨-, hp⟩, he⟩
    exact hp (by rwa [mem_preimage, ← hinj p p₀ a he.symm])
  have hs : Tendsto (fun s : ℂ => Z y₀ p₀ + s • v) (𝓝 0) (𝓝 (Z y₀ p₀)) := by
    have h1 : Continuous fun s : ℂ => Z y₀ p₀ + s • v := by fun_prop
    simpa using h1.tendsto 0
  obtain ⟨δ, hδ, hδS⟩ := Metric.eventually_nhds_iff_ball.1
    (hs.eventually (hS.isOpen_compl.mem_nhds hpS))
  obtain ⟨r, hrv, hr, hrδ⟩ := (hv.and (Ioo_mem_nhdsGT hδ)).exists
  have key : ∀ s : ℂ, ‖s‖ = r → ∀ (a : ℂ) p, Z y₀ p₀ + s • v = a • Z y₀ p →
      ‖a‖ < Real.exp (ψ (Q.proj p) - ψ (Q.proj p₀)) := fun s hsr a p hp => by
    have hpN : Q.proj p ∈ N := by
      by_contra hpN
      exact hδS s (by rwa [mem_ball_zero_iff, hsr]) ⟨(a, p), ⟨mem_univ _, hpN⟩, hp.symm⟩
    rw [hN _ hpN, hN _ hN₀, ← mul_sub]
    exact hrv s hsr a p hp
  refine ⟨v, r, hr, ?_⟩
  -- the multiples are bounded
  obtain ⟨δ', hδ', hδZ⟩ := exists_le_norm hZ₀ h0
  have h1 : ∀ᶠ x in 𝓝 (y₀, p₀), ∀ p ∈ (univ : Set Q.Total), δ' / 2 < ‖Z x.1 p‖ :=
    isCompact_univ.eventually_forall_of_forall_eventually fun p _ => by
      have h2 : ContinuousAt (fun x : (E × Q.Total) × Q.Total => Z x.1.1 x.2) ((y₀, p₀), p) :=
        ContinuousAt.comp (g := fun x : E × Q.Total => Z x.1 x.2)
          (f := fun x : (E × Q.Total) × Q.Total => (x.1.1, x.2)) (hZ p) (by fun_prop)
      exact h2.norm.eventually_const_lt ((half_lt_self hδ').trans_le (hδZ p))
  set R := ‖Z y₀ p₀‖ + 1 + r * ‖v‖
  have h2 : ∀ᶠ x in 𝓝 (y₀, p₀), ‖Z x.1 x.2‖ < ‖Z y₀ p₀‖ + 1 :=
    (hZ p₀).norm.eventually_lt_const (lt_add_one _)
  have h3 : ∀ᶠ x in 𝓝 (y₀, p₀), ∀ q ∈ Metric.sphere (0 : ℂ) r ×ˢ Metric.closedBall (0 : ℂ)
      (R / (δ' / 2)) ×ˢ (univ : Set Q.Total), Z x.1 x.2 + q.1 • v = q.2.1 • Z x.1 q.2.2 →
        ‖q.2.1‖ < Real.exp (ψ (Q.proj q.2.2) - ψ (Q.proj x.2)) := by
    refine IsCompact.eventually_forall_of_forall_eventually ((isCompact_sphere _ _).prod
      ((isCompact_closedBall _ _).prod isCompact_univ)) fun q hq => ?_
    have hc : ∀ p : Q.Total, ContinuousAt (fun x : (E × Q.Total) × ℂ × ℂ × Q.Total =>
        Z x.1.1 x.1.2) ((y₀, p₀), q) := fun p =>
      ContinuousAt.comp (g := fun x : E × Q.Total => Z x.1 x.2)
        (f := fun x : (E × Q.Total) × ℂ × ℂ × Q.Total => x.1) (hZ p₀) (by fun_prop)
    have hc' : ContinuousAt (fun x : (E × Q.Total) × ℂ × ℂ × Q.Total => Z x.1.1 x.2.2.2)
        ((y₀, p₀), q) :=
      ContinuousAt.comp (g := fun x : E × Q.Total => Z x.1 x.2)
        (f := fun x : (E × Q.Total) × ℂ × ℂ × Q.Total => (x.1.1, x.2.2.2)) (hZ q.2.2) (by fun_prop)
    by_cases he : Z y₀ p₀ + q.1 • v = q.2.1 • Z y₀ q.2.2
    · have h4 : ContinuousAt (fun x : (E × Q.Total) × ℂ × ℂ × Q.Total => ‖x.2.2.1‖)
          ((y₀, p₀), q) := by fun_prop
      have h5 : ContinuousAt (fun x : (E × Q.Total) × ℂ × ℂ × Q.Total =>
          Real.exp (ψ (Q.proj x.2.2.2) - ψ (Q.proj x.1.2))) ((y₀, p₀), q) := by fun_prop
      exact (h4.eventually_lt h5 (key _ (by simpa using hq.1) _ _ he)).mono fun x hx _ => hx
    · have h4 : ContinuousAt (fun x : (E × Q.Total) × ℂ × ℂ × Q.Total =>
          Z x.1.1 x.1.2 + x.2.1 • v - x.2.2.1 • Z x.1.1 x.2.2.2) ((y₀, p₀), q) := by
        have := hc p₀
        fun_prop
      exact (h4.eventually_ne (sub_ne_zero.2 he)).mono fun x hx h => absurd (sub_eq_zero.2 h) hx
  filter_upwards [h1, h2, h3] with x h4 h5 h6 s hs a p hp
  refine h6 (s, a, p) ⟨by simpa using hs, ?_, trivial⟩ hp
  rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)]
  have h7 := congrArg norm hp
  rw [norm_smul] at h7
  calc ‖a‖ * (δ' / 2) ≤ ‖a‖ * ‖Z x.1 p‖ :=
        mul_le_mul_of_nonneg_left (h4 p trivial).le (norm_nonneg _)
    _ = ‖Z x.1 x.2 + s • v‖ := h7.symm
    _ ≤ ‖Z x.1 x.2‖ + ‖s • v‖ := norm_add_le _ _
    _ ≤ R := by
      rw [norm_smul, hs]
      linarith

/-- **No largest values near a reducible class**: the product of the absolute value of a homogeneous
polynomial with the exponential of a function that is a multiple of `Tip.kink` near a class around
which there are discs has no maximum near this class. -/
theorem HasDisc.eventually_eval_eq_zero (hD : HasDisc Q (Z y₀) p₀)
    (hZ : ∀ p, ContinuousAt (fun x : E × Q.Total => Z x.1 x.2) (y₀, p)) (h0 : ∀ p, Z y₀ p ≠ 0)
    (hinj : ∀ p p' (a : ℂ), Z y₀ p' = a • Z y₀ p → Q.proj p' = Q.proj p) (hψ : Continuous ψ)
    (hζ : 0 < ζ) (hψζ : ∀ᶠ m in 𝓝 (Q.proj p₀), ψ m = ζ * Tip.kink m) :
    ∀ᶠ x in 𝓝 (y₀, p₀), (∀ z, ∃ (a : ℂ) (p : Q.Total), z = a • Z x.1 p) → ∀ k : ℕ+,
      ∀ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous k →
        (∀ p, ‖MvPolynomial.eval (Z x.1 p) P‖ * Real.exp (k * ψ (Q.proj p)) ≤
          ‖MvPolynomial.eval (Z x.1 x.2) P‖ * Real.exp (k * ψ (Q.proj x.2))) →
        MvPolynomial.eval (Z x.1 x.2) P = 0 := by
  obtain ⟨v, r, hr, h⟩ := hD.eventually_lt hZ h0 hinj hψ hζ hψζ
  filter_upwards [h] with x hx hsurj k P hP hmax
  obtain ⟨s, hs, hle⟩ := exists_norm_eval_le_of_disc P (Z x.1 x.2) v hr
  obtain ⟨a, p, hap⟩ := hsurj (Z x.1 x.2 + s • v)
  have h1 := hx s hs a p hap
  rw [hap, eval_smul_of_isHomogeneous hP, norm_mul, norm_pow] at hle
  by_contra hne
  have h2 : 0 < ‖MvPolynomial.eval (Z x.1 x.2) P‖ := norm_pos_iff.2 hne
  have h3 : ‖a‖ ^ (k : ℕ) < Real.exp (k * (ψ (Q.proj p) - ψ (Q.proj x.2))) := by
    rw [Real.exp_nat_mul]
    exact pow_lt_pow_left₀ h1 (norm_nonneg a) k.ne_zero
  have h4 : 0 < ‖MvPolynomial.eval (Z x.1 p) P‖ := by
    by_contra h4
    rw [le_antisymm (not_lt.1 h4) (norm_nonneg _), mul_zero] at hle
    exact hle.not_gt h2
  have h5 := (hle.trans_lt (mul_lt_mul_of_pos_right h3 h4)).trans_eq (mul_comm _ _)
  have h6 := hmax p
  have h7 := mul_lt_mul_of_pos_right h5 (Real.exp_pos (k * ψ (Q.proj x.2)))
  rw [mul_assoc, ← Real.exp_add, mul_sub, sub_add_cancel] at h7
  exact h6.not_gt h7

/-- **The largest values lie off the reducible classes**: if there are discs around all reducible
classes for one complex structure, then the products of the absolute values of homogeneous
polynomials with the exponentials of a function that is near the reducible classes a multiple of
`Tip.kink` have no maxima in an open set that contains these classes, for all complex structures
near the given one. -/
theorem IsMovingFrame.exists_isOpen_of_hasDisc {N : ℕ} [Nonempty (IrrTotal Q)]
    {C : TeichmullerCoordinates 2 N} {W : Set (EuclideanSpace ℝ (Fin N))}
    {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ} (hZ : IsMovingFrame Q C W Z)
    (hP : ∀ h hh, Nonempty (ProjectiveFrame Q h hh 4)) {y₀ : EuclideanSpace ℝ (Fin N)}
    (hy₀ : y₀ ∈ W) (hD : ∀ p, Q.proj p ∉ irreducibleModuli 2 2 0 → HasDisc Q (Z y₀) p)
    (hψ : Continuous ψ) (hζ : 0 < ζ)
    (hψζ : ∀ m ∉ irreducibleModuli 2 2 0, ∀ᶠ m' in 𝓝 m, ψ m' = ζ * Tip.kink m') :
    ∃ O : Set (SpecialUnitaryModuli 2 2 0), IsOpen O ∧ (irreducibleModuli 2 2 0)ᶜ ⊆ O ∧
      ∀ᶠ y in 𝓝 y₀, ∀ k : ℕ+, ∀ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous k → ∀ p, Q.proj p ∈ O →
        (∀ p', ‖MvPolynomial.eval (Z y p') P‖ * Real.exp (k * ψ (Q.proj p')) ≤
          ‖MvPolynomial.eval (Z y p) P‖ * Real.exp (k * ψ (Q.proj p))) →
        MvPolynomial.eval (Z y p) P = 0 := by
  have := t2Space_moduli (g := 2) (n := 2) (d := 0)
  have hpr : Continuous Q.proj := Q.isQuotientMap_proj.continuous
  have hR : IsCompact (Q.proj ⁻¹' (irreducibleModuli 2 2 0)ᶜ) :=
    (isOpen_irreducibleModuli.isClosed_compl.preimage hpr).isCompact
  have h1 : ∀ᶠ x in 𝓝ˢ ({y₀} ×ˢ (Q.proj ⁻¹' (irreducibleModuli 2 2 0)ᶜ)), ∀ k : ℕ+,
      ∀ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous k →
        (∀ p, ‖MvPolynomial.eval (Z x.1 p) P‖ * Real.exp (k * ψ (Q.proj p)) ≤
          ‖MvPolynomial.eval (Z x.1 x.2) P‖ * Real.exp (k * ψ (Q.proj x.2))) →
        MvPolynomial.eval (Z x.1 x.2) P = 0 := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    obtain ⟨rfl, hx⟩ : x.1 = y₀ ∧ Q.proj x.2 ∉ irreducibleModuli 2 2 0 := hx
    have h2 : ∀ᶠ x in 𝓝 x, x.1 ∈ W := continuous_fst.continuousAt.eventually_mem
      (hZ.isOpen.mem_nhds hy₀)
    filter_upwards [h2, (hD x.2 hx).eventually_eval_eq_zero (Z := Z) (fun p =>
      hZ.continuousOn_frame.continuousAt (prod_mem_nhds (hZ.isOpen.mem_nhds hy₀) univ_mem))
        (hZ.ne_zero _ hy₀) (fun p p' a h => hZ.proj_eq _ hy₀ p p' a h) hψ hζ (hψζ _ hx)] with
      x hxW h3
    obtain ⟨F, hF⟩ := hZ.exists_projectiveFrame rfl hxW (hP _ _).some
    exact h3 fun z => hF ▸ F.exists_eq_smul rfl z
  rw [isCompact_singleton.nhdsSet_prod_eq hR, nhdsSet_singleton] at h1
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 h1
  obtain ⟨V, hVo, hRV, hV⟩ := eventually_nhdsSet_iff_exists.1 hB
  refine ⟨(Q.proj '' Vᶜ)ᶜ, (hVo.isClosed_compl.isCompact.image hpr).isClosed.isOpen_compl,
    fun m hm hm' => ?_, hA.mono fun y hy k P hP p hp => hAB hy (hV p ?_) k P hP⟩
  · obtain ⟨p, hp, rfl⟩ := hm'
    exact hp (hRV hm)
  · by_contra h
    exact hp ⟨p, h, rfl⟩

end FurtherTheory.Faithful

end
