/-
The modes of a section along a disc that count in its obstructions.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Disc
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.AnnulusLaurent
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneTangent
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The tail of a section along a disc

A holomorphic section over the punctured disc is the sum of one that extends to the disc and one
that is holomorphic outside a smaller disc.  The tangent spaces of the brane are totally real, so
the modes of low degree of the second part are completed by their reflection to a section with
tangent boundary values.  In the obstructions of the disc only finitely many modes are left.

## Main results

* `FurtherNotions.TorusKnotBrane.tail_mem`: a section without modes of high degree is trivial.
* `FurtherNotions.TorusKnotBrane.exists_sub_modeSection_mem`: finitely many modes are left.
-/

noncomputable section

namespace FurtherNotions.TorusKnotBrane

open Complex ComplexConjugate Metric GromovWitten.TorusKnotBrane

/-- A power series with geometrically bounded coefficients is holomorphic. -/
theorem differentiableOn_tsum_mul_pow {p : ℕ → ℂ} {C ρ : ℝ} (hρ : 0 < ρ)
    (hp : ∀ m, ‖p m‖ ≤ C * ρ ^ m) :
    DifferentiableOn ℂ (fun w => ∑' m, p m * w ^ m) (ball 0 ρ⁻¹) := by
  intro w hw
  obtain ⟨r, hr, hr'⟩ := exists_between (mem_ball_zero_iff.1 hw)
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hr.le
  have hρr : ρ * r < 1 := by
    rw [← mul_inv_cancel₀ hρ.ne']
    exact mul_lt_mul_of_pos_left hr' hρ
  refine ((differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one (by positivity) hρr).mul_left C) (fun m =>
    (differentiableOn_id.pow m).const_mul (p m)) isOpen_ball fun m v hv => ?_).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr))).differentiableWithinAt
  change ‖p m * v ^ m‖ ≤ _
  rw [norm_mul, mul_pow, ← mul_assoc, norm_pow]
  exact mul_le_mul (hp m) (pow_le_pow_left₀ (norm_nonneg v) (mem_ball_zero_iff.1 hv).le m)
    (by positivity) ((norm_nonneg _).trans (hp m))

/-- **The Laurent splitting** of a function on the punctured disc: a function on the disc and one
on the outside of a smaller disc. -/
theorem exists_laurent_split {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ puncturedDisc) :
    ∃ A b : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 1) ∧ DifferentiableOn ℂ b (ball 0 4) ∧
      ∀ t ∈ puncturedDisc, 1 / 4 < ‖t‖ → φ t = A t + t⁻¹ * b t⁻¹ := by
  have ho : IsOpen puncturedDisc := isOpen_ball.sdiff isClosed_singleton
  have hmem {t : ℂ} : t ∈ puncturedDisc ↔ ‖t‖ < 1 ∧ t ≠ 0 := by simp [puncturedDisc]
  obtain ⟨p, q, C, hq, hp, h⟩ := FarTopology.ConformalBlocks.exists_hasSum_annulus (φ := φ)
    (ρ₁ := 1 / 4) (ρ₂ := 3 / 4) (by norm_num) (by norm_num) fun w h1 h2 =>
      hφ.differentiableAt (ho.mem_nhds (hmem.2 ⟨h2.trans_lt (by norm_num),
        norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h1)⟩))
  set a : ℂ → ℂ := fun t => ∑' n, q n * t ^ n
  set b : ℂ → ℂ := fun t => ∑' n, p n * t ^ n
  have ha : DifferentiableOn ℂ a (ball 0 (3 / 4)) := by
    have := differentiableOn_tsum_mul_pow (p := q) (C := C) (ρ := (3 / 4)⁻¹) (by norm_num)
      fun m => by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hq m
    rwa [inv_inv] at this
  have hb : DifferentiableOn ℂ b (ball 0 4) := by
    have := differentiableOn_tsum_mul_pow (p := p) (C := C * (1 / 4)) (ρ := 1 / 4) (by norm_num)
      fun m => by
        rw [mul_assoc, ← pow_succ']
        exact hp m
    norm_num at this
    exact this
  have hab {t : ℂ} (h1 : 1 / 4 < ‖t‖) (h2 : ‖t‖ < 3 / 4) : φ t = a t + t⁻¹ * b t⁻¹ := by
    obtain ⟨A, B, hA, hB, hAB⟩ := h t h1 h2
    rw [hAB, ← hA.tsum_eq, ← hB.tsum_eq, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun m => by ring
  refine ⟨fun t => if ‖t‖ < 1 / 2 then a t else φ t - t⁻¹ * b t⁻¹, b, fun t ht => ?_, hb,
    fun t ht h1 => ?_⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_or_ge ‖t‖ (3 / 4) with h1 | h1
    · refine (ha.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)] with v hv
      split_ifs with h2
      · rfl
      · rw [hab (lt_of_lt_of_le (by norm_num) (not_lt.1 h2)) (mem_ball_zero_iff.1 hv)]
        ring
    · have h2 : t ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h1)
      have h3 : DifferentiableAt ℂ (fun t => φ t - t⁻¹ * b t⁻¹) t := by
        refine (hφ.differentiableAt (ho.mem_nhds (hmem.2 ⟨mem_ball_zero_iff.1 ht, h2⟩))).sub
          ((differentiableAt_inv h2).mul (DifferentiableAt.comp t (hb.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ?_))) (differentiableAt_inv h2)))
        rw [norm_inv]
        exact lt_of_le_of_lt (inv_anti₀ (by norm_num) h1) (by norm_num)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt
        (lt_of_lt_of_le (by norm_num) h1 : 1 / 2 < ‖t‖)] with v hv
      exact if_neg hv.not_gt
  · dsimp only
    split_ifs with h2
    · exact hab h1 (h2.trans (by norm_num))
    · ring

/-- Taylor's formula with a holomorphic remainder. -/
theorem exists_taylor {b : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hb : DifferentiableOn ℂ b (ball 0 R))
    (M : ℕ) : ∃ (c : ℕ → ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 R) ∧
      ∀ w, b w = ∑ m ∈ Finset.range M, c m * w ^ m + w ^ M * g w := by
  induction M with
  | zero => exact ⟨0, b, hb, fun w => by simp⟩
  | succ M ih =>
    obtain ⟨c, g, hg, h⟩ := ih
    refine ⟨fun m => if m < M then c m else g 0, dslope g 0,
      (differentiableOn_dslope (ball_mem_nhds 0 hR)).2 hg, fun w => ?_⟩
    have h1 := sub_smul_dslope g 0 w
    rw [sub_zero, smul_eq_mul] at h1
    have h2 : ∑ m ∈ Finset.range M, (if m < M then c m else g 0) * w ^ m =
        ∑ m ∈ Finset.range M, c m * w ^ m :=
      Finset.sum_congr rfl fun m hm => by rw [if_pos (Finset.mem_range.1 hm)]
    rw [h, Finset.sum_range_succ, h2]
    simp only [lt_irrefl, if_false]
    linear_combination -w ^ M * h1


/-- The tangent space at `(1, 1, 0)` is totally real: it is fixed by an antilinear involution, and
the sum of a vector and its image is tangent. -/
theorem exists_reflection {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) :
    ∃ M : Fin 3 → Fin 3 → ℝ, ∀ v : Fin 3 → ℂ,
      (fun i => v i + ∑ l, M i l * conj (v l)) ∈ braneTangent P Q ε ![1, 1, 0] := by
  obtain ⟨κ₀, h0, κ₁, h1, h⟩ := exists_mem_braneTangent_iff hP hQ ε
  have hD : (P : ℝ) ^ 2 + Q ^ 2 + κ₀ * κ₁ ≠ 0 := by positivity
  set D := (P : ℝ) ^ 2 + Q ^ 2 + κ₀ * κ₁ with hD'
  refine ⟨![![-1 + 2 * P ^ 2 / D, -(2 * P * Q / D), -(2 * P * κ₁ / D)],
    ![-(2 * P * Q / D), -1 + 2 * Q ^ 2 / D, 2 * Q * κ₁ / D],
    ![-(2 * P * κ₀ / D), 2 * Q * κ₀ / D, -1 + 2 * κ₀ * κ₁ / D]], fun v => (h _).2 ⟨?_, ?_, ?_⟩⟩
  · simp only [Fin.sum_univ_three, add_re, re_ofReal_mul, conj_re]
    simp
    field_simp
    ring
  · simp only [Fin.sum_univ_three, add_re, re_ofReal_mul, conj_re]
    simp
    field_simp
    ring
  · simp only [Fin.sum_univ_three, add_im, im_ofReal_mul, conj_im]
    simp
    field_simp
    rw [hD']
    ring

/-- The exponents with which the circle acts on the coordinates along a disc of winding `μ`. -/
def discWeight (P Q μ : ℕ) : Fin 3 → ℤ :=
  ![Q * μ, P * μ, -((P + Q) * μ)]

/-- The punctured disc in terms of the norm. -/
theorem mem_puncturedDisc {t : ℂ} : t ∈ puncturedDisc ↔ ‖t‖ < 1 ∧ t ≠ 0 := by
  simp [puncturedDisc]

/-- The punctured disc is open. -/
theorem isOpen_puncturedDisc : IsOpen puncturedDisc :=
  isOpen_ball.sdiff isClosed_singleton

/-- The section over the punctured disc given by a holomorphic function. -/
def sectionOf (F : ℂ → Fin 3 → ℂ) (hF : DifferentiableOn ℂ F puncturedDisc) : puncturedSections :=
  ⟨puncturedDisc.indicator F, hF.congr fun _ h => Set.indicator_of_mem h F,
    fun _ h => Set.indicator_of_notMem h F⟩

/-- The values of a section given by a function. -/
theorem sectionOf_apply {F : ℂ → Fin 3 → ℂ} (hF : DifferentiableOn ℂ F puncturedDisc) {t : ℂ}
    (ht : t ∈ puncturedDisc) : (sectionOf F hF).1 t = F t :=
  Set.indicator_of_mem ht F

/-- The action of the circle on the coordinates along a disc of winding `μ`. -/
theorem rotation_pow_apply (P Q μ : ℕ) (a : Circle) (v : Fin 3 → ℂ) (i : Fin 3) :
    GromovWitten.TorusKnotBrane.rotation P Q (a ^ μ) v i = (a : ℂ) ^ discWeight P Q μ i * v i := by
  rw [GromovWitten.TorusKnotBrane.rotation, Circle.smul_def, Circle.coe_zpow, Circle.coe_pow,
    ← zpow_natCast, ← zpow_mul, smul_eq_mul]
  congr 2
  fin_cases i <;> simp [discWeight] <;> ring

/-- The tangent space at a point of the boundary of the disc. -/
theorem mem_braneTangent_discMap {P Q μ : ℕ} {ε : ℝ} {z : Circle} {v : Fin 3 → ℂ}
    (hv : v ∈ braneTangent P Q ε ![1, 1, 0]) :
    (fun i => (z : ℂ) ^ discWeight P Q μ i * v i) ∈ braneTangent P Q ε (discMap P Q μ z) := by
  have h := rotation_mem_tangent (z ^ μ) hv
  have h1 : discMap P Q μ 1 = ![1, 1, 0] := by simp [discMap]
  rw [← h1, rotation_discMap, mul_one] at h
  convert h using 1
  ext i
  rw [rotation_pow_apply]

/-- **The tail of a section is trivial in `H¹`**: a section whose modes have degree at most
`-(P + Q)μ` is the sum of one that extends to the interior and one with tangent boundary values. -/
theorem tail_mem {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) {g : Fin 3 → ℂ → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) (ball 0 4)) (s : puncturedSections)
    (hs : ∀ t ∈ puncturedDisc, 1 / 4 < ‖t‖ → ∀ i,
      s.1 t i = t ^ (discWeight P Q μ i - (P + Q) * μ) * g i t⁻¹) :
    s ∈ (interiorSections P Q μ).toSubmodule ⊔ (boundarySections P Q ε μ).toSubmodule := by
  obtain ⟨M, hM⟩ := exists_reflection hP hQ ε
  set e : Fin 3 → ℕ := ![Q * μ + (P + Q) * μ, P * μ + (P + Q) * μ, 0] with he
  have he' (i : Fin 3) : (e i : ℤ) = discWeight P Q μ i + (P + Q) * μ := by
    fin_cases i <;> simp [he, discWeight]
  set U : ℂ → Fin 3 → ℂ := fun t i => t ^ e i * ∑ l, M i l * conj (g l (conj t)) with hU
  have hU' : DifferentiableOn ℂ U (ball 0 4) := by
    have h1 (l : Fin 3) : DifferentiableOn ℂ (fun t => conj (g l (conj t))) (ball 0 4) :=
      fun t ht => by
        have h2 : conj t ∈ ball (0 : ℂ) 4 := by simpa using ht
        have h3 := ((hg l).differentiableAt (isOpen_ball.mem_nhds h2)).conj_conj
        rw [Complex.conj_conj] at h3
        exact h3.differentiableWithinAt
    exact differentiableOn_pi.2 fun i => (differentiableOn_id.pow (e i)).mul
      (DifferentiableOn.fun_sum fun l _ => (h1 l).const_mul (M i l : ℂ))
  have hball : puncturedDisc ⊆ ball 0 4 := fun t ht =>
    mem_ball_zero_iff.2 ((mem_puncturedDisc.1 ht).1.trans (by norm_num))
  let u := sectionOf U (hU'.mono hball)
  have hu : u ∈ (interiorSections P Q μ).toSubmodule :=
    ⟨U, hU'.mono (ball_subset_ball (by norm_num)), fun t ht => sectionOf_apply _ ht⟩
  let F : ℂ → Fin 3 → ℂ := fun t => if ‖t‖ < 1 / 2 then (s + u).1 t else fun i =>
    t ^ (discWeight P Q μ i - (P + Q) * μ) * g i t⁻¹ + U t i
  have hF (t : ℂ) (ht : t ∈ puncturedDisc) : (s + u).1 t = F t := by
    simp only [F]
    split_ifs with h1
    · rfl
    · ext i
      rw [← hs t ht (lt_of_lt_of_le (by norm_num) (not_lt.1 h1))]
      exact congrArg (s.1 t i + ·) (congrFun (sectionOf_apply _ ht) i)
  have hsu : s + u ∈ (boundarySections P Q ε μ).toSubmodule := by
    refine ⟨F, ?_, fun t ht => hF t ht, ?_⟩
    · rintro t ⟨ht, ht0⟩
      rw [Set.mem_singleton_iff] at ht0
      rcases lt_or_ge ‖t‖ 1 with h1 | h1
      · have h2 := mem_puncturedDisc.2 ⟨h1, ht0⟩
        have h3 := ((s + u).2.1.differentiableAt (isOpen_puncturedDisc.mem_nhds h2)).continuousAt
        refine (h3.congr ?_).continuousWithinAt
        filter_upwards [isOpen_puncturedDisc.mem_nhds h2] with v hv
        exact hF v hv
      · have h2 : ‖t⁻¹‖ < 4 := by
          rw [norm_inv]
          exact (inv_le_one_of_one_le₀ h1).trans_lt (by norm_num)
        have h3 : ContinuousAt (fun t i =>
            t ^ (discWeight P Q μ i - (P + Q) * μ) * g i t⁻¹ + U t i) t := by
          have h4 : t ∈ ball (0 : ℂ) 4 :=
            mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 ht).trans_lt (by norm_num))
          refine continuousAt_pi.2 fun i => ((continuousAt_zpow₀ t _ (Or.inl ht0)).mul
            (ContinuousAt.comp (f := fun t => t⁻¹) ?_ (continuousAt_inv₀ ht0))).add
              (continuousAt_pi.1 (hU'.differentiableAt (isOpen_ball.mem_nhds h4)).continuousAt i)
          exact ((hg i).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2))).continuousAt
        refine (h3.congr ?_).continuousWithinAt
        filter_upwards [continuous_norm.continuousAt.eventually_const_lt
          (lt_of_lt_of_le (by norm_num) h1 : 1 / 2 < ‖t‖)] with v hv
        exact (if_neg hv.not_gt).symm
    · intro z
      have h1 : F z = fun i => (z : ℂ) ^ discWeight P Q μ i *
          ((z : ℂ) ^ (-((P + Q) * μ) : ℤ) * g i (z : ℂ)⁻¹ +
            ∑ l, M i l * conj ((z : ℂ) ^ (-((P + Q) * μ) : ℤ) * g l (z : ℂ)⁻¹)) := by
        have h2 : conj (z : ℂ) = (z : ℂ)⁻¹ := by rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
        have h3 (l : Fin 3) : conj ((z : ℂ) ^ (-((P + Q) * μ) : ℤ) * g l (z : ℂ)⁻¹) =
            (z : ℂ) ^ ((P + Q) * μ : ℤ) * conj (g l (conj z)) := by
          rw [map_mul, map_zpow₀, h2, inv_zpow', neg_neg]
        ext i
        have h4 : ¬‖(z : ℂ)‖ < 1 / 2 := by rw [Circle.norm_coe]; norm_num
        simp only [F, h4, if_false, hU, h3]
        rw [← zpow_natCast, he', sub_eq_add_neg, zpow_add₀ z.coe_ne_zero, zpow_add₀ z.coe_ne_zero,
          mul_add, mul_assoc, mul_assoc, Finset.mul_sum]
        congr 3
        ext l
        ring
      rw [h1]
      exact mem_braneTangent_discMap (hM _)
  have := Submodule.sub_mem _ (Submodule.mem_sup_right hsu) (Submodule.mem_sup_left hu)
  rwa [add_sub_cancel_right] at this


/-- The section with the given modes between `-(P + Q)μ` and `(P + Q)μ`. -/
def modeSection (P Q μ : ℕ) (c : Fin 3 → ℤ → ℂ) : puncturedSections :=
  sectionOf (fun t i => ∑ k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ),
    c i k * t ^ (k + discWeight P Q μ i)) <| differentiableOn_pi.2 fun i =>
      DifferentiableOn.fun_sum fun k _ => ((differentiableOn_id.zpow (m := k + discWeight P Q μ i)
        (Or.inl fun _ ht => (mem_puncturedDisc.1 ht).2)).const_mul (c i k))

/-- The values of a section given by its modes. -/
theorem modeSection_apply {P Q μ : ℕ} (c : Fin 3 → ℤ → ℂ) {t : ℂ} (ht : t ∈ puncturedDisc)
    (i : Fin 3) : (modeSection P Q μ c).1 t i =
      ∑ k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ), c i k * t ^ (k + discWeight P Q μ i) :=
  congrFun (sectionOf_apply _ ht) i

/-- A polynomial in `t⁻¹` without constant term, written by modes shifted by `w`. -/
theorem sum_range_eq_sum_modes (c : ℕ → ℂ) {N w : ℤ} (h1 : -N ≤ w) (h2 : w < N) (t : ℂ) :
    ∑ k ∈ Finset.Ioo (-N) N, (if k + w < 0 then c (-(k + w) - 1).toNat else 0) * t ^ (k + w) =
      t⁻¹ * ∑ m ∈ Finset.range (N - 1 - w).toNat, c m * t⁻¹ ^ m := by
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_nbij' (fun k => (-(k + w) - 1).toNat) (fun m => -(m : ℤ) - 1 - w) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hk ⊢
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hm ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hk
    omega
  · intro m hm
    simp only [Finset.mem_range] at hm
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hk
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := -(k + w) - 1) (by omega)
    rw [hm, Int.toNat_natCast, show k + w = -((m + 1 : ℕ) : ℤ) by push_cast; omega, zpow_neg,
      zpow_natCast, pow_succ, mul_inv, inv_pow]
    ring

/-- **Only finitely many modes of a section count in `H¹`.** -/
theorem exists_sub_modeSection_mem {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)
    (s : puncturedSections) :
    ∃ c : Fin 3 → ℤ → ℂ, s - modeSection P Q μ c ∈
      (interiorSections P Q μ).toSubmodule ⊔ (boundarySections P Q ε μ).toSubmodule := by
  have hw (i : Fin 3) : -((P + Q) * μ : ℤ) ≤ discWeight P Q μ i ∧
      discWeight P Q μ i < (P + Q) * μ := by
    have h1 : (0 : ℤ) < P * μ := by positivity
    have h2 : (0 : ℤ) < Q * μ := by positivity
    fin_cases i <;> simp [discWeight] <;> try constructor
    all_goals linarith
  have hs (i : Fin 3) : DifferentiableOn ℂ (fun t => s.1 t i) puncturedDisc :=
    differentiableOn_pi.1 s.2.1 i
  choose A b hA hb hAb using fun i => exists_laurent_split (hs i)
  choose c g hg hcg using fun i => exists_taylor (by norm_num : (0 : ℝ) < 4) (hb i)
    ((P + Q) * μ - 1 - discWeight P Q μ i).toNat
  have hA' : DifferentiableOn ℂ (fun t i => A i t) (ball 0 1) := differentiableOn_pi.2 hA
  let a := sectionOf (fun t i => A i t) (hA'.mono Set.sdiff_subset)
  have ha : a ∈ (interiorSections P Q μ).toSubmodule :=
    ⟨_, hA', fun t ht => sectionOf_apply _ ht⟩
  let f := modeSection P Q μ fun i k =>
    if k + discWeight P Q μ i < 0 then c i (-(k + discWeight P Q μ i) - 1).toNat else 0
  refine ⟨_, (?_ : s - f ∈ _)⟩
  have h1 : s - f - a ∈ (interiorSections P Q μ).toSubmodule ⊔
      (boundarySections P Q ε μ).toSubmodule := by
    refine tail_mem hP hQ ε hg _ fun t ht h2 i => ?_
    have h3 : (s - f - a).1 t i = s.1 t i - f.1 t i - a.1 t i := rfl
    have h4 : a.1 t i = A i t := congrFun (sectionOf_apply _ ht) i
    rw [h3, h4, modeSection_apply _ ht, sum_range_eq_sum_modes (c i) (hw i).1 (hw i).2 t,
      hAb i t ht h2, hcg]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
      (a := (P + Q) * μ - 1 - discWeight P Q μ i) (by linarith [(hw i).2])
    rw [hm, Int.toNat_natCast, show discWeight P Q μ i - (P + Q) * μ = -((m + 1 : ℕ) : ℤ) by
      push_cast; linarith, zpow_neg, zpow_natCast, pow_succ, mul_inv, inv_pow]
    ring
  have := Submodule.add_mem _ h1 (Submodule.mem_sup_left ha)
  rwa [sub_add_cancel] at this

end FurtherNotions.TorusKnotBrane
