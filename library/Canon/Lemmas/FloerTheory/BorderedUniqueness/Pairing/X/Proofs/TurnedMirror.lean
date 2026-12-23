/-
The reflection of the disc that follows the turn of a boundary circle.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.Arcs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Mirror
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.Seam

/-!
# The turned reflection

The disc read through the times of a boundary circle with the ends in the diagonal directions goes
to the disc of the chart of a code by a reflection that keeps ends and corners in place, and this
reflection is a deformation of the round one.

## Main results

* `FloerTheory.BorderedUniqueness.exists_turnedMirror`: the reflection and its deformation.
-/

open scoped Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (directions)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {turn : ℝ → ℝ}

/-- **The reflection along a turn, deformed into the round one.** -/
theorem exists_turnedMirror (ht : AnalyticBorderedDiagram.IsTurn directions turn) :
    ∃ A : ℝ → ℂ → ℂ,
      ContinuousOn (Function.uncurry A) (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, InjOn (A t) (closedBall 0 1) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, ‖A t z‖ = ‖z‖) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, A 1 z = mirror z) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, A 0 ((r : ℂ) * timeDir τ) =
        (r : ℂ) * Complex.exp (((turn τ + π / 4 : ℝ) : ℂ) * Complex.I)) ∧
      (∀ j, ∀ z ∈ sector j, A 0 z ∈ sector (-j)) ∧
      ∀ k : ZMod 4, ∀ r ∈ Ioo (0 : ℝ) 1, A 0 ((r : ℂ) * Complex.I ^ k.val) =
        (r : ℂ) * Complex.I ^ (1 - k).val := by
  classical
  obtain ⟨htc, hta, ht0, ht1, htq⟩ := ht
  let a : ℝ → ℝ → ℝ := fun t τ => (1 - t) * turn τ + t * (-(2 * π) * τ)
  let R : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have : CompactSpace R := isCompact_iff_compactSpace.1
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let q : R → Icc (0 : ℝ) 1 × closedBall (0 : ℂ) 1 := fun x => (⟨x.1.1, x.2.1⟩,
    ⟨(x.1.2.1 : ℂ) * timeDir x.1.2.2, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg x.2.2.1.1]
      exact x.2.2.1.2⟩)
  let F : R → ℝ × ℂ := fun x => (x.1.1,
    (x.1.2.1 : ℂ) * Complex.exp (((a x.1.1 x.1.2.2 + π / 4 : ℝ) : ℂ) * Complex.I))
  have hdir : Continuous timeDir := Circle.exp.continuous.comp (by fun_prop)
  have ht2 : Continuous fun x : R => turn x.1.2.2 :=
    htc.comp_continuous (by fun_prop) fun x => x.2.2.2
  have hq : Continuous q :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (continuous_subtype_val.comp (hdir.comp (by fun_prop)))).subtype_mk _)
  have hFc : Continuous F := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ?_).mul continuous_const)))
    exact (((continuous_const.sub (continuous_fst.comp continuous_subtype_val)).mul ht2).add
      (by fun_prop)).add continuous_const
  have hs : Surjective q := fun ⟨t, z⟩ => by
    rcases eq_or_ne (z : ℂ) 0 with h | h
    · exact ⟨⟨(t, 0, 0), t.2, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩,
        Prod.ext rfl (Subtype.ext (by simp [q, h]))⟩
    obtain ⟨τ, hτ, he⟩ := exists_timeDir
      ⟨(z : ℂ) / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.2 (by simp [h])⟩
    exact ⟨⟨(t, ‖(z : ℂ)‖, τ), t.2, ⟨norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩, hτ⟩,
      Prod.ext rfl (Subtype.ext (by
        show (‖(z : ℂ)‖ : ℂ) * (timeDir τ : ℂ) = z
        rw [he]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))))⟩
  -- each stage is a turn
  have hanti : ∀ t ∈ Icc (0 : ℝ) 1, StrictAntiOn (a t) (Icc 0 1) ∧ a t 0 = 0 ∧
      a t 1 = -(2 * π) := fun t ht => by
    refine ⟨fun x hx y hy hxy => ?_, by simp [a, ht0], by simp [a, ht1]; ring⟩
    have h1 := hta hx hy hxy
    rcases ht.2.eq_or_lt with rfl | h
    · simp [a]; nlinarith [Real.pi_pos]
    · simp only [a]
      have h2 := mul_lt_mul_of_pos_left h1 (sub_pos.2 h)
      have h3 : t * (-(2 * π) * y) ≤ t * (-(2 * π) * x) :=
        mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_pos]) ht.1
      linarith
  have hexp : ∀ (t τ : ℝ), Complex.exp (((a t τ + π / 4 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a t τ : ℂ) * Complex.I) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) :=
    fun t τ => by rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
  have hfib : ∀ x y, q x = q y ↔ F x = F y := by
    rintro ⟨⟨t, r, τ⟩, ht, hr, hτ⟩ ⟨⟨t', r', τ'⟩, ht', hr', hτ'⟩
    have hn : ∀ (c : ℝ), 0 ≤ c → ∀ b u : ℝ, ‖(c : ℂ) * timeDir b‖ = c ∧
        ‖(c : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ = c := fun c hc b u =>
      ⟨by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hc],
        norm_polar hc⟩
    simp only [q, F, Prod.mk.injEq, Subtype.mk.injEq]
    refine and_congr_right fun e => ?_
    subst e
    obtain ⟨h1, h2, h3⟩ := hanti t ht
    constructor <;> intro he
    · obtain rfl : r = r' := by rw [← (hn r hr.1 τ 0).1, ← (hn r' hr'.1 τ' 0).1, he]
      rcases eq_or_ne r 0 with h0 | h0
      · simp [h0]
      · rw [hexp, hexp, (exp_turn_eq_iff h1 h2 h3 hτ hτ').2 ((timeDir_eq_iff hτ hτ').1
          (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) he)))]
    · obtain rfl : r = r' := by rw [← (hn r hr.1 0 _).2, ← (hn r' hr'.1 0 _).2, he]
      rcases eq_or_ne r 0 with h0 | h0
      · simp [h0]
      · rw [(timeDir_eq_iff hτ hτ').2 ((exp_turn_eq_iff h1 h2 h3 hτ hτ').1
          (mul_right_cancel₀ (Complex.exp_ne_zero _) (by
            rw [← hexp, ← hexp]; exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) he)))]
  obtain ⟨f, hf, -, hfq⟩ := exists_embedding_of_fibres hq hs hFc hfib
  let A : ℝ → ℂ → ℂ := fun t z =>
    if h : t ∈ Icc (0 : ℝ) 1 ∧ z ∈ closedBall (0 : ℂ) 1 then (f (⟨t, h.1⟩, ⟨z, h.2⟩)).2 else 0
  have hA : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ r ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1,
      A t ((r : ℂ) * timeDir τ) =
        (r : ℂ) * Complex.exp (((a t τ + π / 4 : ℝ) : ℂ) * Complex.I) := fun t ht r hr τ hτ => by
    have hm : (r : ℂ) * timeDir τ ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1]
      exact hr.2
    simp only [A, dif_pos (And.intro ht hm)]
    exact congrArg Prod.snd (hfq ⟨(t, r, τ), ht, hr, hτ⟩)
  have hcover : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1,
      ∃ τ ∈ Icc (0 : ℝ) 1, z = (r : ℂ) * timeDir τ := fun z hz t ht => by
    obtain ⟨⟨⟨t', r, τ⟩, _, hr, hτ⟩, hx⟩ := hs (⟨t, ht⟩, ⟨z, hz⟩)
    exact ⟨r, hr, τ, hτ, (congrArg (fun p => (p.2 : ℂ)) hx).symm⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ha0 : ∀ τ, a 0 τ = turn τ := fun τ => by simp [a]
  -- the four middles
  have hmid : ∀ k : ℕ, k < 4 → timeDir ((2 * k + 1) / 8) = endDir ((k + 1 : ℕ) : ZMod 4) ∧
      turn ((2 * k + 1) / 8) + π / 4 = -(k * (π / 2)) := fun k hk => by
    constructor
    · apply Circle.ext
      have hpow : Complex.exp (((k + 1 : ℕ) : ℂ) * (((π / 2 : ℝ) : ℂ) * Complex.I)) =
          Complex.I ^ (k + 1) := by
        rw [Complex.exp_nat_mul, Complex.exp_mul_I]
        simp
      rw [coe_endDir, ZMod.val_natCast, ← Complex.I_pow_eq_pow_mod, timeDir, Circle.coe_exp,
        ← hpow]
      congr 1
      push_cast
      ring
    · have h := htq ⟨k, by omega⟩
      rw [show (((2 * k + 1 : ℝ)) / 8) = ((k : ℝ) + 1 / 2) / ((4 * 1 : ℕ) : ℝ) by push_cast; ring,
        h]
      interval_cases k <;> simp [directions] <;> ring
  refine ⟨A, ?_, fun t ht => ⟨fun z hz w hw e => ?_, fun z hz => ?_⟩, fun z hz => ?_,
    fun r hr τ hτ => by rw [hA 0 h0I r hr τ hτ, ha0], fun j z hz => ?_, fun k r hr => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_snd.comp hf.continuous).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk fun p => p.2.1).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2))).congr
          fun p => ?_
    show _ = A p.1.1 p.1.2
    simp only [A, dif_pos (show p.1.1 ∈ Icc (0 : ℝ) 1 ∧ p.1.2 ∈ closedBall (0 : ℂ) 1 from p.2)]
    rfl
  · simp only [A, dif_pos (And.intro ht hz), dif_pos (And.intro ht hw)] at e
    obtain ⟨x, hx⟩ := hs (⟨t, ht⟩, ⟨z, hz⟩)
    obtain ⟨y, hy⟩ := hs (⟨t, ht⟩, ⟨w, hw⟩)
    have hxy : f (q x) = f (q y) := Prod.ext (by
      rw [hfq, hfq]
      exact (congrArg (fun p => (p.1 : ℝ)) hx).trans (congrArg (fun p => (p.1 : ℝ)) hy).symm)
      (by rw [hx, hy]; exact e)
    rw [hx, hy] at hxy
    exact congrArg (fun p => (p.2 : ℂ)) (hf.injective hxy)
  · obtain ⟨r, hr, τ, hτ, rfl⟩ := hcover z hz t ht
    rw [hA t ht r hr τ hτ, norm_polar hr.1, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr.1]
  · obtain ⟨r, hr, τ, hτ, rfl⟩ := hcover z hz 0 h0I
    rw [hA 1 ⟨zero_le_one, le_rfl⟩ r hr τ hτ]
    show _ = Complex.I * (starRingEnd ℂ) ((r : ℂ) * (timeDir τ : ℂ))
    rw [map_mul, Complex.conj_ofReal, timeDir, Circle.coe_exp, ← Complex.exp_conj,
      show Complex.I = Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) by
        rw [Complex.exp_mul_I]; simp, mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [a, map_mul, Complex.conj_ofReal]
    push_cast
    rw [show Complex.exp (((π : ℂ) / 2) * Complex.I) = Complex.I by
      rw [Complex.exp_mul_I]; simp]
    simp only [Complex.conj_I]
    ring
  · have hzb := Manifold3.sector_subset_ball j hz
    obtain ⟨r, hr, τ, hτ, rfl⟩ := hcover z (ball_subset_closedBall hzb) 0 h0I
    have hr' : r ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hr.1.lt_of_ne fun e => ?_, ?_⟩
      · exact Manifold3.re_ne_zero_of_mem_sector hz (by simp [← e])
      · have h1 := mem_ball_zero_iff.1 hzb
        rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.1] at h1
    rw [hA 0 h0I r hr τ hτ, ha0]
    have hne : ∀ k : ℕ, k < 4 → τ ≠ (2 * k + 1) / 8 := fun k hk e => by
      subst e
      have := hmid k hk
      rcases Manifold3.quarter_cases ((k + 1 : ℕ) : ZMod 4) with h | h | h | h <;>
        rw [this.1, coe_endDir, h] at hz
      · exact Manifold3.im_ne_zero_of_mem_sector hz (by simp)
      · exact Manifold3.re_ne_zero_of_mem_sector hz (by simp [show (1 : ZMod 4).val = 1 from rfl])
      · exact Manifold3.im_ne_zero_of_mem_sector hz (by simp [show (2 : ZMod 4).val = 2 from rfl])
      · exact Manifold3.re_ne_zero_of_mem_sector hz (by
          simp [show (3 : ZMod 4).val = 3 from rfl, pow_succ])
    have hdirn : (r : ℂ) * (timeDir τ : ℂ) =
        (r : ℂ) * Complex.exp (((2 * π * (τ + 1 / 8) : ℝ) : ℂ) * Complex.I) := by
      rw [timeDir, Circle.coe_exp]
    have key : ∀ (k l : ℕ), k < 4 → l < 4 → ((l : ZMod 4) = -(k : ZMod 4)) → ∀ n n' : ℤ,
        2 * π * (τ + 1 / 8) - (k + 4 * n) * (π / 2) ∈ Ioo 0 (π / 2) →
        turn τ + π / 4 - (l + 4 * n') * (π / 2) ∈ Ioo 0 (π / 2) →
        (r : ℂ) * Complex.exp (((turn τ + π / 4 : ℝ) : ℂ) * Complex.I) ∈ sector (-j) :=
      fun k l hk hl hkl n n' h h' => by
        rw [hdirn] at hz
        rw [Manifold3.sector_eq_of_mem hz (polar_mem_sector hr' k hk n h), ← hkl]
        exact polar_mem_sector hr' l hl n' h'
    have hπ := Real.pi_pos
    have hlt : ∀ k : ℕ, k < 4 → τ < (2 * k + 1) / 8 → -(k * (π / 2)) < turn τ + π / 4 :=
      fun k hk h => by
        rw [← (hmid k hk).2]
        gcongr
        exact hta hτ ⟨by positivity, by
          have : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hk
          linarith⟩ h
    have hgt : ∀ k : ℕ, k < 4 → (2 * k + 1) / 8 < τ → turn τ + π / 4 < -(k * (π / 2)) :=
      fun k hk h => by
        rw [← (hmid k hk).2]
        gcongr
        exact hta ⟨by positivity, by linarith [hτ.2]⟩ hτ h
    rcases (hne 0 (by norm_num)).lt_or_gt with g0 | g0
    · have u := hlt 0 (by norm_num) g0
      have l := hta.antitoneOn h0I hτ hτ.1
      push_cast at g0 u
      refine key 0 0 (by norm_num) (by norm_num) rfl 0 0 ?_ ?_ <;> push_cast <;> constructor <;>
        nlinarith [hτ.1]
    have u0 := hgt 0 (by norm_num) g0
    rcases (hne 1 (by norm_num)).lt_or_gt with g1 | g1
    · have u1 := hlt 1 (by norm_num) g1
      push_cast at g0 g1 u0 u1
      refine key 1 3 (by norm_num) (by norm_num) rfl 0 (-1) ?_ ?_ <;> push_cast <;> constructor <;>
        nlinarith
    have u1 := hgt 1 (by norm_num) g1
    rcases (hne 2 (by norm_num)).lt_or_gt with g2 | g2
    · have u2 := hlt 2 (by norm_num) g2
      push_cast at g1 g2 u1 u2
      refine key 2 2 (by norm_num) (by norm_num) rfl 0 (-1) ?_ ?_ <;> push_cast <;> constructor <;>
        nlinarith
    have u2 := hgt 2 (by norm_num) g2
    rcases (hne 3 (by norm_num)).lt_or_gt with g3 | g3
    · have u3 := hlt 3 (by norm_num) g3
      push_cast at g2 g3 u2 u3
      refine key 3 1 (by norm_num) (by norm_num) rfl 0 (-1) ?_ ?_ <;> push_cast <;> constructor <;>
        nlinarith
    have u3 := hgt 3 (by norm_num) g3
    have l := hta.antitoneOn hτ ⟨zero_le_one, le_rfl⟩ hτ.2
    push_cast at g3 u3
    refine key 0 0 (by norm_num) (by norm_num) rfl 1 (-1) ?_ ?_ <;> push_cast <;> constructor <;>
      nlinarith [hτ.2]
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, m < 4 ∧ k = ((m + 1 : ℕ) : ZMod 4) :=
      ⟨(k - 1).val, ZMod.val_lt _, by simp⟩
    have hτ : ((2 * m + 1 : ℝ) / 8) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      have : (m : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hm
      linarith⟩
    rw [← coe_endDir, ← (hmid m hm).1, hA 0 h0I r (Ioo_subset_Icc_self hr) _ hτ, ha0,
      (hmid m hm).2]
    congr 1
    have hpow : Complex.exp (((-(m * (π / 2)) : ℝ) : ℂ) * Complex.I) = (-Complex.I) ^ m := by
      rw [show -Complex.I = Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) by
        rw [Complex.exp_mul_I]; simp, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [hpow]
    interval_cases m <;>
      simp [pow_succ, show ((1 : ZMod 4) - 2).val = 3 from rfl,
        show ((1 : ZMod 4) - 3).val = 2 from rfl, show ((1 : ZMod 4) - 4).val = 1 from rfl]

end FloerTheory.BorderedUniqueness
