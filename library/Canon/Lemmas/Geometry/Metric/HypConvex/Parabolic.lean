/-
Free discrete abelian groups of rank two of isometries fix a horofunction.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Horo
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Free discrete groups of rank two are parabolic

Let two commuting isometries of a complete space with all balls hyperbolically convex generate a
group of rank two that acts freely and moves each point no less than some positive amount.  Then
there is a horofunction that both leave invariant: the segments to the records of an orbit converge
to a ray, and if one of the two shifted its Busemann function there would be a line on which the
whole group acted by a dense group of translations.

## Main results

* `HypConvex.exists_fixed_of_bounded`: a bounded orbit has a fixed point.
* `HypConvex.exists_orbitRay`: the ray of an unbounded orbit.
* `HypConvex.exists_invariant_horo`: the invariant horofunction.
-/

open Real Set Metric Filter
open scoped Topology

namespace HypConvex

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
  (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
include hX

/-- **A bounded orbit has a fixed point**, the centre of its smallest ball. -/
theorem exists_fixed_of_bounded (g : X ≃ᵢ X) (o : X) {R₀ : ℝ}
    (h : ∀ k : ℤ, dist o ((g ^ k) o) ≤ R₀) : ∃ p, g p = p := by
  set R : X → ℝ := fun z => ⨆ k : ℤ, dist z ((g ^ k) o) with hR
  have hbdd : ∀ z, BddAbove (range fun k : ℤ => dist z ((g ^ k) o)) := fun z =>
    ⟨dist z o + R₀, by rintro _ ⟨k, rfl⟩; linarith [dist_triangle z o ((g ^ k) o), h k]⟩
  have hle : ∀ (z : X) (k : ℤ), dist z ((g ^ k) o) ≤ R z := fun z k => le_ciSup (hbdd z) k
  have hR0 : ∀ z, 0 ≤ R z := fun z => dist_nonneg.trans (hle z 0)
  -- the midpoint inequality
  have hmid : ∀ p q, ∃ w, cosh (dist p q / 2) * cosh (R w) ≤ cosh (max (R p) (R q)) := by
    intro p q
    have hpos : 0 < dist p q + 1 := by positivity
    obtain ⟨c, hc, -⟩ := (hX p _ hpos).segment p (mem_ball_self hpos) q
      (mem_ball.2 (by rw [dist_comm]; linarith))
    refine ⟨c (1 / 2), ?_⟩
    set M := max (R p) (R q)
    have hM : 0 ≤ M := (hR0 p).trans (le_max_left _ _)
    have hk : ∀ k : ℤ, cosh (dist (c (1 / 2)) ((g ^ k) o)) ≤ cosh M / cosh (dist p q / 2) := by
      intro k
      have hh := (below_of_forall_isHypBall hX hc ((g ^ k) o)).half hc
      rw [dist_comm ((g ^ k) o) (c (1 / 2)), dist_comm ((g ^ k) o) p,
        dist_comm ((g ^ k) o) q] at hh
      have e1 : cosh (dist p ((g ^ k) o)) ≤ cosh M := cosh_le_cosh.2 <| by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hM]
        exact (hle p k).trans (le_max_left _ _)
      have e2 : cosh (dist q ((g ^ k) o)) ≤ cosh M := cosh_le_cosh.2 <| by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hM]
        exact (hle q k).trans (le_max_right _ _)
      rw [le_div_iff₀ (cosh_pos _)]
      linarith
    have h1 : 1 ≤ cosh M / cosh (dist p q / 2) := (one_le_cosh _).trans (hk 0)
    have h2 : R (c (1 / 2)) ≤ arcosh (cosh M / cosh (dist p q / 2)) := ciSup_le fun k => by
      rw [← arcosh_cosh (dist_nonneg (x := c (1 / 2)) (y := (g ^ k) o))]
      exact (arcosh_le_arcosh (cosh_pos _) (lt_of_lt_of_le one_pos h1)).2 (hk k)
    rw [mul_comm, ← le_div_iff₀ (cosh_pos _), ← cosh_arcosh h1]
    exact cosh_le_cosh.2 (by rwa [abs_of_nonneg (hR0 _), abs_of_nonneg (arcosh_nonneg h1)])
  have : Nonempty X := ⟨o⟩
  set ρ := ⨅ z, R z with hρ
  have hRbdd : BddBelow (range R) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hR0 z⟩
  have hρle : ∀ z, ρ ≤ R z := ciInf_le hRbdd
  have hρ0 : 0 ≤ ρ := le_ciInf hR0
  have hclose : ∀ p q, cosh (dist p q / 2) * cosh ρ ≤ cosh (max (R p) (R q)) := fun p q => by
    obtain ⟨w, hw⟩ := hmid p q
    refine le_trans (mul_le_mul_of_nonneg_left (cosh_le_cosh.2 ?_) (cosh_pos _).le) hw
    rw [abs_of_nonneg hρ0, abs_of_nonneg (hR0 _)]
    exact hρle w
  choose z hz using fun n : ℕ => exists_lt_of_ciInf_lt
    (show ρ < ρ + 1 / ((n : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
  have hcau : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0'
      (fun n : ℕ => 2 * √(2 * (cosh (ρ + 1 / ((n : ℝ) + 1)) / cosh ρ - 1))) (fun n k hnk => ?_) ?_
    · have hnk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
      have h1 : cosh (dist (z n) (z k) / 2) ≤ cosh (ρ + 1 / ((n : ℝ) + 1)) / cosh ρ := by
        rw [le_div_iff₀ (cosh_pos _)]
        refine (hclose _ _).trans (cosh_le_cosh.2 ?_)
        rw [abs_of_nonneg ((hR0 _).trans (le_max_left _ _)), abs_of_nonneg (by positivity)]
        exact max_le (hz n).le ((hz k).le.trans (by linarith))
      have h2 : dist (z n) (z k) / 2 ≤ √(2 * (cosh (ρ + 1 / ((n : ℝ) + 1)) / cosh ρ - 1)) :=
        le_sqrt_of_sq_le ((sq_le_two_mul_cosh_sub_one _).trans (by linarith))
      linarith
    · have h1 : Tendsto (fun n : ℕ => ρ + 1 / ((n : ℝ) + 1)) atTop (𝓝 ρ) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add ρ
      have h2 := ((((((continuous_cosh.tendsto ρ).comp h1).div_const (cosh ρ)).sub_const
        1).const_mul 2).sqrt).const_mul 2
      simpa [div_self (cosh_pos ρ).ne'] using h2
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcau
  have hRp : R p ≤ ρ := ciSup_le fun k => le_of_tendsto_of_tendsto' (hp.dist tendsto_const_nhds)
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add ρ)
    fun n => (hle _ k).trans (hz n).le
  have hRgp : R (g p) ≤ ρ := ciSup_le fun k => by
    have e : (g ^ k) o = g ((g ^ (k - 1)) o) := by
      rw [← IsometryEquiv.mul_apply, ← zpow_one_add, add_sub_cancel]
    rw [e, g.isometry.dist_eq]
    exact (hle p _).trans hRp
  refine ⟨p, dist_eq_zero.1 ?_⟩
  have h1 : cosh (dist (g p) p / 2) * cosh ρ ≤ 1 * cosh ρ := by
    rw [one_mul]
    refine (hclose _ _).trans (cosh_le_cosh.2 ?_)
    rw [abs_of_nonneg ((hR0 _).trans (le_max_left _ _)), abs_of_nonneg hρ0]
    exact max_le hRgp hRp
  by_contra hne
  exact (one_lt_cosh.2 (div_ne_zero hne two_ne_zero)).not_ge
    (le_of_mul_le_mul_right h1 (cosh_pos _))

/-- **The ray of an unbounded orbit**: every isometry that commutes with `g` moves its points a
bounded distance. -/
theorem exists_orbitRay (g : X ≃ᵢ X) (o : X) (h : ∀ R : ℝ, ∃ k : ℤ, R < dist o ((g ^ k) o)) :
    ∃ c, c 0 = o ∧ IsRay c ∧ ∀ f : X ≃ᵢ X, (∀ x, f (g x) = g (f x)) →
      ∀ t : ℝ, 0 ≤ t → dist (c t) (f (c t)) ≤ dist o (f o) := by
  set D : ℕ → ℝ := fun k => dist o ((g ^ k) o) with hD
  have hDZ : ∀ R : ℝ, ∃ k : ℕ, R < D k := fun R => by
    obtain ⟨k, hk⟩ := h R
    obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact ⟨j, by simpa [hD] using hk⟩
    · refine ⟨j, ?_⟩
      rw [← (g ^ j).isometry.dist_eq, ← IsometryEquiv.mul_apply, ← zpow_natCast g j,
        ← zpow_add, add_neg_cancel, zpow_zero, dist_comm] at hk
      simpa [hD] using hk
  -- records beyond every bound
  have hrec : ∀ n : ℕ, ∃ k, (n : ℝ) < D k ∧ ∀ j ≤ k, D j ≤ D k := fun n => by
    obtain ⟨k₀, hk₀⟩ := hDZ n
    obtain ⟨k, hk, hmax⟩ := (Finset.range (k₀ + 1)).exists_max_image D ⟨0, by simp⟩
    refine ⟨k, hk₀.trans_le (hmax k₀ (by simp)), fun j hj => hmax j ?_⟩
    rw [Finset.mem_range] at hk ⊢
    omega
  choose κ hκ hκmax using hrec
  have hpair : ∀ i j : ℕ, dist ((g ^ κ i) o) ((g ^ κ j) o) ≤ max (D (κ i)) (D (κ j)) := by
    intro i j
    rcases le_total (κ i) (κ j) with hij | hij
    · refine le_trans (le_of_eq ?_) ((hκmax j (κ j - κ i) (Nat.sub_le _ _)).trans (le_max_right _ _))
      conv_lhs => rw [show κ j = κ i + (κ j - κ i) by omega, pow_add, IsometryEquiv.mul_apply,
        (g ^ κ i).isometry.dist_eq]
    · refine le_trans (le_of_eq ?_) ((hκmax i (κ i - κ j) (Nat.sub_le _ _)).trans (le_max_left _ _))
      conv_lhs => rw [show κ i = κ j + (κ i - κ j) by omega, pow_add, IsometryEquiv.mul_apply,
        (g ^ κ j).isometry.dist_eq, dist_comm]
  choose σ hσ0 hσ using fun i : ℕ => exists_unitSegment hX o ((g ^ κ i) o)
  have hκ' : ∀ i : ℕ, (i : ℝ) < dist o ((g ^ κ i) o) := hκ
  have hcauchy : ∀ t : ℝ, 0 ≤ t → CauchySeq fun i => σ i t := fun t ht => by
    obtain ⟨M, hM⟩ := exists_nat_ge (t + 1)
    set C := 2 * (8 * sinh t + 36 * sinh t ^ 2) with hC
    have hst := sinh_nonneg_iff.2 ht
    have hlim : Tendsto (fun i : ℕ => √(C * exp (-((i + M : ℕ) : ℝ)))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat M))).const_mul C).sqrt
    refine (cauchySeq_shift M).1 (cauchySeq_of_le_tendsto_0' _ (fun i j hij => ?_) hlim)
    -- compare along the shorter segment first
    have key : ∀ a b : ℕ, i + M ≤ a → i + M ≤ b → D (κ a) ≤ D (κ b) →
        cosh (dist (σ a t) (σ b t)) - 1 ≤
          (8 * sinh t + 36 * sinh t ^ 2) * exp (-((i + M : ℕ) : ℝ)) := by
      intro a b ha hb hab
      have hN : (M : ℝ) ≤ ((i + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left M i
      have hA : ((i + M : ℕ) : ℝ) ≤ D (κ a) := (Nat.cast_le.2 ha).trans (hκ a).le
      set N := ((i + M : ℕ) : ℝ)
      set La := D (κ a)
      set Lb := D (κ b)
      obtain ⟨ea, -, Ba⟩ := hσ a t ⟨ht, show t ≤ La by linarith⟩
      obtain ⟨-, -, Bb⟩ := hσ b t ⟨ht, show t ≤ Lb by linarith⟩
      have h1 := Bb (σ a t)
      rw [dist_comm (σ a t) o, ea] at h1
      have h2 := Ba ((g ^ κ b) o)
      rw [dist_comm ((g ^ κ b) o) (σ a t), dist_comm ((g ^ κ b) o) o,
        dist_comm ((g ^ κ b) o) ((g ^ κ a) o)] at h2
      have hp := hpair a b
      rw [max_eq_right hab] at hp
      have hp' : cosh (dist ((g ^ κ a) o) ((g ^ κ b) o)) ≤ cosh Lb := cosh_le_cosh.2 <| by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (show (0 : ℝ) ≤ Lb from dist_nonneg)]
        exact hp
      have hLa : 1 ≤ La := by linarith
      have hLb : 1 ≤ Lb := hLa.trans hab
      have hsa : 0 < sinh La := sinh_pos_iff.2 (by linarith)
      have hsb : 0 < sinh Lb := sinh_pos_iff.2 (by linarith)
      have hr : ∀ L : ℝ, sinh (L - t) ≤ exp (-t) * sinh L := fun L => by
        rw [sinh_eq, sinh_eq, show -(L - t) = t + -L by ring, show L - t = -t + L by ring,
          exp_add, exp_add]
        nlinarith [mul_le_mul_of_nonneg_left ((exp_le_one_iff.2 (neg_nonpos.2 ht)).trans
          (one_le_exp ht)) (exp_pos (-L)).le]
      have hinv : ∀ L : ℝ, 1 ≤ L → N ≤ L → 1 ≤ 4 * exp (-N) * sinh L := fun L hL hNL => by
        have h4 : exp L ≤ 4 * sinh L := by
          rw [sinh_eq]
          nlinarith [exp_le_one_iff.2 (show -L ≤ 0 by linarith), add_one_le_exp L]
        have h5 : 1 ≤ exp (-N) * exp L := by
          rw [← exp_add]; exact one_le_exp (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left h4 (exp_pos (-N)).le]
      have i1 := hinv La hLa hA
      have i2 := hinv Lb hLb (hA.trans hab)
      have hq : cosh Lb ≤ (1 + 8 * exp (-N)) * sinh Lb := by
        have : cosh Lb - sinh Lb ≤ 1 := by
          rw [cosh_sub_sinh]; exact exp_le_one_iff.2 (by linarith)
        nlinarith
      have h3 : cosh (dist (σ a t) ((g ^ κ b) o)) ≤
          cosh Lb * (exp (-t) + sinh t * (4 * exp (-N))) := by
        refine le_of_mul_le_mul_right (h2.trans ?_) hsa
        nlinarith [mul_le_mul_of_nonneg_right (hr La) (cosh_pos Lb).le,
          mul_le_mul_of_nonneg_left hp' hst,
          mul_le_mul_of_nonneg_left i1 (mul_nonneg hst (cosh_pos Lb).le)]
      have h4 : cosh (dist (σ a t) (σ b t)) ≤ exp (-t) * cosh t +
          sinh t * ((1 + 8 * exp (-N)) * (exp (-t) + sinh t * (4 * exp (-N)))) := by
        refine le_of_mul_le_mul_right (h1.trans ?_) hsb
        have hpos : 0 ≤ exp (-t) + sinh t * (4 * exp (-N)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right (hr Lb) (cosh_pos t).le,
          mul_le_mul_of_nonneg_left h3 hst,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hpos) hst]
      have he : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have heN : exp (-N) ≤ 1 / 8 + exp (-N) := by linarith
      have heN' : exp (-N) ≤ 1 := exp_le_one_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) M])
      nlinarith [exp_neg_mul_cosh_add_sinh t, exp_pos (-N),
        mul_le_mul_of_nonneg_left he (mul_nonneg hst (exp_pos (-N)).le),
        mul_le_mul_of_nonneg_left heN' (mul_nonneg (sq_nonneg (sinh t)) (exp_pos (-N)).le)]
    have hmain : cosh (dist (σ (i + M) t) (σ (j + M) t)) - 1 ≤
        (8 * sinh t + 36 * sinh t ^ 2) * exp (-((i + M : ℕ) : ℝ)) := by
      have hpos : 0 ≤ sinh t ^ 2 * exp (-((i + M : ℕ) : ℝ)) := by positivity
      rcases le_total (D (κ (i + M))) (D (κ (j + M))) with hd | hd
      · nlinarith [key _ _ le_rfl (Nat.add_le_add_right hij M) hd]
      · rw [dist_comm]
        nlinarith [key _ _ (Nat.add_le_add_right hij M) le_rfl hd]
    refine le_sqrt_of_sq_le ((sq_le_two_mul_cosh_sub_one _).trans ?_)
    rw [hC]
    nlinarith
  choose c' hc' using fun t ht => cauchySeq_tendsto_of_complete (hcauchy t ht)
  let c : ℝ → X := fun t => c' (max t 0) (le_max_right t 0)
  have hc : ∀ t : ℝ, 0 ≤ t → Tendsto (fun i => σ i t) atTop (𝓝 (c t)) := fun t ht => by
    simpa [c, max_eq_left ht] using hc' (max t 0) (le_max_right t 0)
  have hev : ∀ t : ℝ, 0 ≤ t → ∀ᶠ i : ℕ in atTop, t ∈ Icc 0 (dist o ((g ^ κ i) o)) := fun t ht =>
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop t).mono fun i hi =>
      ⟨ht, hi.trans (hκ' i).le⟩
  refine ⟨c, tendsto_nhds_unique (hc 0 le_rfl) (tendsto_const_nhds.congr fun i => (hσ0 i).symm),
    fun s t hs ht => ?_, fun f hf t ht => ?_⟩
  · refine tendsto_nhds_unique ((hc s hs).dist (hc t ht)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev s hs, hev t ht, eventually_gt_atTop 0] with i hsn htn hi
    obtain ⟨a1, -, B⟩ := hσ i s hsn
    obtain ⟨a2, b2, -⟩ := hσ i t htn
    have hL : 0 < sinh (dist o ((g ^ κ i) o)) :=
      sinh_pos_iff.2 ((Nat.cast_pos.2 hi).trans (hκ' i))
    have h1 := B (σ i t)
    rw [dist_comm (σ i t) o, a2, b2, dist_comm (σ i t) (σ i s)] at h1
    set L := dist o ((g ^ κ i) o)
    have e : sinh (L - s) * cosh t + sinh s * cosh (L - t) = sinh L * cosh (s - t) := by
      simp only [sinh_sub, cosh_sub]; ring
    have h' : cosh (dist (σ i s) (σ i t)) ≤ cosh (s - t) :=
      le_of_mul_le_mul_right (by linarith) hL
    refine le_antisymm ?_ (by simpa [abs_of_nonneg dist_nonneg] using cosh_le_cosh.1 h')
    have l1 := dist_triangle o (σ i s) (σ i t)
    have l2 := dist_triangle o (σ i t) (σ i s)
    rw [dist_comm (σ i t) (σ i s)] at l2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · -- the displacement is convex along each segment
    refine le_of_tendsto ((hc t ht).dist ((f.continuous.tendsto _).comp (hc t ht))) ?_
    filter_upwards [hev t ht, eventually_gt_atTop 0] with i hti hi
    set q := (g ^ κ i) o with hq
    set L := dist o q with hL
    have hL0 : 0 < L := (Nat.cast_pos.2 hi).trans (hκ' i)
    have hmem : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → u * L ∈ Icc 0 L := fun u hu =>
      ⟨mul_nonneg hu.1 hL0.le, mul_le_of_le_one_left hL0.le hu.2⟩
    have hseg : IsSegment (fun u => σ i (u * L)) o q := by
      refine ⟨by simp [hσ0], dist_eq_zero.1 ?_, fun u hu v hv => ?_⟩
      · rw [one_mul, (hσ i L ⟨hL0.le, le_rfl⟩).2.1, sub_self]
      · obtain ⟨a1, -, B⟩ := hσ i _ (hmem u hu)
        obtain ⟨a2, b2, -⟩ := hσ i _ (hmem v hv)
        have h1 := B (σ i (v * L))
        rw [dist_comm (σ i (v * L)) o, a2, b2, dist_comm (σ i (v * L)) (σ i (u * L))] at h1
        have e : sinh (L - u * L) * cosh (v * L) + sinh (u * L) * cosh (L - v * L) =
            sinh L * cosh (u * L - v * L) := by
          simp only [sinh_sub, cosh_sub]; ring
        have h' : cosh (dist (σ i (u * L)) (σ i (v * L))) ≤ cosh (u * L - v * L) :=
          le_of_mul_le_mul_right (by linarith) (sinh_pos_iff.2 hL0)
        have eL : |u - v| * dist o q = |u * L - v * L| := by
          rw [← sub_mul, abs_mul, abs_of_pos hL0]
        rw [eL]
        refine le_antisymm (by simpa [abs_of_nonneg dist_nonneg] using cosh_le_cosh.1 h') ?_
        have l1 := dist_triangle o (σ i (u * L)) (σ i (v * L))
        have l2 := dist_triangle o (σ i (v * L)) (σ i (u * L))
        rw [dist_comm (σ i (v * L)) (σ i (u * L))] at l2
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have hseg' : IsSegment (fun u => f (σ i (u * L))) (f o) (f q) :=
      ⟨by simp [hσ0], congrArg f hseg.one, fun u hu v hv => by
        rw [f.isometry.dist_eq, f.isometry.dist_eq]; exact hseg.dist_eq u hu v hv⟩
    have hpos : 0 < dist o (f o) + L + 1 := by positivity
    have hu : t / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht hL0.le, (div_le_one hL0).2 hti.2⟩
    have h1 := (hX o _ hpos).dist_le_interp hseg hseg' (fun u hu => ?_) (fun u hu => ?_) hu
    · have e : dist q (f q) = dist o (f o) := by
        have hfk : ∀ k : ℕ, f ((g ^ k) o) = (g ^ k) (f o) := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hf, ih]
        rw [hq, hfk, (g ^ κ i).isometry.dist_eq]
      rw [e, div_mul_cancel₀ t hL0.ne'] at h1
      show dist (σ i t) (f (σ i t)) ≤ _
      linarith
    · show σ i (u * L) ∈ _
      rw [mem_ball, dist_comm, (hσ i _ (hmem u hu)).1]
      linarith [(hmem u hu).2, dist_nonneg (x := o) (y := f o)]
    · show f (σ i (u * L)) ∈ _
      rw [mem_ball]
      have h2 := dist_triangle (f (σ i (u * L))) (f o) o
      rw [f.isometry.dist_eq, dist_comm (σ i (u * L)) o, (hσ i _ (hmem u hu)).1,
        dist_comm (f o) o] at h2
      linarith [(hmem u hu).2]

omit hX [CompleteSpace X] in
/-- A horofunction shifted by an isometry is shifted by its powers in proportion. -/
theorem apply_pow_of_shift {b : X → ℝ} {g : X ≃ᵢ X} {τ : ℝ} (hg : ∀ x, b (g x) = b x + τ)
    (k : ℕ) (x : X) : b ((g ^ k) x) = b x + k * τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', IsometryEquiv.mul_apply, hg, ih]; push_cast; ring

omit hX in
/-- **The axis of an isometry that shifts a horofunction upwards**, with the action on it of the
isometries that commute with it. -/
theorem exists_axis_of_shift {b : X → ℝ} (hb : IsHoro b) (g : X ≃ᵢ X) {τ : ℝ} (hτ : 0 < τ)
    (hg : ∀ x, b (g x) = b x + τ) (o : X) :
    ∃ l : ℝ → X, ∀ f : X ≃ᵢ X, (∀ x, f (g x) = g (f x)) → ∀ β : ℝ,
      (∀ x, b (f x) = b x + β) → ∀ s : ℝ, f (l s) = l (s - β) ∧ dist (l s) (f (l s)) = |β| := by
  obtain ⟨γ, h0, hγ⟩ := hb.descend o
  have hmap : ∀ {f : X ≃ᵢ X} {β : ℝ}, (∀ x, b (f x) = b x + β) → ∀ {r : ℝ → X},
      IsDescRay b r → IsDescRay b fun t => f (r t) := fun {f β} hf r hr =>
    ⟨fun s t hs ht => by rw [f.isometry.dist_eq]; exact hr.1 s t hs ht,
      fun t ht => by rw [hf, hf, hr.2 t ht]; ring⟩
  set x : ℕ → ℝ → X := fun k s => (g ^ k) (γ (s + k * τ)) with hx
  have hev : ∀ s : ℝ, ∀ᶠ k : ℕ in atTop, 0 ≤ s + k * τ := fun s =>
    (tendsto_atTop_add_const_left atTop s
      (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)).eventually_ge_atTop 0
  have hcau : ∀ s, CauchySeq fun k => x k s := fun s => by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hev s)
    set C := cosh (dist (g (γ 0)) (γ 0)) - cosh τ
    set A := √(2 * |C|) * exp (-(s + (K : ℝ) * τ))
    refine (cauchySeq_shift K).1 (cauchySeq_of_le_geometric (exp (-τ)) A
      (exp_lt_one_iff.2 (by linarith)) fun i => ?_)
    set k := i + K
    have ht := hK k (Nat.le_add_left K i)
    have h1 := hb.cosh_dist_sub_one_le (hmap hg hγ) hγ (δ := τ) (by rw [hg]; ring) ht (by linarith)
    have e : dist (x k s) (x (i + 1 + K) s) = dist (γ (s + k * τ)) (g (γ (s + k * τ + τ))) := by
      rw [show i + 1 + K = k + 1 by omega]
      simp only [hx]
      rw [pow_succ, IsometryEquiv.mul_apply, (g ^ k).isometry.dist_eq]
      push_cast
      ring_nf
    rw [e, dist_comm]
    have hk : (k : ℝ) = i + K := by simp [k]
    have e2 : A * exp (-τ) ^ i = √(2 * |C|) * exp (-(s + k * τ)) := by
      simp only [A]
      rw [← exp_nat_mul, mul_assoc, ← exp_add, hk]
      ring_nf
    rw [e2]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((sq_le_two_mul_cosh_sub_one _).trans ?_)
    rw [mul_pow, sq_sqrt (by positivity)]
    have e3 : exp (-(2 * (s + k * τ) + τ)) ≤ exp (-(s + k * τ)) ^ 2 := by
      rw [← exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith)
    nlinarith [mul_le_mul_of_nonneg_right e3 (abs_nonneg C),
      mul_le_mul_of_nonneg_left (le_abs_self C) (exp_pos (-(2 * (s + k * τ) + τ))).le]
  choose l hl using fun s => cauchySeq_tendsto_of_complete (hcau s)
  have hbl : ∀ s, b (l s) = b o - s := fun s => by
    have hcont : Continuous b := (LipschitzWith.of_le_add hb.lipschitz).continuous
    refine tendsto_nhds_unique ((hcont.tendsto _).comp (hl s)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev s] with k hk
    simp only [Function.comp, hx]
    rw [apply_pow_of_shift hg, hγ.2 _ hk, h0]; ring
  have hgl : ∀ s, g (l s) = l (s - τ) := fun s => by
    refine tendsto_nhds_unique ((g.continuous.tendsto _).comp (hl s))
      (((hl (s - τ)).comp (tendsto_add_atTop_nat 1)).congr fun k => ?_)
    simp only [Function.comp, hx]
    rw [pow_succ', IsometryEquiv.mul_apply]; push_cast; ring_nf
  have hdist : ∀ s s', dist (l s) (l s') = |s - s'| := fun s s' => by
    refine tendsto_nhds_unique ((hl s).dist (hl s')) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev s, hev s'] with k hk hk'
    simp only [hx]
    rw [(g ^ k).isometry.dist_eq, hγ.1 _ _ hk hk', add_sub_add_right_eq_sub]
  refine ⟨l, fun f hf β hfb s => ?_⟩
  suffices h : f (l s) = l (s - β) from ⟨h, by rw [h, hdist, sub_sub_cancel]⟩
  have hray : ∀ u, IsDescRay b fun t => l (u + t) := fun u =>
    ⟨fun p q _ _ => by rw [hdist, add_sub_add_left_eq_sub],
      fun t _ => by rw [hbl, hbl]; ring⟩
  have hper : ∀ k : ℕ, dist (f (l (s + k * τ))) (l (s - β + k * τ)) =
      dist (f (l s)) (l (s - β)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, show s + (k : ℝ) * τ = s + ((k + 1 : ℕ) : ℝ) * τ - τ by push_cast; ring,
        show s - β + (k : ℝ) * τ = s - β + ((k + 1 : ℕ) : ℝ) * τ - τ by push_cast; ring,
        ← hgl, ← hgl, hf, g.isometry.dist_eq]
  set C := |cosh (dist (f (l (s + 0))) (l (s - β + 0))) - cosh 0|
  have hlim : Tendsto (fun k : ℕ => exp (-(2 * ((k : ℝ) * τ) + 0)) * C) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hτ).const_mul_atTop two_pos)).mul_const C
  have h1 : cosh (dist (f (l s)) (l (s - β))) - 1 ≤ 0 := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have h2 := hb.cosh_dist_sub_one_le (hmap hfb (hray s)) (hray (s - β)) (δ := 0) (t := k * τ)
      (by rw [hfb, hbl, hbl]; ring) (by positivity) (by positivity)
    rw [add_zero, hper k] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)
  by_contra hne
  linarith [one_lt_cosh.2 (dist_ne_zero.2 hne)]

/-- **A free discrete group of rank two fixes a horofunction.** -/
theorem exists_invariant_horo [Nonempty X] (m n : X ≃ᵢ X) (hcomm : ∀ x, m (n x) = n (m x))
    (hsep : ∀ x : X, ∃ ε > 0, ∀ i j : ℤ, (i, j) ≠ (0, 0) → ε ≤ dist x ((m ^ i * n ^ j) x)) :
    ∃ b : X → ℝ, IsHoro b ∧ (∀ x, b (m x) = b x) ∧ ∀ x, b (n x) = b x := by
  obtain ⟨o⟩ := ‹Nonempty X›
  have hunb : ∀ R : ℝ, ∃ k : ℤ, R < dist o ((m ^ k) o) := fun R => by
    by_contra hle
    push Not at hle
    obtain ⟨p, hp⟩ := exists_fixed_of_bounded hX m o hle
    obtain ⟨ε, hε, hp'⟩ := hsep p
    have h := hp' 1 0 (by simp)
    simp [hp] at h
    linarith
  obtain ⟨c, hc0, hc, hK⟩ := exists_orbitRay hX m o hunb
  have hb := isHoro_busemann hX hc
  have hm := busemann_apply_isometry hX hc m (fun t ht => hK m (fun _ => rfl) t ht)
  have hn := busemann_apply_isometry hX hc n (fun t ht => hK n (fun x => (hcomm x).symm) t ht)
  set b := busemann c
  suffices h : b (m (c 0)) = 0 ∧ b (n (c 0)) = 0 from
    ⟨b, hb, fun x => by rw [hm, h.1, add_zero], fun x => by rw [hn, h.2, add_zero]⟩
  set α := b (m (c 0)) with hα
  set β := b (n (c 0)) with hβ
  by_contra hne
  -- some element shifts upwards
  obtain ⟨g, τ, hτ, hgτ, hgm, hgn⟩ : ∃ g : X ≃ᵢ X, ∃ τ : ℝ, 0 < τ ∧ (∀ x, b (g x) = b x + τ) ∧
      Commute m g ∧ Commute n g := by
    have hmn : Commute m n := IsometryEquiv.ext fun x => by simpa using hcomm x
    have hinv : ∀ {f : X ≃ᵢ X} {β : ℝ}, (∀ x, b (f x) = b x + β) → ∀ x, b (f⁻¹ x) = b x + -β :=
      fun {f β} hf x => by
        have h1 := hf (f⁻¹ x)
        rw [IsometryEquiv.apply_inv_self] at h1
        linarith
    rcases eq_or_ne α 0 with ha | ha
    · have hb0 : β ≠ 0 := fun h => hne ⟨ha, h⟩
      rcases hb0.lt_or_gt with h | h
      · exact ⟨n⁻¹, -β, by linarith, hinv hn, hmn.inv_right, (Commute.refl n).inv_right⟩
      · exact ⟨n, β, h, hn, hmn, Commute.refl n⟩
    · rcases ha.lt_or_gt with h | h
      · exact ⟨m⁻¹, -α, by linarith, hinv hm, (Commute.refl m).inv_right, hmn.symm.inv_right⟩
      · exact ⟨m, α, h, hm, Commute.refl m, hmn.symm⟩
  obtain ⟨l, hl⟩ := exists_axis_of_shift hb g hτ hgτ o
  obtain ⟨ε, hε, hsepl⟩ := hsep (l 0)
  -- a small combination of the two shifts
  obtain ⟨i, j, hij, hsmall⟩ : ∃ i j : ℤ, (i, j) ≠ (0, 0) ∧ |i * α + j * β| < ε := by
    rcases eq_or_ne α 0 with ha | ha
    · exact ⟨1, 0, by simp, by simpa [ha] using hε⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (|α| / ε)
    have hN0 : 0 < N := Nat.cast_pos.1 ((div_nonneg (abs_nonneg α) hε.le).trans_lt hN)
    obtain ⟨p, k, hk, -, hpk⟩ := Real.exists_int_int_abs_mul_sub_le (β / α) hN0
    refine ⟨-p, k, fun h => hk.ne' (Prod.mk.inj h).2, ?_⟩
    have e : ((-p : ℤ) : ℝ) * α + k * β = α * (k * (β / α) - p) := by
      push_cast; field_simp; ring
    rw [e, abs_mul]
    have h1 : |α| * |(k : ℝ) * (β / α) - p| ≤ |α| * (1 / ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hpk (abs_nonneg α)
    refine h1.trans_lt ?_
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  have hz : ∀ {f : X ≃ᵢ X} {β : ℝ}, (∀ x, b (f x) = b x + β) → ∀ i : ℤ, ∀ x,
      b ((f ^ i) x) = b x + i * β := fun {f β} hf i x => by
    obtain ⟨k, rfl | rfl⟩ := i.eq_nat_or_neg
    · simpa using apply_pow_of_shift hf k x
    · have h1 := apply_pow_of_shift hf k ((f ^ (-(k : ℤ))) x)
      rw [← IsometryEquiv.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero] at h1
      simp at h1
      push_cast
      simp only [zpow_neg, zpow_natCast]
      linarith
  have hfb : ∀ x, b ((m ^ i * n ^ j) x) = b x + (i * α + j * β) := fun x => by
    rw [IsometryEquiv.mul_apply, hz hm, hz hn]; ring
  have hfg : ∀ x, (m ^ i * n ^ j) (g x) = g ((m ^ i * n ^ j) x) := fun x =>
    DFunLike.congr_fun ((hgm.zpow_left i).mul_left (hgn.zpow_left j)).eq x
  have h1 := hsepl i j hij
  rw [(hl _ hfg _ hfb 0).2] at h1
  linarith

end HypConvex
