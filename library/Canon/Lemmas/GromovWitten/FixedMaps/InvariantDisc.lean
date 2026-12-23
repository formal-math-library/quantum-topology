/-
The discs with boundary on the brane of a torus knot that the circle preserves.
-/
import Canon.Lemmas.Brouwer.Convex
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.BraneTangent
import Canon.Lemmas.Published5.SlitDisk.Mobius
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# The invariant discs of the brane of a torus knot

The torus knot with the exponents `Q` and `P` has the brane `brane P Q ε` in the resolved conifold.
The circle acts on the conifold with the weights `Q`, `P` and `-(P + Q)` of the coordinates `x`, `y`
and `ζ`, and it preserves the brane.  A holomorphic disc with boundary on the brane that the circle
only reparametrises is a covering of the standard disc.

## Main results

* `mem_brane_zero_iff`: the brane meets the surface `ζ = 0` in the torus knot.
* `exists_eq_discMap_of_invariant`: an invariant disc is `discMap P Q μ` for one `μ > 0`, up to an
  automorphism of the disc.
-/

open Set Metric Filter OnePoint HeegaardFloer.ModelDisk Published5.SlitDisk Complex
open GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane
open scoped Topology ComplexConjugate

namespace GromovWitten.FixedMaps

/-- The powers of a number that is no root of unity are distinct. -/
theorem pow_injective_of_ne_one {a : ℂ} (ha0 : a ≠ 0) (ha : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) :
    Function.Injective fun n : ℕ => a ^ n := by
  intro m n hmn
  wlog hle : m ≤ n generalizing m n
  · exact (this hmn.symm (le_of_not_ge hle)).symm
  by_contra hne
  refine ha (n - m) (by omega) (mul_left_cancel₀ (pow_ne_zero m ha0) ?_)
  rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]
  exact hmn.symm

/-- A holomorphic function on the disc that only gets a factor when the disc turns by an angle of
infinite order is a multiple of a power. -/
theorem exists_eq_mul_pow_of_turn {f : ℂ → ℂ} {a κ : ℂ} (hf : DiffContOnCl ℂ f (ball 0 1))
    (ha0 : a ≠ 0) (ha : ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1)
    (h : ∀ t ∈ ball (0 : ℂ) 1, f (a * t) = κ * f t) :
    ∃ (n : ℕ) (α : ℂ), (α ≠ 0 → a ^ n = κ) ∧ ∀ t ∈ closedBall (0 : ℂ) 1, f t = α * t ^ n := by
  obtain ⟨p, hp⟩ : ∃ p, HasFPowerSeriesOnBall f p 0 1 :=
    ⟨_, by simpa using DiffContOnCl.hasFPowerSeriesOnBall (R := 1) (by simpa using hf) one_pos⟩
  let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ a
  have h1 : HasFPowerSeriesAt (f ∘ L) (p.compContinuousLinearMap L) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (by simpa using hp.hasFPowerSeriesAt)
  have h2 : HasFPowerSeriesAt (κ • f) (κ • p) 0 := hp.hasFPowerSeriesAt.const_smul
  have h3 := h1.eq_formalMultilinearSeries_of_eventually h2
    (by filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using h t ht)
  have hc (n : ℕ) (hn : p.coeff n ≠ 0) : a ^ n = κ := by
    have h4 : p n (L ∘ 1) = κ • p n 1 := congrArg (fun q => q n 1) h3
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff] at h4
    exact mul_right_cancel₀ hn (by simpa [L] using h4)
  obtain ⟨n, hn⟩ : ∃ n, ∀ m, m ≠ n → p.coeff m = 0 := by
    by_cases h0 : ∃ n, p.coeff n ≠ 0
    · obtain ⟨n, hn⟩ := h0
      exact ⟨n, fun m hm => by_contra fun h =>
        hm (pow_injective_of_ne_one ha0 ha ((hc m h).trans (hc n hn).symm))⟩
    · push Not at h0
      exact ⟨0, fun m _ => h0 m⟩
  refine ⟨n, p.coeff n, hc n, ?_⟩
  have h5 : EqOn f (fun t => p.coeff n * t ^ n) (ball 0 1) := fun t ht => by
    have h6 := hp.hasSum (y := t) (by
      rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one]
      exact mem_ball_zero_iff.1 ht)
    rw [zero_add] at h6
    refine h6.unique ?_
    convert! hasSum_single n fun m hm => ?_
    · simp [mul_comm]
    · simp [hn m hm]
  have h7 := h5.of_subset_closure (closure_ball (0 : ℂ) one_ne_zero ▸ hf.continuousOn) (by fun_prop)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  exact h7

/-- The brane meets the surface `ζ = 0` in the torus knot. -/
theorem mem_brane_zero_iff {P Q : ℕ} (hQ : 0 < Q) {ε : ℝ} {x y : ℂ} :
    ![x, y, 0] ∈ brane P Q ε ↔ ∃ θ : ℝ, x = exp (Q * θ * I) ∧ y = exp (P * θ * I) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hn (θ : ℝ) (k : ℕ) : ‖exp (k * θ * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (k * θ)
  have hC : 0 < Q + P * (1 + ε ^ 2) := by positivity
  have he : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  rw [mem_brane_iff]
  constructor
  · rintro ⟨hy, R, θ, hR, hA, hB, h⟩
    simp only [baseFst, baseSnd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, map_zero, add_zero, sub_zero, norm_zero] at hy hA hB h
    have hx : ‖x‖ ^ 2 = R ^ 2 := by
      rw [hA, norm_mul, hn, mul_one, norm_real, Real.norm_eq_abs, sq_abs]
    have hs : ‖stretch ε ![x, y, 0] * y‖ ^ 2 = R ^ 2 * (1 + ε ^ 2) := by
      rw [hB, norm_mul, norm_mul, hn, mul_one, norm_real, norm_real, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, he]
    rw [hx, hs] at h
    have hR1 : R ^ 2 = 1 := by
      have : (R ^ 2 - 1) * (Q + P * (1 + ε ^ 2)) = 0 := by linear_combination h
      linarith [(mul_eq_zero.1 this).resolve_right hC.ne']
    obtain rfl : R = 1 := by nlinarith
    have hstr : stretch ε ![x, y, 0] = √(‖y‖ ^ 2 + ε ^ 2) / ‖y‖ := by
      simp [stretch]
    have hy1 : ‖y‖ = 1 := by
      have hy' := norm_pos_iff.2 hy
      rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, hstr, div_pow,
        Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)] at hs
      nlinarith
    rw [hstr, hy1, one_pow, div_one, ofReal_one, one_mul] at hB
    refine ⟨θ, by simpa using hA, mul_left_cancel₀ ?_ hB⟩
    exact ofReal_ne_zero.2 (by positivity)
  · rintro ⟨θ, rfl, rfl⟩
    simpa [discMap, ← exp_nat_mul, mul_assoc] using mem_brane_iff.1 (discMap_mem_brane P Q ε θ)

/-- The factor `blaschke a` maps the closed disc to itself, and `blaschke (-a)` is its inverse. -/
theorem blaschke_closedBall {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ closedBall (0 : ℂ) 1) :
    blaschke a z ∈ closedBall (0 : ℂ) 1 ∧ blaschke (-a) (blaschke a z) = z := by
  rw [mem_closedBall_zero_iff] at hz ⊢
  have h0 := one_sub_conj_mul_ne_zero ha hz
  have h1 : ‖blaschke a z‖ ≤ 1 := by
    rcases hz.lt_or_eq with h | h
    · exact (mem_ball_zero_iff.1 (blaschke_ball ha (mem_ball_zero_iff.2 h)).1).le
    · exact (norm_blaschke_of_norm_eq_one ha h).le
  refine ⟨h1, ?_⟩
  have h2 := one_sub_conj_mul_ne_zero (a := -a) (by rwa [norm_neg]) h1
  rw [blaschke, div_eq_iff h2, map_neg]
  have h3 : blaschke a z * (1 - conj a * z) = z - a := div_mul_cancel₀ _ h0
  linear_combination h3

/-- The factor `blaschke a` is a bijection of the disc. -/
theorem bijOn_blaschke {a : ℂ} (ha : ‖a‖ < 1) : BijOn (blaschke a) (ball 0 1) (ball 0 1) := by
  refine InvOn.bijOn (f' := blaschke (-a)) ⟨fun t ht => (blaschke_ball ha ht).2, fun t ht => ?_⟩
    (fun t ht => (blaschke_ball ha ht).1) fun t ht => (blaschke_ball (by rwa [norm_neg]) ht).1
  simpa using (blaschke_ball (a := -a) (by rwa [norm_neg]) ht).2

/-- A rotation is a bijection of the disc. -/
theorem bijOn_mul_ball {b : ℂ} (hb : ‖b‖ = 1) : BijOn (b * ·) (ball 0 1) (ball 0 1) := by
  have h {b : ℂ} (hb : ‖b‖ = 1) : MapsTo (b * ·) (ball 0 1) (ball 0 1) := fun t ht => by
    simpa [hb] using ht
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  exact InvOn.bijOn ⟨fun t _ => inv_mul_cancel_left₀ hb0 t, fun t _ => mul_inv_cancel_left₀ hb0 t⟩
    (h hb) (h (by simp [hb]))

/-- The number `exp i` is no root of unity. -/
theorem exp_I_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (Circle.exp 1 : ℂ) ^ n ≠ 1 := by
  intro h
  rw [Circle.coe_exp, ofReal_one, one_mul, ← exp_nat_mul, exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have h1 : (n : ℝ) = k * (2 * Real.pi) := by
    have := congrArg im hk
    simpa using this
  have hk0 : (k : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h1
    exact hn (by exact_mod_cast h1)
  refine irrational_pi ⟨n / (2 * k), ?_⟩
  push_cast
  rw [h1]
  field_simp

/-- **An invariant disc is a covering of the standard disc.**  The disc is given by its coordinates
`v = (x, y, z, w)` and `q` in the resolved conifold, where `z = y q` and `w = x q`. -/
theorem exists_eq_discMap_of_invariant {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
    {ε : ℝ} {v : ℂ → Fin 4 → ℂ} {q : ℂ → OnePoint ℂ} (hv : DiffContOnCl ℂ v (ball 0 1))
    (hq : ContinuousOn q (closedBall 0 1))
    (hX : ∀ t ∈ closedBall (0 : ℂ) 1, (q t = ∞ → v t 0 = 0 ∧ v t 1 = 0) ∧
      ∀ ζ : ℂ, q t = ζ → v t 2 = v t 1 * ζ ∧ v t 3 = v t 0 * ζ)
    (hL : ∀ u : ℂ, ‖u‖ = 1 → ∃ ζ : ℂ, q u = ζ ∧ ![v u 0, v u 1, ζ] ∈ brane P Q ε)
    (hS : ∀ c : Circle, ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (ball 0 1) ∧ BijOn φ (ball 0 1) (ball 0 1) ∧
      ∀ t ∈ closedBall (0 : ℂ) 1, v (φ t) = ![c ^ Q * v t 0, c ^ P * v t 1, (c : ℂ)⁻¹ ^ Q * v t 2,
        (c : ℂ)⁻¹ ^ P * v t 3]) :
    ∃ μ : ℕ, 0 < μ ∧ ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (ball 0 1) ∧ BijOn φ (ball 0 1) (ball 0 1) ∧
      ∀ t ∈ closedBall (0 : ℂ) 1, q t = (0 : ℂ) ∧ ![v t 0, v t 1, 0] = discMap P Q μ (φ t) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  set c : Circle := Circle.exp 1
  have hc0 : (c : ℂ) ≠ 0 := c.coe_ne_zero
  have hc (n : ℕ) (hn : n ≠ 0) : (c : ℂ) ^ n ≠ 1 := exp_I_pow_ne_one hn
  have hbd (u : ℂ) (hu : ‖u‖ = 1) : v u 1 ≠ 0 := by
    obtain ⟨ζ, -, h⟩ := hL u hu
    exact (mem_brane_iff.1 h).1
  obtain ⟨φ, hφd, hφb, hφ⟩ := hS c
  -- a fixed point, which lies inside
  have hφm : MapsTo φ (closedBall 0 1) (closedBall 0 1) := by
    rw [← hcl]
    exact hφb.mapsTo.closure_of_continuousOn hφd.continuousOn
  obtain ⟨p, hp, hpp⟩ := KashaevVolumeConjecture.exists_fixedPoint_of_convex
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _) ⟨0, by simp⟩
    (hcl ▸ hφd.continuousOn) hφm
  have hvp : v p 1 = 0 := by
    have h1 : v p 1 = c ^ P * v p 1 := by
      simpa [hpp] using congrFun (hφ p hp) 1
    have h2 : ((c : ℂ) ^ P - 1) * v p 1 = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hc P hP.ne'))
  have hp1 : ‖p‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hp) fun h => hbd p h hvp
  have hp1' : ‖-p‖ < 1 := by rwa [norm_neg]
  -- move it to the centre
  have hψ (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) 1) :
      blaschke (-p) t ∈ closedBall (0 : ℂ) 1 ∧ blaschke p (blaschke (-p) t) = t := by
    simpa using blaschke_closedBall hp1' ht
  have hψb (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : blaschke (-p) t ∈ ball (0 : ℂ) 1 :=
    (blaschke_ball hp1' ht).1
  have hψ0 : blaschke (-p) 0 = p := by simp [blaschke]
  set w : ℂ → Fin 4 → ℂ := v ∘ blaschke (-p)
  have hw : DiffContOnCl ℂ w (ball 0 1) := hv.comp (diffContOnCl_blaschke hp1') hψb
  obtain ⟨k, hk, hkφ⟩ : ∃ k : ℂ, ‖k‖ = 1 ∧
      ∀ t ∈ ball (0 : ℂ) 1, φ (blaschke (-p) t) = blaschke (-p) (k * t) := by
    have hb : BijOn (blaschke p ∘ φ ∘ blaschke (-p)) (ball 0 1) (ball 0 1) :=
      (bijOn_blaschke hp1).comp (hφb.comp (bijOn_blaschke hp1'))
    obtain ⟨a, k, ha, hk, hak⟩ := exists_eq_blaschke_of_bijOn (φ := blaschke p ∘ φ ∘ blaschke (-p))
      ((diffContOnCl_blaschke hp1).differentiableOn.comp (hφd.differentiableOn.comp
        (diffContOnCl_blaschke hp1').differentiableOn hψb) fun t ht => hφb.mapsTo (hψb t ht)) hb
    have ha0 : a = 0 := by
      have := hak (mem_ball_self one_pos)
      simp only [Function.comp_apply, hψ0, hpp] at this
      have hk0 : k ≠ 0 := fun h => by simp [h] at hk
      simpa [blaschke, hk0, eq_comm] using this
    refine ⟨k, hk, fun t ht => ?_⟩
    have h1 : blaschke p (φ (blaschke (-p) t)) = k * t := by
      simpa [ha0, blaschke] using hak ht
    rw [← h1]
    exact ((blaschke_ball hp1 (hφb.mapsTo (hψb t ht))).2).symm
  have hk0 : k ≠ 0 := fun h => by simp [h] at hk
  have hkb {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : k * t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hk, one_mul]
    exact mem_ball_zero_iff.1 ht
  have hwk (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : w (k * t) =
      ![c ^ Q * w t 0, c ^ P * w t 1, (c : ℂ)⁻¹ ^ Q * w t 2, (c : ℂ)⁻¹ ^ P * w t 3] :=
    (congrArg v (hkφ t ht).symm).trans (hφ _ (hψ t (ball_subset_closedBall ht)).1)
  have hwi (i : Fin 4) : DiffContOnCl ℂ (fun t => w t i) (ball 0 1) :=
    ⟨differentiableOn_pi.1 hw.1 i, continuousOn_pi.1 hw.2 i⟩
  have hw1 : w 1 1 ≠ 0 := hbd _ (norm_blaschke_of_norm_eq_one hp1' norm_one)
  have hkn (n : ℕ) (hn : n ≠ 0) : k ^ n ≠ 1 := by
    intro h
    have h1 (m : ℕ) (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :
        k ^ m * t ∈ ball (0 : ℂ) 1 ∧ w (k ^ m * t) 1 = (c : ℂ) ^ (P * m) * w t 1 := by
      induction m with
      | zero => simpa using ht
      | succ m ih =>
        rw [pow_succ', mul_assoc]
        refine ⟨hkb ih.1, (congrFun (hwk _ ih.1) 1).trans ?_⟩
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [ih.2]
        ring
    have h2 : EqOn (fun t => w t 1) (fun _ => 0) (ball 0 1) := fun t ht => by
      have h3 := (h1 n t ht).2
      rw [h, one_mul] at h3
      have h4 : ((c : ℂ) ^ (P * n) - 1) * w t 1 = 0 := by linear_combination -h3
      exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (hc _ (mul_ne_zero hP.ne' hn)))
    exact hw1 (h2.of_subset_closure (hcl ▸ (hwi 1).continuousOn) continuousOn_const
      ball_subset_closedBall hcl.ge (by simp))
  -- so all coordinates are powers
  obtain ⟨l, α, hα, hx⟩ := exists_eq_mul_pow_of_turn (hwi 0) hk0 hkn (κ := (c : ℂ) ^ Q)
    fun t ht => by simpa using congrFun (hwk t ht) 0
  obtain ⟨n, β, hβ, hy⟩ := exists_eq_mul_pow_of_turn (hwi 1) hk0 hkn (κ := (c : ℂ) ^ P)
    fun t ht => by simpa using congrFun (hwk t ht) 1
  obtain ⟨m, γ, hγ, hz⟩ := exists_eq_mul_pow_of_turn (hwi 2) hk0 hkn (κ := (c : ℂ)⁻¹ ^ Q)
    fun t ht => by simpa using congrFun (hwk t ht) 2
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hw1 (by simpa using hy 1 (by simp))
  have hkP := hβ hβ0
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hc P hP.ne' (by simpa using hkP.symm)
  have hγ0 : γ = 0 := by
    by_contra h
    have h1 : k ^ (n * Q + m * P) = 1 := by
      rw [pow_add, pow_mul, pow_mul, hkP, hγ h, ← pow_mul, ← pow_mul, mul_comm P, ← mul_pow,
        mul_inv_cancel₀ hc0, one_pow]
    exact hkn _ (by positivity) h1
  have hq0 (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) 1) (ht0 : t ≠ 0) :
      q (blaschke (-p) t) = (0 : ℂ) := by
    have h1 : w t 1 ≠ 0 := by
      rw [hy t ht]
      exact mul_ne_zero hβ0 (pow_ne_zero _ ht0)
    obtain ⟨h2, h3⟩ := hX _ (hψ t ht).1
    induction h4 : q (blaschke (-p) t) using OnePoint.rec with
    | infty => exact (h1 (h2 h4).2).elim
    | coe ζ =>
      have h5 : w t 1 * ζ = 0 := by
        rw [← show w t 2 = w t 1 * ζ from (h3 ζ h4).1, hz t ht, hγ0, zero_mul]
      rw [(mul_eq_zero.1 h5).resolve_left h1]
  obtain ⟨θ, hθ0, hθ1⟩ : ∃ θ : ℝ, α = exp (Q * θ * I) ∧ β = exp (P * θ * I) := by
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    obtain ⟨ζ, h2, h3⟩ := hL _ (norm_blaschke_of_norm_eq_one hp1' norm_one)
    obtain rfl : ζ = 0 := OnePoint.coe_injective (h2.symm.trans (hq0 1 h1 one_ne_zero))
    obtain ⟨θ, h4, h5⟩ := (mem_brane_zero_iff hQ).1 h3
    exact ⟨θ, (show α = w 1 0 by simpa using (hx 1 h1).symm).trans h4,
      (show β = w 1 1 by simpa using (hy 1 h1).symm).trans h5⟩
  have hln : l * P = n * Q := pow_injective_of_ne_one hk0 hkn (by
    simp only [pow_mul]
    rw [hα (hθ0 ▸ exp_ne_zero _), hkP, ← pow_mul, ← pow_mul, mul_comm])
  obtain ⟨μ, rfl⟩ : Q ∣ l := hPQ.symm.dvd_of_dvd_mul_right ⟨n, hln.trans (mul_comm n Q)⟩
  obtain rfl : n = P * μ := Nat.eq_of_mul_eq_mul_right hQ (by rw [← hln]; ring)
  have hμ : 0 < μ := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn0)
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hq1 (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) 1) : q (blaschke (-p) t) = (0 : ℂ) := by
    rcases eq_or_ne t 0 with rfl | ht0
    · have h1 : ContinuousAt (q ∘ blaschke (-p)) 0 :=
        (hq.comp (hcl ▸ (diffContOnCl_blaschke hp1').continuousOn)
          fun t ht => (hψ t ht).1).continuousAt (closedBall_mem_nhds _ one_pos)
      refine tendsto_nhds_unique (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds (0 : ℂ) one_pos)] with t h2 h3 using (hq0 t h3 h2).symm
    · exact hq0 t ht ht0
  have hb : ‖exp (θ / μ * I)‖ = 1 := by exact_mod_cast norm_exp_ofReal_mul_I (θ / μ)
  refine ⟨μ, hμ, fun t => exp (θ / μ * I) * blaschke p t,
    (diffContOnCl_blaschke hp1).const_smul (exp (θ / μ * I)), ?_, fun t ht => ?_⟩
  · exact (bijOn_mul_ball hb).comp (bijOn_blaschke hp1)
  · obtain ⟨h1, h2⟩ := blaschke_closedBall hp1 ht
    have h3 (i : Fin 4) : v t i = w (blaschke p t) i := by
      simp only [w, Function.comp_apply, h2]
    refine ⟨h2 ▸ hq1 _ h1, ?_⟩
    rw [h3, h3, hx _ h1, hy _ h1, discMap, mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul, hθ0, hθ1]
    push_cast
    field_simp

end GromovWitten.FixedMaps
