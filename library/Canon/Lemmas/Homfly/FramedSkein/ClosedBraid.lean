/-
The bands of a closed braid in the thickened annulus.
-/
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Skein.FramedLink
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The bands of a closed braid in the thickened annulus

The closed braid of a word is drawn in the thickened annulus `(S¹ × ℝ) × ℝ`: the angle, the
opposite of the radius, and the height.  It is framed by the annulus: each band extends its strand
in the direction of the annulus only.

## Main results

* `Homfly.ClosedBraidBand.eq_of_strand_im_eq`: distinct strands at equal heights lie at distance
  at least `1` from each other.
* `Homfly.ClosedBraidBand.isBandFamily`: the bands form a family of bands.
-/

noncomputable section

namespace Homfly.ClosedBraidBand

open Braid Braid.ClosedBraid
open scoped Manifold ContDiff

variable {n : ℕ}

/-- Of two moving points at the same height, the real parts differ by at least `1`. -/
theorem eq_of_halfTurn_im_eq (a : Fin (n - 1) × Bool) {k k' : Fin n} {s : ℝ}
    (him : (halfTurn a k s).im = (halfTurn a k' s).im)
    (hre : |(halfTurn a k s).re - (halfTurn a k' s).re| < 1) : k = k' := by
  set z := Complex.exp (turnAngle a.2 s * Complex.I) with hz
  have hn : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, Complex.norm_exp_ofReal_mul_I,
      one_pow]
  have cases_zero : z.im = 0 → z.re = 1 ∨ z.re = -1 := fun h => by
    rw [h, mul_zero, add_zero] at hn
    exact mul_self_eq_one_iff.1 hn
  have nat_eq : ∀ p q : ℕ, |(p : ℝ) - q| < 1 → p = q := fun p q h => by
    rw [abs_lt] at h
    rcases lt_trichotomy p q with hl | hl | hl
    · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hl
      linarith
    · exact hl
    · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hl
      linarith
  by_cases hk : k.val = a.1.val
  · by_cases hk' : k'.val = a.1.val + 1
    · rw [halfTurn_left a hk, halfTurn_right a hk', ← hz] at him hre
      simp at him hre
      have h0 : z.im = 0 := by linarith
      rcases cases_zero h0 with h | h <;> rw [h, abs_lt] at hre <;> linarith [hre.1, hre.2]
    · by_cases hk'' : k'.val = a.1.val
      · exact Fin.ext (hk.trans hk''.symm)
      · rw [halfTurn_left a hk, halfTurn_other a hk'' hk', ← hz] at him hre
        simp at him hre
        exfalso
        rcases cases_zero (by linarith) with h | h <;> rw [h] at hre <;> norm_num at hre
        · exact hk'' (nat_eq _ _ (by rw [abs_lt] at hre ⊢; push_cast; constructor <;> linarith))
        · exact hk' (nat_eq _ _ (by rw [abs_lt] at hre ⊢; push_cast; constructor <;> linarith))
  · by_cases hk1 : k.val = a.1.val + 1
    · by_cases hk' : k'.val = a.1.val
      · rw [halfTurn_right a hk1, halfTurn_left a hk', ← hz] at him hre
        simp at him hre
        have h0 : z.im = 0 := by linarith
        rcases cases_zero h0 with h | h <;> rw [h, abs_lt] at hre <;> linarith [hre.1, hre.2]
      · by_cases hk'' : k'.val = a.1.val + 1
        · exact Fin.ext (hk1.trans hk''.symm)
        · rw [halfTurn_right a hk1, halfTurn_other a hk' hk'', ← hz] at him hre
          simp at him hre
          exfalso
          rcases cases_zero (by linarith) with h | h <;> rw [h] at hre <;> norm_num at hre
          · exact hk'' (nat_eq _ _ (by rw [abs_lt] at hre ⊢; push_cast; constructor <;> linarith))
          · exact hk' (nat_eq _ _ (by rw [abs_lt] at hre ⊢; push_cast; constructor <;> linarith))
    · by_cases hk' : k'.val = a.1.val
      · rw [halfTurn_other a hk hk1, halfTurn_left a hk', ← hz] at him hre
        simp at him hre
        exfalso
        rcases cases_zero (by linarith) with h | h <;> rw [h] at hre <;> norm_num at hre
        · exact hk (nat_eq _ _ (by rw [abs_lt] at hre ⊢; push_cast; constructor <;> linarith))
        · exact hk1 (nat_eq _ _ (by rw [abs_lt] at hre ⊢; push_cast; constructor <;> linarith))
      · by_cases hk'' : k'.val = a.1.val + 1
        · rw [halfTurn_other a hk hk1, halfTurn_right a hk'', ← hz] at him hre
          simp at him hre
          exfalso
          rcases cases_zero (by linarith) with h | h <;> rw [h] at hre <;> norm_num at hre
          · exact hk1 (nat_eq _ _ (by rw [abs_lt] at hre ⊢; push_cast; constructor <;> linarith))
          · exact hk (nat_eq _ _ (by rw [abs_lt] at hre ⊢; push_cast; constructor <;> linarith))
        · rw [halfTurn_other a hk hk1, halfTurn_other a hk' hk''] at hre
          exact Fin.ext (nat_eq _ _ (by simpa using hre))

/-- Distinct strands at the same depth and the same height lie at distance at least `1` from
each other. -/
theorem eq_of_strand_im_eq (w : List (Fin (n - 1) × Bool)) :
    ∀ {k k' : Fin n} {t : ℝ}, (strand w k t).im = (strand w k' t).im →
      |(strand w k t).re - (strand w k' t).re| < 1 → k = k' := by
  induction w with
  | nil =>
    intro k k' t _ hre
    simp [strand, abs_lt] at hre
    rcases lt_trichotomy (k : ℕ) k' with hl | hl | hl
    · have : (k : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast hl
      linarith
    · exact Fin.ext hl
    · have : (k' : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hl
      linarith
  | cons a w ih =>
    intro k k' t him hre
    by_cases ht : t ≤ 1
    · simp only [strand, if_pos ht] at him hre
      exact eq_of_halfTurn_im_eq a him hre
    · simp only [strand, if_neg ht] at him hre
      exact (BraidGroup.adjSwap n a.1).injective (ih him hre)

/-- Two strands of a closed braid at the same angle and height, at distance less than `1`, are
one strand. -/
theorem eq_of_strandPos_snd_eq (w : List (Fin (n - 1) × Bool)) {k k' : Fin n} {θ : ℝ}
    (hz : (strandPos w k θ).2 = (strandPos w k' θ).2)
    (hr : |(strandPos w k θ).1 - (strandPos w k' θ).1| < 1) : k = k' := by
  refine (strandPerm w ^ ⌊θ / (2 * Real.pi)⌋).injective (eq_of_strand_im_eq w (neg_injective hz) ?_)
  simp only [strandPos, pagePos] at hr
  rwa [show ∀ a b c : ℝ, (a - b) - (a - c) = -(b - c) from fun _ _ _ => by ring, abs_neg] at hr

section

attribute [local instance] finrank_real_complex_fact'

/-- The inclusion of the circle into the plane is smooth. -/
theorem contMDiff_circleCoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  contMDiff_coe_sphere

end

/-- The angle of the point of parameter `x` on the component which starts in the slot `k`. -/
def angle (w : List (Fin (n - 1) × Bool)) (k : Fin n) (x : ℝ) : ℝ :=
  2 * Real.pi * Function.minimalPeriod (strandPerm w) k * x

/-- The band of the component of the closed braid of `w` which starts in the slot `k`: at the
parameters `(x, t)` it lies at the angle of `x`, at the opposite of the radius of the strand moved
by `t / 8`, and at the height of the strand. -/
def band (w : List (Fin (n - 1) × Bool)) (k : Fin n) (p : ℝ × ℝ) : (Circle × ℝ) × ℝ :=
  ((Circle.exp (angle w k p.1), -(strandPos w k (angle w k p.1)).1 + 8⁻¹ * p.2),
    (strandPos w k (angle w k p.1)).2)

/-- After `q` turns a strand goes on from the slot `ρ^q k`. -/
theorem strandPos_add_turns (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) (q : ℤ) :
    strandPos w k (θ + q * (2 * Real.pi)) = strandPos w ((strandPerm w ^ q) k) θ := by
  induction q using Int.induction_on generalizing k with
  | zero => simp
  | succ i ih =>
    rw [show θ + ((i + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        θ + (i : ℤ) * (2 * Real.pi) + 2 * Real.pi by push_cast; ring,
      strandPos_add_two_pi, ih, ← Equiv.Perm.mul_apply, ← zpow_add_one]
  | pred i ih =>
    have h := strandPos_add_two_pi w ((strandPerm w)⁻¹ k) (θ + ((-i - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [show θ + ((-i - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        θ + ((-i : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
    rw [← h, ih, zpow_sub_one, Equiv.Perm.mul_apply]
    rfl

/-- The strand of a component returns after its period. -/
theorem pow_minimalPeriod (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    (strandPerm w ^ (Function.minimalPeriod (strandPerm w) k : ℤ)) k = k := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

/-- The period of a slot is positive. -/
theorem minimalPeriod_pos (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    0 < Function.minimalPeriod (strandPerm w) k := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos (strandPerm w)) ?_
  show (⇑(strandPerm w))^[orderOf (strandPerm w)] k = k
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- The bands of the closed braid of a word form a family of bands in the thickened annulus, one
band for each base slot. -/
theorem isBandFamily (w : List (Fin (n - 1) × Bool)) {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k) :
    Skein.IsBandFamily ((((𝓡 1).prod 𝓘(ℝ, ℝ))).prod 𝓘(ℝ, ℝ))
      fun c => band w (f c) := by
  have hθ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => angle w k p.1 := fun k =>
    ContDiff.mul (𝕜 := ℝ) (contDiff_const (c := 2 * Real.pi * Function.minimalPeriod (strandPerm w) k))
      contDiff_fst
  have hpos : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => strandPos w k (angle w k p.1) := fun k =>
    (contDiff_strandPos w k).comp (hθ k)
  refine ⟨fun c => ?_, fun c s t => ?_, fun c s t _ => ?_, fun c c' s t s' t' ht ht' h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · exact ((contMDiff_circleExp.comp (hθ _).contMDiff).prodMk
      (((hpos (f c)).fst.neg.add (contDiff_const.mul contDiff_snd)).contMDiff)).prodMk
      (hpos (f c)).snd.contMDiff
  · have hs : angle w (f c) (s + 1) = angle w (f c) s +
        ((Function.minimalPeriod (strandPerm w) (f c) : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [angle]; push_cast; ring
    simp only [band, hs, strandPos_add_turns, pow_minimalPeriod]
    refine Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨_, rfl⟩) rfl) rfl
  · set k := f c
    have hd : 0 < (Function.minimalPeriod (strandPerm w) k : ℝ) := by
      exact_mod_cast minimalPeriod_pos w k
    let flat : (Circle × ℝ) × ℝ → ℂ × ℝ := fun x => ((x.1.1 : ℂ), x.1.2)
    have hflat : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ flat :=
      ContMDiff.prodMk_space
        ((contMDiff_circleCoe).comp (contMDiff_fst.comp contMDiff_fst))
        (contMDiff_snd.comp contMDiff_fst)
    have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (band w k) :=
      ((contMDiff_circleExp.comp (hθ _).contMDiff).prodMk
        (((hpos k).fst.neg.add (contDiff_const.mul contDiff_snd)).contMDiff)).prodMk
        (hpos k).snd.contMDiff
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ) (flat ∘ band w k) (s, t) =
        (mfderiv _ 𝓘(ℝ, ℂ × ℝ) flat (band w k (s, t))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) _ (band w k) (s, t)) :=
      mfderiv_comp (s, t) (hflat.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
    refine Function.Injective.of_comp (f := mfderiv _ 𝓘(ℝ, ℂ × ℝ) flat (band w k (s, t))) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hc, mfderiv_eq_fderiv]
    have hy : DifferentiableAt ℝ (fun x : ℝ => -(strandPos w k (angle w k x)).1) s := by
      have : ContDiff ℝ ∞ fun x : ℝ => -(strandPos w k (angle w k x)).1 :=
        ((contDiff_strandPos w k).comp (contDiff_const.mul contDiff_id)).fst.neg
      exact this.contDiffAt.differentiableAt (by simp)
    have hang : HasDerivAt (angle w k) (2 * Real.pi * Function.minimalPeriod (strandPerm w) k) s :=
      ((hasDerivAt_id s).const_mul _).congr_deriv (mul_one _)
    have he := (hang.ofReal_comp.mul_const Complex.I).cexp.hasFDerivAt.comp
      ((s, t) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))
    have hy' := (hy.hasFDerivAt.comp ((s, t) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, t) : ℝ × ℝ))).const_mul (8⁻¹ : ℝ))
    have hfd := (he.prodMk hy').fderiv
    have heq : flat ∘ band w k = fun p : ℝ × ℝ => (Complex.exp ((angle w k p.1 : ℂ) * Complex.I),
        -(strandPos w k (angle w k p.1)).1 + 8⁻¹ * p.2) := by
      funext p
      simp [flat, band, Circle.coe_exp]
    rw [heq]
    erw [hfd]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    simp [Function.comp_def, LinearMap.toSpanSingleton_apply,
      Complex.exp_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero] at h1
    replace h1 : v.1 = 0 := h1.resolve_right (minimalPeriod_pos w k).ne'
    change fderiv ℝ (fun x => -(strandPos w k (angle w k x)).1) s v.1 + 8⁻¹ * v.2 = 0 at h2
    rw [h1, map_zero, zero_add, mul_eq_zero] at h2
    replace h2 : v.2 = 0 := h2.resolve_left (by norm_num)
    exact Prod.ext h1 h2
  · simp only [band, Prod.mk.injEq, Circle.exp_eq_exp] at h
    obtain ⟨⟨⟨q, hq⟩, hy⟩, hz⟩ := h
    rw [hq, strandPos_add_turns] at hy hz
    have hk := eq_of_strandPos_snd_eq w hz (by
      rw [show (strandPos w ((strandPerm w ^ q) (f c)) (angle w (f c') s')).1 -
          (strandPos w (f c') (angle w (f c') s')).1 = 8⁻¹ * t - 8⁻¹ * t' by linarith, abs_lt]
      rw [abs_le] at ht ht'
      constructor <;> linarith)
    have hcc : c = c' := (hf (f c')).unique ⟨q, hk⟩ (Equiv.Perm.SameCycle.refl _ _)
    subst hcc
    refine ⟨rfl, by rw [hk] at hy; linarith, ?_⟩
    have hdvd : (Function.minimalPeriod (strandPerm w) (f c) : ℤ) ∣ q := by
      set d := Function.minimalPeriod (strandPerm w) (f c)
      have hd : (0 : ℤ) < d := by exact_mod_cast minimalPeriod_pos w (f c)
      obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg q hd.ne')
      have hsplit : (strandPerm w ^ q) (f c) = (⇑(strandPerm w))^[r] (f c) := by
        conv_lhs => rw [← Int.emod_add_mul_ediv q d, zpow_add, Equiv.Perm.mul_apply, zpow_mul]
        rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_minimalPeriod w (f c)), hr,
          zpow_natCast, Equiv.Perm.coe_pow]
      have hr0 : r = 0 := by
        by_contra hr0
        refine absurd (Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hr0)
          (hsplit.symm.trans hk)) (not_le.2 ?_)
        have := Int.emod_lt_of_pos q hd
        rw [hr] at this
        exact_mod_cast this
      exact Int.dvd_of_emod_eq_zero (by rw [hr, hr0]; rfl)
    obtain ⟨l, rfl⟩ := hdvd
    have hd : 0 < (Function.minimalPeriod (strandPerm w) (f c) : ℝ) := by
      exact_mod_cast minimalPeriod_pos w (f c)
    refine ⟨-l, ?_⟩
    simp only [angle] at hq
    push_cast at hq ⊢
    have hne : 2 * Real.pi * (Function.minimalPeriod (strandPerm w) (f c) : ℝ) ≠ 0 := by positivity
    refine mul_left_cancel₀ hne ?_
    linarith

end Homfly.ClosedBraidBand
