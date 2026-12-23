/-
Bands of loops of configurations with cross-sections tilted along the first circle.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tilted bands over loops of configurations of the circle times a line

The cross-section of the band of the strand `k` at the angle `θ` may be tilted: its point of
parameter `t` lies at the angle `θ + t s k θ` of the first circle, on the curve `y k` moved by
`ε t`, at the height `g k θ`.  For tilts of slope less than `1` these are families of bands, and
a family of tilts is an isotopy.

## Main definitions

* `Homfly.TorusLoop.tilted π y g s ε k`: the tilted band through the slot `k`.
* `Homfly.TorusLoop.IsTilt π y g s ε`: the conditions which make the tilted bands disjoint.

## Main results

* `Homfly.TorusLoop.bandSet_tilted`: the set which tilted bands sweep out.
* `Homfly.TorusLoop.mk_tilted_eq`: tilted bands have the class of the loop.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable {n : ℕ}

/-- The point of parameter `t` of the tilted cross-section of the strand `k` at the angle `θ`. -/
def tiltPoint (y g s : Fin n → ℝ → ℝ) (ε : ℝ) (k : Fin n) (θ t : ℝ) : (Circle × Circle) × ℝ :=
  ((Circle.exp (θ + s k θ * t), Circle.exp (y k (θ + s k θ * t) + ε * t)), g k θ)

/-- The tilted band through the slot `k`. -/
def tilted (π : Equiv.Perm (Fin n)) (y g s : Fin n → ℝ → ℝ) (ε : ℝ) (k : Fin n) (p : ℝ × ℝ) :
    (Circle × Circle) × ℝ :=
  tiltPoint y g s ε k (angle π k p.1) p.2

variable {π : Equiv.Perm (Fin n)} {y g s : Fin n → ℝ → ℝ} {ε : ℝ}

/-- The tilts `s` make bands over the loop with the heights `g`: they are smooth, of slope less
than `1`, relabelled by turns, and distinct strands give disjoint cross-sections. -/
structure IsTilt (π : Equiv.Perm (Fin n)) (y g s : Fin n → ℝ → ℝ) (ε : ℝ) : Prop where
  /-- The half-width is positive. -/
  pos : 0 < ε
  /-- The half-width is small. -/
  lt_one : ε < 1
  /-- The loop below. -/
  loop : IsLoop π y g
  /-- The tilts are smooth. -/
  contDiff_s : ∀ k, ContDiff ℝ ∞ (s k)
  /-- The tilts have slopes less than `1`. -/
  deriv_lt : ∀ k θ, |deriv (s k) θ| < 1
  /-- The tilts are relabelled by turns. -/
  shift_s : ∀ k θ, s k (θ + 2 * Real.pi) = s (π k) θ
  /-- Two cross-sections which meet belong to one strand. -/
  sep : ∀ k k' θ θ' t t', |t| ≤ 1 → |t'| ≤ 1 → θ + s k θ * t = θ' + s k' θ' * t' →
    Circle.exp (y k (θ + s k θ * t) + ε * t) = Circle.exp (y k' (θ + s k θ * t) + ε * t') →
    g k θ = g k' θ' → k = k'

/-- After `q` turns a tilted cross-section is that of the slot `π ^ q k`. -/
theorem tiltPoint_add_turns (H : IsLoop π y g) (hs : ∀ k θ, s k (θ + 2 * Real.pi) = s (π k) θ)
    (k : Fin n) (θ t : ℝ) (q : ℤ) :
    tiltPoint y g s ε k (θ + q * (2 * Real.pi)) t = tiltPoint y g s ε ((π ^ q) k) θ t := by
  simp only [tiltPoint, shift_zpow hs q k θ]
  rw [add_right_comm, Circle.exp_add (θ + s ((π ^ q) k) θ * t), Circle.exp_int_mul_two_pi, mul_one,
    Circle.exp_add (y k _), (add_turns H k _ q).1, ← Circle.exp_add, (add_turns H k θ q).2]

/-- Increasing maps with slope less than `1` in absolute value added: injective. -/
theorem strictMono_add_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h : ∀ x, |deriv f x| < 1)
    {t : ℝ} (ht : |t| ≤ 1) : StrictMono fun x => x + f x * t := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [show deriv (fun x => x + f x * t) x = 1 + deriv f x * t from
    ((hasDerivAt_id x).add ((hf x).hasDerivAt.mul_const t)).deriv]
  have h' := abs_mul (deriv f x) t
  have := neg_abs_le (deriv f x * t)
  nlinarith [abs_nonneg (deriv f x), abs_nonneg t, h x]

/-- The tilted bands through base slots form a family of bands. -/
theorem isBandFamily_tilted (T : IsTilt π y g s ε) {m : ℕ} {f : Fin m → Fin n}
    (hf : IsBase π f) : IsBandFamily Model fun c => tilted π y g s ε (f c) := by
  have H := T.loop
  have hA : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => angle π k p.1 := fun k =>
    ContDiff.mul (𝕜 := ℝ) (contDiff_const (c := 2 * Real.pi * Function.minimalPeriod π k))
      contDiff_fst
  have hB : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => angle π k p.1 + s k (angle π k p.1) * p.2 :=
    fun k => (hA k).add (((T.contDiff_s k).comp (hA k)).mul contDiff_snd)
  have hC : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      y k (angle π k p.1 + s k (angle π k p.1) * p.2) + ε * p.2 := fun k =>
    ((H.contDiff_y k).comp (hB k)).add (contDiff_const.mul contDiff_snd)
  have hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) Model ∞ (tilted π y g s ε k) := fun k =>
    ((contMDiff_circleExp.comp (hB k).contMDiff).prodMk
      (contMDiff_circleExp.comp (hC k).contMDiff)).prodMk
      ((H.contDiff_h k).comp (hA k)).contMDiff
  refine ⟨fun c => hsm (f c), fun c x t => ?_, fun c x t ht => ?_,
    fun c c' x t x' t' ht ht' he => ?_, fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · have hs : angle π (f c) (x + 1) = angle π (f c) x +
        ((Function.minimalPeriod π (f c) : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [angle]; push_cast; ring
    show tiltPoint y g s ε (f c) (angle π (f c) (x + 1)) t = _
    rw [hs, tiltPoint_add_turns H T.shift_s, pow_period]
    rfl
  · set k := f c
    let flat : (Circle × Circle) × ℝ → ℂ × ℂ := fun x => ((x.1.1 : ℂ), (x.1.2 : ℂ))
    have hflat : ContMDiff Model 𝓘(ℝ, ℂ × ℂ) ∞ flat :=
      ContMDiff.prodMk_space
        (ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_fst.comp contMDiff_fst))
        (ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_snd.comp contMDiff_fst))
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) (flat ∘ tilted π y g s ε k) (x, t) =
        (mfderiv Model 𝓘(ℝ, ℂ × ℂ) flat (tilted π y g s ε k (x, t))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) Model (tilted π y g s ε k) (x, t)) :=
      mfderiv_comp (x, t) (hflat.mdifferentiableAt (by simp))
        ((hsm k).mdifferentiableAt (by simp))
    refine Function.Injective.of_comp
      (f := mfderiv Model 𝓘(ℝ, ℂ × ℂ) flat (tilted π y g s ε k (x, t))) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hc, mfderiv_eq_fderiv]
    set θ := angle π k x
    set P := 2 * Real.pi * (Function.minimalPeriod π k : ℝ) with hP
    have hP0 : 0 < P := mul_pos Real.two_pi_pos (by exact_mod_cast period_pos π k)
    have dA : HasFDerivAt (fun p : ℝ × ℝ => angle π k p.1)
        (P • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, t) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, t) : ℝ × ℝ))).const_mul P
    have dS : HasDerivAt (s k) (deriv (s k) θ) θ :=
      ((T.contDiff_s k).differentiable (by simp) θ).hasDerivAt
    have dB := dA.add ((dS.comp_hasFDerivAt ((x, t) : ℝ × ℝ) dA).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, t) : ℝ × ℝ))))
    have dY : HasDerivAt (y k) (deriv (y k) (θ + s k θ * t)) (θ + s k θ * t) :=
      ((H.contDiff_y k).differentiable (by simp) _).hasDerivAt
    have dC := (dY.comp_hasFDerivAt ((x, t) : ℝ × ℝ) dB).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, t) : ℝ × ℝ))).const_mul ε)
    have he := ((Complex.ofRealCLM.hasFDerivAt.comp ((x, t) : ℝ × ℝ) dB).mul_const Complex.I).cexp
    have he' := ((Complex.ofRealCLM.hasFDerivAt.comp ((x, t) : ℝ × ℝ) dC).mul_const Complex.I).cexp
    have heq : flat ∘ tilted π y g s ε k = fun p : ℝ × ℝ =>
        (Complex.exp (((angle π k p.1 + s k (angle π k p.1) * p.2 : ℝ) : ℂ) * Complex.I),
          Complex.exp (((y k (angle π k p.1 + s k (angle π k p.1) * p.2) + ε * p.2 : ℝ) : ℂ) *
            Complex.I)) := by
      funext p
      simp [flat, tilted, tiltPoint, Circle.coe_exp, ← Complex.exp_add, add_mul]
    rw [heq]
    erw [(he.prodMk he').fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    change _ * (Complex.I * ((P * v.1 + (s k θ * v.2 + t * (deriv (s k) θ * (P * v.1))) : ℝ) : ℂ))
      = 0 at h1
    change _ * (Complex.I * ((deriv (y k) (θ + s k θ * t) *
      (P * v.1 + (s k θ * v.2 + t * (deriv (s k) θ * (P * v.1)))) + ε * v.2 : ℝ) : ℂ)) = 0 at h2
    simp only [mul_eq_zero, Complex.exp_ne_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
      false_or] at h1 h2
    rw [h1, mul_zero, zero_add, mul_eq_zero] at h2
    have hv2 : v.2 = 0 := h2.resolve_left T.pos.ne'
    rw [hv2, mul_zero, zero_add] at h1
    have hne : 0 < 1 + t * deriv (s k) θ := by
      have := abs_mul t (deriv (s k) θ)
      have := neg_abs_le (t * deriv (s k) θ)
      nlinarith [T.deriv_lt k θ, abs_nonneg t, abs_nonneg (deriv (s k) θ)]
    refine Prod.ext ?_ hv2
    have : v.1 * (P * (1 + t * deriv (s k) θ)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hP0 hne).ne'
  · simp only [tilted, tiltPoint, Prod.mk.injEq] at he
    obtain ⟨⟨hθ, hy⟩, hz⟩ := he
    obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 hθ
    set θ := angle π (f c) x
    set θ' := angle π (f c') x'
    obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁, θ = θ₁ + q * (2 * Real.pi) :=
      ⟨θ - q * (2 * Real.pi), (sub_add_cancel _ _).symm⟩
    rw [hθ₁, shift_zpow T.shift_s q (f c) θ₁] at hq hy
    rw [hθ₁, (add_turns H (f c) θ₁ q).2] at hz
    rw [add_right_comm θ₁, Circle.exp_add (y (f c) _), (add_turns H (f c) _ q).1,
      ← Circle.exp_add] at hy
    have hq' : θ₁ + s ((π ^ q) (f c)) θ₁ * t = θ' + s (f c') θ' * t' := by linarith
    rw [← hq'] at hy
    have hk := T.sep _ _ θ₁ θ' t t' ht ht' hq' hy hz
    have hcc : c = c' := (hf (f c')).unique ⟨q, hk⟩ (Equiv.Perm.SameCycle.refl _ _)
    subst hcc
    rw [hk] at hy hq'
    obtain ⟨e, he⟩ := Circle.exp_eq_exp.1 hy
    have he0 : (e : ℝ) * (2 * Real.pi) = ε * (t - t') := by linarith
    have hee : e = 0 := by
      have hlt : |(e : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        rw [he0, abs_mul, abs_of_pos T.pos]
        have : |t - t'| ≤ 2 := by rw [abs_le] at ht ht' ⊢; constructor <;> linarith
        nlinarith [Real.two_le_pi, abs_nonneg (t - t'), T.pos, T.lt_one]
      rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos,
        ← Int.cast_abs] at hlt
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [hee, Int.cast_zero, zero_mul] at he0
    have htt : t = t' := by
      rcases mul_eq_zero.1 he0.symm with h0 | h0
      · exact absurd h0 T.pos.ne'
      · linarith
    subst htt
    have hθθ : θ₁ = θ' :=
      (strictMono_add_mul ((T.contDiff_s (f c)).differentiable (by simp)) (T.deriv_lt (f c))
        ht).injective hq'
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨l, hl⟩ := period_dvd π (f c) hk
    refine ⟨-l, ?_⟩
    have hx : angle π (f c) x = angle π (f c) x' + q * (2 * Real.pi) :=
      hθ₁.trans (by rw [hθθ])
    simp only [angle, hl] at hx
    push_cast at hx ⊢
    have hne : 2 * Real.pi * (Function.minimalPeriod π (f c) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < Function.minimalPeriod π (f c) := by exact_mod_cast period_pos π (f c)
      positivity
    refine mul_left_cancel₀ hne ?_
    linarith

/-- Every cross-section is a cross-section of a band through a base slot. -/
theorem exists_tilted_eq (T : IsTilt π y g s ε) {m : ℕ} {f : Fin m → Fin n} (hf : IsBase π f)
    (k : Fin n) : ∃ c, ∃ t₀ : ℝ, ∀ θ t, tilted π y g s ε (f c)
      (t₀ + θ / (2 * Real.pi * Function.minimalPeriod π (f c)), t) = tiltPoint y g s ε k θ t := by
  obtain ⟨c, ⟨q, hq⟩, -⟩ := hf k
  refine ⟨c, q / Function.minimalPeriod π (f c), fun θ t => ?_⟩
  have hP : (Function.minimalPeriod π (f c) : ℝ) ≠ 0 := by exact_mod_cast (period_pos π (f c)).ne'
  show tiltPoint y g s ε (f c) (angle π (f c) ((q : ℝ) / Function.minimalPeriod π (f c) +
      θ / (2 * Real.pi * Function.minimalPeriod π (f c)))) t = _
  rw [show angle π (f c) ((q : ℝ) / Function.minimalPeriod π (f c) +
      θ / (2 * Real.pi * Function.minimalPeriod π (f c))) = θ + q * (2 * Real.pi) by
    simp only [angle]; field_simp; ring, tiltPoint_add_turns T.loop T.shift_s, hq]

/-- Every angle is in the turn which starts at `σ`, up to turns. -/
theorem exists_turn (σ θ : ℝ) :
    ∃ (q : ℤ) (θ₀ : ℝ), θ₀ ∈ Ico σ (σ + 2 * Real.pi) ∧ θ = θ₀ + q * (2 * Real.pi) := by
  obtain ⟨q, θ₀, h, e⟩ := exists_int_mul_add_mem_Ico (θ - σ)
  exact ⟨q, θ₀ + σ, ⟨by linarith [h.1], by linarith [h.2]⟩, by linarith⟩

/-- The tilted bands sweep out the cross-sections over one turn. -/
theorem bandSet_tilted (T : IsTilt π y g s ε) {m : ℕ} {f : Fin m → Fin n} (hf : IsBase π f)
    (σ : ℝ) : bandSet (fun c => tilted π y g s ε (f c)) =
      {x | ∃ k, ∃ θ ∈ Ico σ (σ + 2 * Real.pi), ∃ t, |t| ≤ 1 ∧ tiltPoint y g s ε k θ t = x} := by
  ext x
  constructor
  · rintro ⟨c, u, t, ht, rfl⟩
    obtain ⟨q, θ₀, hθ₀, e⟩ := exists_turn σ (angle π (f c) u)
    refine ⟨(π ^ q) (f c), θ₀, hθ₀, t, ht, ?_⟩
    show _ = tiltPoint y g s ε (f c) (angle π (f c) u) t
    rw [e, tiltPoint_add_turns T.loop T.shift_s]
  · rintro ⟨k, θ, -, t, ht, rfl⟩
    obtain ⟨c, t₀, h⟩ := exists_tilted_eq T hf k
    exact ⟨c, _, t, ht, h θ t⟩

/-- A loop with a good width has the zero tilt. -/
theorem isTilt_zero (H : IsLoop π y g) (hε : IsWidth y g ε) :
    IsTilt π y g (fun _ _ => 0) ε where
  pos := hε.1
  lt_one := hε.2.1
  loop := H
  contDiff_s _ := contDiff_const
  deriv_lt _ _ := by simp
  shift_s _ _ := rfl
  sep k k' θ θ' t t' ht ht' h hy hz := by
    simp only [zero_mul, add_zero] at h hy
    subst h
    refine hε.2.2 θ k k' (ε * t - ε * t') hz ?_ ?_
    · rw [← mul_sub, abs_mul, abs_of_pos hε.1, mul_comm 2 ε]
      refine mul_le_mul_of_nonneg_left ?_ hε.1.le
      rw [abs_le] at ht ht' ⊢
      constructor <;> linarith
    · rw [← add_sub_assoc, Circle.exp_sub, hy, ← Circle.exp_sub, add_sub_cancel_right]

/-- Tilted bands have the class of the loop. -/
theorem mk_tilted_eq (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTilt π y g (fun k θ => u * s k θ) ε)
    (hs : ∀ k, ContDiff ℝ ∞ (s k)) (H : IsLoop π y g) (hε : IsWidth y g ε) {m : ℕ}
    {f : Fin m → Fin n} (hf : IsBase π f) :
    OrientedLinkClass.mk _ (isBandFamily_tilted (hT 1 (right_mem_Icc.2 zero_le_one)) hf) =
      loopClass H := by
  refine Eq.trans ?_ (mk_eq_loopClass H hε hf)
  refine (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c => tilted π y g (fun k θ => u * s k θ) ε (f c), Equiv.refl _, fun _ => 1,
      fun c => ?_, fun u hu => isBandFamily_tilted (hT u hu) hf, fun _ => abs_one, ?_,
      fun c x t => by simp [tilted]⟩)).symm
  · have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => angle π (f c) p.2.1 :=
      contDiff_const.mul (contDiff_fst.comp contDiff_snd)
    have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        angle π (f c) p.2.1 + p.1 * s (f c) (angle π (f c) p.2.1) * p.2.2 :=
      hA.add ((contDiff_fst.mul ((hs (f c)).comp hA)).mul (contDiff_snd.comp contDiff_snd))
    exact ((contMDiff_circleExp.comp hB.contMDiff).prodMk
      (contMDiff_circleExp.comp (((H.contDiff_y (f c)).comp hB).add
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd))).contMDiff)).prodMk
      ((H.contDiff_h (f c)).comp hA).contMDiff
  · funext c p
    simp [tilted, tiltPoint, band]

end Homfly.TorusLoop
