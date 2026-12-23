/-
Loops of configurations on a circle times a line as bands in the thickened torus.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ConfLoop
import Canon.Lemmas.Homfly.FramedSkein.ClosedBraid
import Canon.Skein.Algebra
import Canon.Skein.FramedSkeinModule
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Monotone links of the thickened torus as loops of configurations

A link of `(S¹ × S¹) × ℝ` all of whose components run forwards along the first circle is a loop
of configurations of finitely many points of `S¹ × ℝ`: the strand `a` is at the angle `θ` of the
first circle at the angle `y a θ` of the second one and at the height `h a θ`.  Its bands extend
along the second circle, so the framing is that of the torus.  Homotopic loops give isotopic
families of bands.

## Main definitions

* `Homfly.TorusLoop.IsLoop π y h`: a loop of configurations with monodromy `π`.
* `Homfly.TorusLoop.band π y h ε a`: the band through the slot `a`.
* `Homfly.TorusLoop.loopClass`: the isotopy class of a loop.

## Main results

* `Homfly.TorusLoop.isBandFamily`, `Homfly.TorusLoop.loopClass_eq_of_homotopic`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {y h : Fin n → ℝ → ℝ}

/-- The angles `y` on the circle and the heights `h` form a smooth loop of configurations of
points of `S¹ × ℝ` with monodromy `π`: after a full turn the strand `a` is where the strand
`π a` started, and distinct strands are at distinct points. -/
structure IsLoop (π : Equiv.Perm (Fin n)) (y h : Fin n → ℝ → ℝ) : Prop where
  /-- The angle of every strand is smooth. -/
  contDiff_y : ∀ a, ContDiff ℝ ∞ (y a)
  /-- The height of every strand is smooth. -/
  contDiff_h : ∀ a, ContDiff ℝ ∞ (h a)
  /-- Distinct strands are at distinct points. -/
  inj : ∀ θ a b, Circle.exp (y a θ) = Circle.exp (y b θ) → h a θ = h b θ → a = b
  /-- After a full turn the point of `a` on the circle is that of `π a`. -/
  shift_y : ∀ a θ, Circle.exp (y a (θ + 2 * Real.pi)) = Circle.exp (y (π a) θ)
  /-- After a full turn the height of `a` is that of `π a`. -/
  shift_h : ∀ a θ, h a (θ + 2 * Real.pi) = h (π a) θ

/-- A function of the angle that after a full turn is relabelled by `π` is relabelled by `π ^ k`
after `k` full turns. -/
theorem shift_zpow {X : Type*} {f : Fin n → ℝ → X}
    (hf : ∀ a θ, f a (θ + 2 * Real.pi) = f (π a) θ) (k : ℤ) (a : Fin n) (θ : ℝ) :
    f a (θ + k * (2 * Real.pi)) = f ((π ^ k) a) θ := by
  induction k using Int.induction_on generalizing a with
  | zero => simp
  | succ i ih =>
    rw [show θ + ((i + 1 : ℤ) : ℝ) * (2 * Real.pi) = θ + (i : ℤ) * (2 * Real.pi) + 2 * Real.pi by
      push_cast; ring, hf, ih, ← Equiv.Perm.mul_apply, ← zpow_add_one]
  | pred i ih =>
    have e := hf (π⁻¹ a) (θ + ((-i - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [show θ + ((-i - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        θ + ((-i : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at e
    rw [← e, ih, zpow_sub_one, Equiv.Perm.mul_apply]
    rfl

/-- After `q` turns a strand goes on from the slot `π ^ q a`. -/
theorem add_turns (H : IsLoop π y h) (a : Fin n) (θ : ℝ) (q : ℤ) :
    Circle.exp (y a (θ + q * (2 * Real.pi))) = Circle.exp (y ((π ^ q) a) θ) ∧
      h a (θ + q * (2 * Real.pi)) = h ((π ^ q) a) θ :=
  ⟨shift_zpow (f := fun a θ => Circle.exp (y a θ)) H.shift_y q a θ, shift_zpow H.shift_h q a θ⟩

/-- The angle of the point of parameter `x` on the component through the slot `a`. -/
def angle (π : Equiv.Perm (Fin n)) (a : Fin n) (x : ℝ) : ℝ :=
  2 * Real.pi * Function.minimalPeriod π a * x

/-- The period of a slot is positive. -/
theorem period_pos (π : Equiv.Perm (Fin n)) (a : Fin n) : 0 < Function.minimalPeriod π a := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos π) ?_
  show (⇑π)^[orderOf π] a = a
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- The slot returns after its period. -/
theorem pow_period (π : Equiv.Perm (Fin n)) (a : Fin n) :
    (π ^ (Function.minimalPeriod π a : ℤ)) a = a := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

/-- Slots of one cycle have one period. -/
theorem period_zpow (π : Equiv.Perm (Fin n)) (a : Fin n) (q : ℤ) :
    Function.minimalPeriod π ((π ^ q) a) = Function.minimalPeriod π a := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  show (⇑π)^[k] ((π ^ q) a) = (π ^ q) a ↔ (⇑π)^[k] a = a
  have hc : (π ^ k) ((π ^ q) a) = (π ^ q) ((π ^ k) a) := by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ((Commute.refl π).zpow_right q).pow_left k]
  rw [← Equiv.Perm.coe_pow, hc]
  exact (π ^ q).injective.eq_iff

/-- A return of a slot happens only after a multiple of its period. -/
theorem period_dvd (π : Equiv.Perm (Fin n)) (a : Fin n) {q : ℤ} (hq : (π ^ q) a = a) :
    (Function.minimalPeriod π a : ℤ) ∣ q := by
  set d := Function.minimalPeriod π a
  have hd0 : (0 : ℤ) < d := by exact_mod_cast period_pos π a
  obtain ⟨e, he'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg q hd0.ne')
  have hsplit : (π ^ q) a = (⇑π)^[e] a := by
    conv_lhs => rw [← Int.emod_add_mul_ediv q d, zpow_add, Equiv.Perm.mul_apply, zpow_mul]
    rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_period π a), he',
      zpow_natCast, Equiv.Perm.coe_pow]
  refine Int.dvd_of_emod_eq_zero ?_
  by_contra he0
  refine absurd (Function.IsPeriodicPt.minimalPeriod_le (n := e) (by omega)
    (hsplit.symm.trans hq)) (not_le.2 ?_)
  have := Int.emod_lt_of_pos q hd0
  rw [he'] at this
  exact_mod_cast this

/-- The band of half-width `ε` through the slot `a`, extended along the second circle. -/
def band (π : Equiv.Perm (Fin n)) (y h : Fin n → ℝ → ℝ) (ε : ℝ) (a : Fin n) (p : ℝ × ℝ) :
    (Circle × Circle) × ℝ :=
  ((Circle.exp (angle π a p.1), Circle.exp (y a (angle π a p.1) + ε * p.2)),
    h a (angle π a p.1))

/-- A width is good if points at one height and angle are further apart than twice the width
along the circle. -/
def IsWidth (y h : Fin n → ℝ → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ ∀ θ a b τ, h a θ = h b θ → |τ| ≤ 2 * ε →
    Circle.exp (y a θ + τ) = Circle.exp (y b θ) → a = b

/-- A smaller width is good. -/
theorem IsWidth.mono {ε ε' : ℝ} (H : IsWidth y h ε) (h0 : 0 < ε') (hle : ε' ≤ ε) :
    IsWidth y h ε' :=
  ⟨h0, hle.trans_lt H.2.1, fun θ a b τ hh hτ he => H.2.2 θ a b τ hh (hτ.trans (by linarith)) he⟩

/-- The slots through which bases meet each cycle once. -/
def IsBase (π : Equiv.Perm (Fin n)) {m : ℕ} (f : Fin m → Fin n) : Prop :=
  ∀ k, ∃! c : Fin m, π.SameCycle (f c) k

/-- The model of the thickened torus. -/
abbrev Model := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)

/-- A band over each slot, given by the angle `Φ a θ t` on the second circle of its point of
parameter `t` over the angle `θ`. -/
def fibred (π : Equiv.Perm (Fin n)) (Φ : Fin n → ℝ → ℝ → ℝ) (h : Fin n → ℝ → ℝ) (a : Fin n)
    (p : ℝ × ℝ) : (Circle × Circle) × ℝ :=
  ((Circle.exp (angle π a p.1), Circle.exp (Φ a (angle π a p.1) p.2)), h a (angle π a p.1))

/-- Bands over base slots which grow along the second circle, are relabelled by turns and have no
common points form a family of bands. -/
theorem isBandFamily_fibred {Φ : Fin n → ℝ → ℝ → ℝ}
    (hΦ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ a p.1 p.2) (hh : ∀ a, ContDiff ℝ ∞ (h a))
    (hd : ∀ a θ t, |t| ≤ 1 → 0 < deriv (Φ a θ) t)
    (hsΦ : ∀ a θ t, Circle.exp (Φ a (θ + 2 * Real.pi) t) = Circle.exp (Φ (π a) θ t))
    (hsh : ∀ a θ, h a (θ + 2 * Real.pi) = h (π a) θ)
    (hsep : ∀ θ a b t t', |t| ≤ 1 → |t'| ≤ 1 → h a θ = h b θ →
      Circle.exp (Φ a θ t) = Circle.exp (Φ b θ t') → a = b ∧ t = t')
    {m : ℕ} {f : Fin m → Fin n} (hf : IsBase π f) :
    IsBandFamily Model fun c => fibred π Φ h (f c) := by
  have hθ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => angle π k p.1 := fun k =>
    ContDiff.mul (𝕜 := ℝ) (contDiff_const (c := 2 * Real.pi * Function.minimalPeriod π k))
      contDiff_fst
  have hyθ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ k (angle π k p.1) p.2 := fun k =>
    (hΦ k).comp ((hθ k).prodMk contDiff_snd)
  have hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) Model ∞ (fibred π Φ h k) := fun k =>
    ((contMDiff_circleExp.comp (hθ k).contMDiff).prodMk
      (contMDiff_circleExp.comp (hyθ k).contMDiff)).prodMk
      ((hh k).comp (hθ k)).contMDiff
  have hturns : ∀ (q : ℤ) a θ t, Circle.exp (Φ a (θ + q * (2 * Real.pi)) t) =
      Circle.exp (Φ ((π ^ q) a) θ t) := fun q a θ t =>
    shift_zpow (f := fun a θ => Circle.exp (Φ a θ t)) (fun a θ => hsΦ a θ t) q a θ
  refine ⟨fun c => hsm (f c), fun c s t => ?_, fun c s t ht => ?_,
    fun c c' s t s' t' ht ht' he => ?_, fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · have hs : angle π (f c) (s + 1) = angle π (f c) s +
        ((Function.minimalPeriod π (f c) : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [angle]; push_cast; ring
    simp only [fibred, hs, hturns, shift_zpow hsh, pow_period, Circle.exp_add (angle π _ _),
      Circle.exp_int_mul_two_pi, mul_one]
  · set k := f c
    let flat : (Circle × Circle) × ℝ → ℂ × ℂ := fun x => ((x.1.1 : ℂ), (x.1.2 : ℂ))
    have hflat : ContMDiff Model 𝓘(ℝ, ℂ × ℂ) ∞ flat :=
      ContMDiff.prodMk_space
        (ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_fst.comp contMDiff_fst))
        (ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_snd.comp contMDiff_fst))
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℂ) (flat ∘ fibred π Φ h k) (s, t) =
        (mfderiv Model 𝓘(ℝ, ℂ × ℂ) flat (fibred π Φ h k (s, t))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) Model (fibred π Φ h k) (s, t)) :=
      mfderiv_comp (s, t) (hflat.mdifferentiableAt (by simp))
        ((hsm k).mdifferentiableAt (by simp))
    refine Function.Injective.of_comp
      (f := mfderiv Model 𝓘(ℝ, ℂ × ℂ) flat (fibred π Φ h k (s, t))) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hc, mfderiv_eq_fderiv]
    have hang : HasDerivAt (angle π k) (2 * Real.pi * Function.minimalPeriod π k) s :=
      ((hasDerivAt_id s).const_mul _).congr_deriv (mul_one _)
    have hψ : HasFDerivAt (fun p : ℝ × ℝ => Φ k (angle π k p.1) p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => Φ k (angle π k p.1) p.2) (s, t)) (s, t) :=
      ((hyθ k).differentiable (by simp) _).hasFDerivAt
    have he := (hang.ofReal_comp.mul_const Complex.I).cexp.hasFDerivAt.comp
      ((s, t) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))
    have hy' := ((Complex.ofRealCLM.hasFDerivAt.comp ((s, t) : ℝ × ℝ) hψ).mul_const
      Complex.I).cexp
    have heq : flat ∘ fibred π Φ h k = fun p : ℝ × ℝ =>
        (Complex.exp ((angle π k p.1 : ℂ) * Complex.I),
          Complex.exp (((Φ k (angle π k p.1) p.2 : ℝ) : ℂ) * Complex.I)) := by
      funext p
      simp [flat, fibred, Circle.coe_exp]
    rw [heq]
    erw [(he.prodMk hy').fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    simp [Function.comp_def, LinearMap.toSpanSingleton_apply,
      Complex.exp_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero] at h1
    replace h1 : v.1 = 0 := h1.resolve_right (period_pos π k).ne'
    change _ * (Complex.I *
      ((fderiv ℝ (fun p : ℝ × ℝ => Φ k (angle π k p.1) p.2) (s, t) v : ℝ) : ℂ)) = 0 at h2
    rw [mul_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero] at h2
    replace h2 := (h2.resolve_left (Complex.exp_ne_zero _)).resolve_left Complex.I_ne_zero
    have hψ' : HasDerivAt (Φ k (angle π k s))
        (fderiv ℝ (fun p : ℝ × ℝ => Φ k (angle π k p.1) p.2) (s, t) (0, 1)) t :=
      hψ.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t))
    have e := hψ'.deriv.symm
    change ℝ × ℝ at v
    rw [show v = v.2 • ((0 : ℝ), (1 : ℝ)) from Prod.ext (by simpa using h1) (by simp), map_smul, e,
      smul_eq_mul, mul_eq_zero] at h2
    exact Prod.ext h1 (h2.resolve_right (hd k (angle π k s) t ht).ne')
  · simp only [fibred, Prod.mk.injEq] at he
    obtain ⟨⟨hA, hy⟩, hz⟩ := he
    obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 hA
    rw [hq, hturns] at hy
    rw [hq, shift_zpow hsh] at hz
    obtain ⟨hk, htt⟩ := hsep _ _ _ _ _ ht ht' hz hy
    have hcc : c = c' := (hf (f c')).unique ⟨q, hk⟩ (Equiv.Perm.SameCycle.refl _ _)
    subst hcc
    refine ⟨rfl, htt, ?_⟩
    obtain ⟨l, hl⟩ := period_dvd π (f c) hk
    refine ⟨-l, ?_⟩
    simp only [angle, hl] at hq
    push_cast at hq ⊢
    have hne : 2 * Real.pi * (Function.minimalPeriod π (f c) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < Function.minimalPeriod π (f c) := by exact_mod_cast period_pos π (f c)
      positivity
    refine mul_left_cancel₀ hne ?_
    linarith

/-- The bands of a loop through base slots form a family of bands. -/
theorem isBandFamily (H : IsLoop π y h) {ε : ℝ} (hε : IsWidth y h ε) {m : ℕ}
    {f : Fin m → Fin n} (hf : IsBase π f) :
    IsBandFamily Model fun c => band π y h ε (f c) := by
  refine isBandFamily_fibred (Φ := fun a θ t => y a θ + ε * t)
    (fun a => ((H.contDiff_y a).comp contDiff_fst).add (contDiff_const.mul contDiff_snd))
    H.contDiff_h (fun a θ t _ => ?_) (fun a θ t => ?_) H.shift_h
    (fun θ a b t t' ht ht' hz he => ?_) hf
  · rw [((hasDerivAt_id' t).const_mul ε |>.const_add (y a θ)).deriv, mul_one]
    exact hε.1
  · rw [Circle.exp_add, Circle.exp_add, H.shift_y]
  · have hs : |ε * t - ε * t'| ≤ 2 * ε := by
      rw [abs_le] at ht ht' ⊢
      constructor <;> nlinarith [hε.1]
    have hab : a = b := hε.2.2 θ a b _ hz hs
      (by rw [← add_sub_assoc, Circle.exp_sub, he, ← Circle.exp_sub, add_sub_cancel_right])
    subst hab
    refine ⟨rfl, ?_⟩
    obtain ⟨e, he⟩ := Circle.exp_eq_exp.1 he
    have he0 : (e : ℝ) * (2 * Real.pi) = ε * t - ε * t' := by linarith
    have hlt : |(e : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [he0]
      exact hs.trans_lt (by linarith [hε.2.1, Real.two_le_pi])
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos,
      ← Int.cast_abs] at hlt
    rw [Int.abs_lt_one_iff.1 (show |e| < 1 by exact_mod_cast hlt), Int.cast_zero, zero_mul] at he0
    exact mul_left_cancel₀ hε.1.ne' (by linarith)

/-- Two loops with one monodromy are homotopic if a jointly smooth family of loops with that
monodromy, over the unit interval, joins them. -/
def Homotopic (π : Equiv.Perm (Fin n)) (y h y' h' : Fin n → ℝ → ℝ) : Prop :=
  ∃ Y Z : ℝ → Fin n → ℝ → ℝ,
    (∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 a p.2) ∧
    (∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsLoop π (Y u) (Z u)) ∧
    Y 0 = y ∧ Z 0 = h ∧ Y 1 = y' ∧ Z 1 = h'

/-- A homotopy of loops has one width that is good at all its times. -/
theorem exists_isWidth {Y Z : ℝ → Fin n → ℝ → ℝ}
    (hY : ∀ a, Continuous fun p : ℝ × ℝ => Y p.1 a p.2)
    (hZ : ∀ a, Continuous fun p : ℝ × ℝ => Z p.1 a p.2)
    (H : ∀ u ∈ Icc (0 : ℝ) 1, IsLoop π (Y u) (Z u)) :
    ∃ ε, ∀ u ∈ Icc (0 : ℝ) 1, IsWidth (Y u) (Z u) ε := by
  classical
  have hpi := Real.two_pi_pos
  let D : Fin n × Fin n → ℝ × ℝ → ℝ := fun c p =>
    ‖(Circle.exp (Y p.1 c.1 p.2) : ℂ) - (Circle.exp (Y p.1 c.2 p.2) : ℂ)‖ +
      |Z p.1 c.1 p.2 - Z p.1 c.2 p.2|
  have hcE : ∀ a, Continuous fun p : ℝ × ℝ => (Circle.exp (Y p.1 a p.2) : ℂ) := fun a =>
    continuous_subtype_val.comp (Circle.exp.continuous.comp (hY a))
  have key : ∀ c : Fin n × Fin n, ∃ δ > 0, c.1 ≠ c.2 →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi), δ ≤ D c p := by
    intro c
    by_cases hc : c.1 = c.2
    · exact ⟨1, one_pos, fun h' => absurd hc h'⟩
    obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi))
      ((nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 hpi.le))
      (f := D c) (((hcE c.1).sub (hcE c.2)).norm.add ((hZ c.1).sub (hZ c.2)).abs).continuousOn
    refine ⟨D c p, ?_, fun _ q hq => hmin hq⟩
    by_contra hle
    push Not at hle
    simp only [D] at hle
    have h1 := norm_nonneg ((Circle.exp (Y p.1 c.1 p.2) : ℂ) - (Circle.exp (Y p.1 c.2 p.2) : ℂ))
    have h2 := abs_nonneg (Z p.1 c.1 p.2 - Z p.1 c.2 p.2)
    exact hc ((H p.1 hp.1).inj p.2 _ _
      (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (by linarith))))
      (sub_eq_zero.1 (abs_eq_zero.1 (by linarith))))
  choose δ hδ0 hδ using key
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε > 0, ε < 1 ∧ ∀ c, 2 * ε < δ c := by
    by_cases hn : (Finset.univ : Finset (Fin n × Fin n)).Nonempty
    · have hpos := (Finset.lt_inf'_iff hn).2 fun c _ => hδ0 c
      refine ⟨min (Finset.univ.inf' hn δ / 3) (1 / 2), by positivity,
        (min_le_right _ _).trans_lt (by norm_num), fun c => ?_⟩
      have := Finset.inf'_le δ (Finset.mem_univ c)
      have := min_le_left (Finset.univ.inf' hn δ / 3) (1 / 2 : ℝ)
      linarith
    · exact ⟨1 / 2, by norm_num, by norm_num, fun c => absurd ⟨c, Finset.mem_univ c⟩ hn⟩
  refine ⟨ε, fun u hu => ⟨hε0, hε1, fun θ a b τ hz hτ hy => ?_⟩⟩
  obtain ⟨q, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  rw [(add_turns (H u hu) a θ₀ q).2, (add_turns (H u hu) b θ₀ q).2] at hz
  rw [Circle.exp_add, (add_turns (H u hu) a θ₀ q).1, (add_turns (H u hu) b θ₀ q).1,
    ← Circle.exp_add] at hy
  by_contra hab
  have h3 := hδ ((π ^ q) a, (π ^ q) b) ((π ^ q).injective.ne hab) (u, θ₀)
    ⟨hu, Ico_subset_Icc_self hθ₀⟩
  have h4 := hε ((π ^ q) a, (π ^ q) b)
  simp only [D, hz, sub_self, abs_zero, add_zero] at h3
  have h5 : ‖(Circle.exp (Y u ((π ^ q) a) θ₀) : ℂ) - (Circle.exp (Y u ((π ^ q) b) θ₀) : ℂ)‖ ≤
      |τ| := by
    rw [← hy, Circle.exp_add, Circle.coe_mul, ← mul_one_sub, norm_mul, Circle.norm_coe, one_mul,
      norm_sub_rev, Circle.coe_exp, mul_comm, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  linarith

/-- A loop has a good width. -/
theorem exists_width (H : IsLoop π y h) : ∃ ε, IsWidth y h ε := by
  obtain ⟨ε, hε⟩ := exists_isWidth (Y := fun _ => y) (Z := fun _ => h)
    (fun a => (H.contDiff_y a).continuous.comp continuous_snd)
    (fun a => (H.contDiff_h a).continuous.comp continuous_snd) fun _ _ => H
  exact ⟨ε, hε 0 (left_mem_Icc.2 zero_le_one)⟩

/-- The joint smoothness of the bands of a homotopy of loops. -/
theorem contMDiff_band {Y Z : ℝ → Fin n → ℝ → ℝ}
    (hY : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 a p.2)
    (hZ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (a : Fin n) {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) Model ∞
      fun p : ℝ × ℝ × ℝ => band π (Y p.1) (Z p.1) (w p.1) a (g p, p.2.2) := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => angle π a (g p) := contDiff_const.mul hg
  exact ((contMDiff_circleExp.comp hθ.contMDiff).prodMk
    (contMDiff_circleExp.comp (((hY a).comp (contDiff_fst.prodMk hθ)).add
      ((hw.comp contDiff_fst).mul ht)).contMDiff)).prodMk
    ((hZ a).comp (contDiff_fst.prodMk hθ)).contMDiff

/-- The class of a loop does not depend on the width. -/
theorem mk_band_width (H : IsLoop π y h) {ε ε' : ℝ} (hε : IsWidth y h ε) (hε' : IsWidth y h ε')
    {m : ℕ} {f : Fin m → Fin n} (hf : IsBase π f) :
    OrientedLinkClass.mk _ (isBandFamily H hε hf) =
      OrientedLinkClass.mk _ (isBandFamily H hε' hf) := by
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c p => band π y h ((1 - u) * ε + u * ε') (f c) p, Equiv.refl _, fun _ => 1, fun c => ?_,
      fun u hu => ?_, fun _ => abs_one, by funext c p; simp, fun c s t => by simp⟩)
  · exact contMDiff_band (Y := fun _ => y) (Z := fun _ => h)
      (fun a => (H.contDiff_y a).comp contDiff_snd)
      (fun a => (H.contDiff_h a).comp contDiff_snd)
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const))
      (f c) (contDiff_fst.comp contDiff_snd)
  · refine isBandFamily H ?_ hf
    rcases le_total ε ε' with hle | hle
    · exact hε'.mono (by nlinarith [hε.1, hε'.1, hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
    · exact hε.mono (by nlinarith [hε.1, hε'.1, hu.1, hu.2]) (by nlinarith [hu.1, hu.2])

/-- The class of a loop does not depend on the base slots. -/
theorem mk_band_base (H : IsLoop π y h) {ε : ℝ} (hε : IsWidth y h ε) {m m' : ℕ}
    {f : Fin m → Fin n} {f' : Fin m' → Fin n} (hf : IsBase π f) (hf' : IsBase π f') :
    OrientedLinkClass.mk _ (isBandFamily H hε hf) =
      OrientedLinkClass.mk _ (isBandFamily H hε hf') := by
  choose σ hσ using fun c => (hf' (f c)).exists
  choose τ hτ using fun c => (hf (f' c)).exists
  let e : Fin m ≃ Fin m' :=
    { toFun := σ
      invFun := τ
      left_inv := fun c => (hf (f c)).unique ((hτ (σ c)).trans (hσ c))
        (Equiv.Perm.SameCycle.refl _ _)
      right_inv := fun c => (hf' (f' c)).unique ((hσ (τ c)).trans (hτ c))
        (Equiv.Perm.SameCycle.refl _ _) }
  choose q hq using fun c => (hσ c).symm
  set g : Fin m → ℝ := fun c => (q c : ℝ) / Function.minimalPeriod π (f c) with hgdef
  have hang : ∀ c s, angle π (f c) (s + g c) = angle π (f c) s + (q c : ℝ) * (2 * Real.pi) := by
    intro c s
    have : (Function.minimalPeriod π (f c) : ℝ) ≠ 0 := by
      exact_mod_cast (period_pos π (f c)).ne'
    simp only [angle, hgdef]
    field_simp
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c p => band π y h ε (f c) (p.1 + u * g c, p.2), e, fun _ => 1, fun c => ?_,
      fun u _ => ?_, fun _ => abs_one, by funext c p; simp, fun c s t => ?_⟩)
  · exact contMDiff_band (Y := fun _ => y) (Z := fun _ => h)
      (fun a => (H.contDiff_y a).comp contDiff_snd)
      (fun a => (H.contDiff_h a).comp contDiff_snd) contDiff_const (f c)
      ((contDiff_fst.comp contDiff_snd).add (contDiff_fst.mul contDiff_const))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := isBandFamily H hε hf
    have hshift : ∀ v : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 + v, p.2) := fun v =>
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    refine ⟨fun c => (h1 c).comp (hshift _).contMDiff, fun c s t => ?_, fun c s t ht => ?_,
      fun c c' s t s' t' ht ht' he => ?_, fun c s t ht => h5 c _ t ht⟩
    · show band π y h ε (f c) (s + 1 + u * g c, t) = band π y h ε (f c) (s + u * g c, t)
      rw [add_right_comm]
      exact h2 c _ t
    · have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + u * g c, p.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) := by
        have := (hasFDerivAt_id (𝕜 := ℝ) ((s, t) : ℝ × ℝ)).add_const (u * g c, (0 : ℝ))
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by ext <;> simp)
      show Function.Injective
        (mfderiv _ _ (band π y h ε (f c) ∘ fun p => (p.1 + u * g c, p.2)) (s, t))
      rw [mfderiv_comp (s, t) ((h1 c).mdifferentiableAt (by simp))
        hd.hasMFDerivAt.mdifferentiableAt, hd.hasMFDerivAt.mfderiv]
      intro x x' hxx
      exact h3 c (s + u * g c) t ht hxx
    · obtain ⟨rfl, rfl, k, hk⟩ := h4 c c' _ t _ t' ht ht' he
      exact ⟨rfl, rfl, k, by linarith⟩
  · show band π y h ε (f c) (s + 1 * g c, t) = band π y h ε (f' (σ c)) (s, 1 * t)
    have hper : angle π (f' (σ c)) s = angle π (f c) s := by
      simp only [angle, ← hq c, period_zpow]
    obtain ⟨hy, hh⟩ := add_turns H (f c) (angle π (f c) s) (q c)
    rw [hq c] at hy hh
    simp only [band, one_mul, hper, hang, Circle.exp_add, hy, hh, Circle.exp_int_mul_two_pi,
      mul_one]

/-- The isotopy class of a loop of configurations. -/
def loopClass (H : IsLoop π y h) : OrientedLinkClass Model ((Circle × Circle) × ℝ) :=
  OrientedLinkClass.mk _
    (isBandFamily H (exists_width H).choose_spec (existsUnique_sameCycle_cycleMin π))

/-- Every width and base give the class of the loop. -/
theorem mk_eq_loopClass (H : IsLoop π y h) {ε : ℝ} (hε : IsWidth y h ε) {m : ℕ}
    {f : Fin m → Fin n} (hf : IsBase π f) :
    OrientedLinkClass.mk _ (isBandFamily H hε hf) = loopClass H :=
  (mk_band_width H hε (exists_width H).choose_spec hf).trans
    (mk_band_base H (exists_width H).choose_spec hf (existsUnique_sameCycle_cycleMin π))

/-- Homotopic loops have the same class. -/
theorem loopClass_eq_of_homotopic {y' h' : Fin n → ℝ → ℝ} (hh : Homotopic π y h y' h')
    (H : IsLoop π y h) (H' : IsLoop π y' h') : loopClass H = loopClass H' := by
  obtain ⟨Y, Z, hY, hZ, hYZ, rfl, rfl, rfl, rfl⟩ := hh
  obtain ⟨ε, hε⟩ := exists_isWidth (fun a => (hY a).continuous) (fun a => (hZ a).continuous) hYZ
  rw [← mk_eq_loopClass H (hε 0 (left_mem_Icc.2 zero_le_one))
      (existsUnique_sameCycle_cycleMin π),
    ← mk_eq_loopClass H' (hε 1 (right_mem_Icc.2 zero_le_one))
      (existsUnique_sameCycle_cycleMin π)]
  exact Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c p => band π (Y u) (Z u) ε (cycleMin π c) p, Equiv.refl _, fun _ => 1,
      fun c => contMDiff_band hY hZ contDiff_const (cycleMin π c)
        (contDiff_fst.comp contDiff_snd),
      fun u hu => isBandFamily (hYZ u hu) (hε u hu) (existsUnique_sameCycle_cycleMin π),
      fun _ => abs_one, rfl, fun c s t => by simp⟩)

end Homfly.TorusLoop
