/-
Loops of configurations as families of bands in the thickened annulus, and closed braids.
-/
import Canon.Lemmas.Braid.ClosedBraid.WordMoves
import Canon.Lemmas.Braid.WordInvariant
import Canon.Lemmas.Homfly.FramedSkein.ClosedBraid
import Canon.Lemmas.Homfly.FramedSkein.Union

/-!
# Loops of configurations as bands

A loop of configurations of points of the open half-plane gives a family of bands in the thickened
annulus, the points being thickened across the annulus by a small width. Homotopic loops give
isotopic families, so the closed braid of a word depends only on the braid of the word.

## Main definitions

* `Homfly.LoopBands.band π r z ε a`: the band through the slot `a`.
* `Homfly.LoopBands.loopClass`: the isotopy class of a loop.

## Main results

* `Homfly.LoopBands.mk_band_eq_of_mk_eq`: two words of one braid have isotopic closed braids.
-/

noncomputable section

namespace Homfly.LoopBands

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The angle of the point of parameter `x` on the component through the slot `a`. -/
def angle (π : Equiv.Perm (Fin n)) (a : Fin n) (x : ℝ) : ℝ :=
  2 * Real.pi * Function.minimalPeriod π a * x

/-- The band of half-width `ε` through the slot `a`. -/
def band (π : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) (ε : ℝ) (a : Fin n) (p : ℝ × ℝ) :
    (Circle × ℝ) × ℝ :=
  ((Circle.exp (angle π a p.1), -r a (angle π a p.1) + ε * p.2), z a (angle π a p.1))

/-- A width is good if points at one height and angle are further apart than twice the width. -/
def IsWidth (r z : Fin n → ℝ → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ θ a b, z a θ = z b θ → |r a θ - r b θ| ≤ 2 * ε → a = b

/-- A smaller width is good. -/
theorem IsWidth.mono {ε ε' : ℝ} (h : IsWidth r z ε) (h0 : 0 < ε') (hle : ε' ≤ ε) :
    IsWidth r z ε' :=
  ⟨h0, fun θ a b hz hr => h.2 θ a b hz (hr.trans (by linarith))⟩

/-- The period of a slot is positive. -/
theorem period_pos (π : Equiv.Perm (Fin n)) (a : Fin n) :
    0 < Function.minimalPeriod π a := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos π) ?_
  show (⇑π)^[orderOf π] a = a
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- The slot returns after its period. -/
theorem pow_period (π : Equiv.Perm (Fin n)) (a : Fin n) :
    (π ^ (Function.minimalPeriod π a : ℤ)) a = a := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

/-- After `q` turns a strand of a loop goes on from the slot `π^q a`. -/
theorem add_turns (h : IsConfLoop π r z) (a : Fin n) (θ : ℝ) (q : ℤ) :
    r a (θ + q * (2 * Real.pi)) = r ((π ^ q) a) θ ∧
      z a (θ + q * (2 * Real.pi)) = z ((π ^ q) a) θ :=
  Prod.mk.inj (apply_add_int_mul_two_pi π (fun a θ => (r a θ, z a θ))
    (fun k t => Prod.ext (h.shift_r k t) (h.shift_z k t)) q a θ)

/-- The slots through which bases meet each cycle once. -/
def IsBase (π : Equiv.Perm (Fin n)) {m : ℕ} (f : Fin m → Fin n) : Prop :=
  ∀ k, ∃! c : Fin m, π.SameCycle (f c) k

/-- The bands of a loop through base slots form a family of bands. -/
theorem isBandFamily (h : IsConfLoop π r z) {ε : ℝ} (hε : IsWidth r z ε) {m : ℕ}
    {f : Fin m → Fin n} (hf : IsBase π f) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun c => band π r z ε (f c) := by
  have hθ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => angle π k p.1 := fun k =>
    ContDiff.mul (𝕜 := ℝ) (contDiff_const (c := 2 * Real.pi * Function.minimalPeriod π k))
      contDiff_fst
  refine ⟨fun c => ?_, fun c s t => ?_, fun c s t _ => ?_, fun c c' s t s' t' ht ht' he => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · exact ((contMDiff_circleExp.comp (hθ _).contMDiff).prodMk
      ((((h.contDiff_r (f c)).comp (hθ (f c))).neg.add
        (contDiff_const.mul contDiff_snd)).contMDiff)).prodMk
      ((h.contDiff_z (f c)).comp (hθ (f c))).contMDiff
  · have hs : angle π (f c) (s + 1) = angle π (f c) s +
        ((Function.minimalPeriod π (f c) : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [angle]; push_cast; ring
    obtain ⟨hr, hz⟩ := add_turns h (f c) (angle π (f c) s) (Function.minimalPeriod π (f c))
    rw [pow_period] at hr hz
    simp only [band, hs, hr, hz]
    exact Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨_, rfl⟩) rfl) rfl
  · set k := f c
    let flat : (Circle × ℝ) × ℝ → ℂ × ℝ := fun x => ((x.1.1 : ℂ), x.1.2)
    have hflat : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ flat :=
      ContMDiff.prodMk_space
        (ClosedBraidBand.contMDiff_circleCoe.comp (contMDiff_fst.comp contMDiff_fst))
        (contMDiff_snd.comp contMDiff_fst)
    have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
        (band π r z ε k) :=
      ((contMDiff_circleExp.comp (hθ _).contMDiff).prodMk
        ((((h.contDiff_r k).comp (hθ k)).neg.add
          (contDiff_const.mul contDiff_snd)).contMDiff)).prodMk
        ((h.contDiff_z k).comp (hθ k)).contMDiff
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ) (flat ∘ band π r z ε k) (s, t) =
        (mfderiv _ 𝓘(ℝ, ℂ × ℝ) flat (band π r z ε k (s, t))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) _ (band π r z ε k) (s, t)) :=
      mfderiv_comp (s, t) (hflat.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
    refine Function.Injective.of_comp
      (f := mfderiv _ 𝓘(ℝ, ℂ × ℝ) flat (band π r z ε k (s, t))) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hc, mfderiv_eq_fderiv]
    have hy : DifferentiableAt ℝ (fun x : ℝ => -r k (angle π k x)) s :=
      (((h.contDiff_r k).comp (contDiff_const.mul contDiff_id)).neg).contDiffAt.differentiableAt
        (by simp)
    have hang : HasDerivAt (angle π k) (2 * Real.pi * Function.minimalPeriod π k) s :=
      ((hasDerivAt_id s).const_mul _).congr_deriv (mul_one _)
    have he := (hang.ofReal_comp.mul_const Complex.I).cexp.hasFDerivAt.comp
      ((s, t) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))
    have hy' := (hy.hasFDerivAt.comp ((s, t) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, t) : ℝ × ℝ))).const_mul ε)
    have heq : flat ∘ band π r z ε k = fun p : ℝ × ℝ =>
        (Complex.exp ((angle π k p.1 : ℂ) * Complex.I), -r k (angle π k p.1) + ε * p.2) := by
      funext p
      simp [flat, band, Circle.coe_exp]
    rw [heq]
    erw [(he.prodMk hy').fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    simp [Function.comp_def, LinearMap.toSpanSingleton_apply,
      Complex.exp_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero] at h1
    replace h1 : v.1 = 0 := h1.resolve_right (period_pos π k).ne'
    change fderiv ℝ (fun x => -r k (angle π k x)) s v.1 + ε * v.2 = 0 at h2
    rw [h1, map_zero, zero_add, mul_eq_zero] at h2
    exact Prod.ext h1 (h2.resolve_left hε.1.ne')
  · simp only [band, Prod.mk.injEq, Circle.exp_eq_exp] at he
    obtain ⟨⟨⟨q, hq⟩, hy⟩, hz⟩ := he
    obtain ⟨hr', hz'⟩ := add_turns h (f c) (angle π (f c') s') q
    rw [hq, hr'] at hy
    rw [hq, hz'] at hz
    have hk := hε.2 _ _ _ hz (by
      rw [show r ((π ^ q) (f c)) (angle π (f c') s') - r (f c') (angle π (f c') s') =
          ε * (t - t') by linarith, abs_mul, abs_of_pos hε.1, mul_comm 2 ε]
      refine mul_le_mul_of_nonneg_left ?_ hε.1.le
      rw [abs_le] at ht ht' ⊢
      constructor <;> linarith)
    have hcc : c = c' := (hf (f c')).unique ⟨q, hk⟩ (Equiv.Perm.SameCycle.refl _ _)
    subst hcc
    refine ⟨rfl, mul_left_cancel₀ hε.1.ne' (by rw [hk] at hy; linarith), ?_⟩
    set d := Function.minimalPeriod π (f c) with hd
    have hd0 : (0 : ℤ) < d := by exact_mod_cast period_pos π (f c)
    obtain ⟨e, he'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg q hd0.ne')
    have hsplit : (π ^ q) (f c) = (⇑π)^[e] (f c) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv q d, zpow_add, Equiv.Perm.mul_apply, zpow_mul]
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_period π (f c)), he',
        zpow_natCast, Equiv.Perm.coe_pow]
    have he0 : e = 0 := by
      by_contra he0
      refine absurd (Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero he0)
        (hsplit.symm.trans hk)) (not_le.2 ?_)
      have := Int.emod_lt_of_pos q hd0
      rw [he'] at this
      exact_mod_cast this
    obtain ⟨l, hl⟩ : (d : ℤ) ∣ q := Int.dvd_of_emod_eq_zero (by rw [he', he0]; rfl)
    refine ⟨-l, ?_⟩
    simp only [angle, ← hd, hl] at hq
    push_cast at hq ⊢
    have hne : 2 * Real.pi * (d : ℝ) ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd0
      positivity
    refine mul_left_cancel₀ hne ?_
    linarith

/-- A homotopy of loops has one width that is good at all its times. -/
theorem exists_isWidth {R Z : ℝ → Fin n → ℝ → ℝ}
    (hR : ∀ a, Continuous fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, Continuous fun p : ℝ × ℝ => Z p.1 a p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsConfLoop π (R u) (Z u)) :
    ∃ ε, ∀ u ∈ Icc (0 : ℝ) 1, IsWidth (R u) (Z u) ε := by
  classical
  have hpi := Real.two_pi_pos
  have key : ∀ c : Fin n × Fin n, ∃ δ > 0, c.1 ≠ c.2 →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi),
        δ ≤ |R p.1 c.1 p.2 - R p.1 c.2 p.2| + |Z p.1 c.1 p.2 - Z p.1 c.2 p.2| := by
    intro c
    by_cases hc : c.1 = c.2
    · exact ⟨1, one_pos, fun h' => absurd hc h'⟩
    obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi))
      ((nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 hpi.le))
      (((hR c.1).sub (hR c.2)).abs.add ((hZ c.1).sub (hZ c.2)).abs).continuousOn
    refine ⟨|R p.1 c.1 p.2 - R p.1 c.2 p.2| + |Z p.1 c.1 p.2 - Z p.1 c.2 p.2|, ?_,
      fun _ q hq => hmin hq⟩
    by_contra hle
    push Not at hle
    have h1 := abs_nonneg (R p.1 c.1 p.2 - R p.1 c.2 p.2)
    have h2 := abs_nonneg (Z p.1 c.1 p.2 - Z p.1 c.2 p.2)
    exact hc ((h p.1 hp.1).inj p.2 _ _
      (sub_eq_zero.1 (abs_eq_zero.1 (by linarith))) (sub_eq_zero.1 (abs_eq_zero.1 (by linarith))))
  choose δ hδ0 hδ using key
  obtain ⟨ε, hε0, hε⟩ : ∃ ε > 0, ∀ c, 2 * ε < δ c := by
    by_cases hn : (Finset.univ : Finset (Fin n × Fin n)).Nonempty
    · refine ⟨Finset.univ.inf' hn δ / 3, by
        have := (Finset.lt_inf'_iff hn).2 fun c _ => hδ0 c
        linarith, fun c => ?_⟩
      have := Finset.inf'_le δ (Finset.mem_univ c)
      have := (Finset.lt_inf'_iff hn).2 fun c _ => hδ0 c
      linarith
    · exact ⟨1, one_pos, fun c => absurd ⟨c, Finset.mem_univ c⟩ hn⟩
  refine ⟨ε, fun u hu => ⟨hε0, fun θ a b hz hr => ?_⟩⟩
  obtain ⟨θ₀, hθ₀, q, rfl⟩ : ∃ θ₀ ∈ Icc 0 (2 * Real.pi), ∃ q : ℤ,
      θ = θ₀ + q * (2 * Real.pi) := by
    refine ⟨θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi), ⟨?_, ?_⟩, ⌊θ / (2 * Real.pi)⌋, by ring⟩
    · have := (le_div_iff₀ hpi).1 (Int.floor_le (θ / (2 * Real.pi)))
      linarith
    · have := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      linarith
  rw [(add_turns (h u hu) a θ₀ q).2, (add_turns (h u hu) b θ₀ q).2] at hz
  rw [(add_turns (h u hu) a θ₀ q).1, (add_turns (h u hu) b θ₀ q).1] at hr
  by_contra hab
  have h3 := hδ ((π ^ q) a, (π ^ q) b) ((π ^ q).injective.ne hab) (u, θ₀) ⟨hu, hθ₀⟩
  have h4 := hε ((π ^ q) a, (π ^ q) b)
  simp only [hz, sub_self, abs_zero, add_zero] at h3
  linarith

/-- A loop has a good width. -/
theorem exists_width (h : IsConfLoop π r z) : ∃ ε, IsWidth r z ε := by
  obtain ⟨ε, hε⟩ := exists_isWidth (R := fun _ => r) (Z := fun _ => z)
    (fun a => (h.contDiff_r a).continuous.comp continuous_snd)
    (fun a => (h.contDiff_z a).continuous.comp continuous_snd) fun _ _ => h
  exact ⟨ε, hε 0 (left_mem_Icc.2 zero_le_one)⟩

/-- The joint smoothness of the bands of a homotopy of loops. -/
theorem contMDiff_band {R Z : ℝ → Fin n → ℝ → ℝ}
    (hR : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 a p.2) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (a : Fin n) {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => band π (R p.1) (Z p.1) (w p.1) a (g p, p.2.2) := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => angle π a (g p) :=
    contDiff_const.mul hg
  exact ((contMDiff_circleExp.comp hθ.contMDiff).prodMk
    ((((hR a).comp (contDiff_fst.prodMk hθ)).neg.add
      ((hw.comp contDiff_fst).mul ht)).contMDiff)).prodMk
    ((hZ a).comp (contDiff_fst.prodMk hθ)).contMDiff

/-- The class of a loop does not depend on the width. -/
theorem mk_band_width (h : IsConfLoop π r z) {ε ε' : ℝ} (hε : IsWidth r z ε)
    (hε' : IsWidth r z ε') {m : ℕ} {f : Fin m → Fin n} (hf : IsBase π f) :
    OrientedLinkClass.mk _ (isBandFamily h hε hf) =
      OrientedLinkClass.mk _ (isBandFamily h hε' hf) := by
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c p => band π r z ((1 - u) * ε + u * ε') (f c) p, Equiv.refl _, fun _ => 1, fun c => ?_,
      fun u hu => ?_, fun _ => abs_one, by funext c p; simp, fun c s t => by simp⟩)
  · exact contMDiff_band (R := fun _ => r) (Z := fun _ => z)
      (fun a => (h.contDiff_r a).comp contDiff_snd)
      (fun a => (h.contDiff_z a).comp contDiff_snd)
      (((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const))
      (f c) (contDiff_fst.comp contDiff_snd)
  · refine isBandFamily h ?_ hf
    rcases le_total ε ε' with hle | hle
    · exact hε'.mono (by nlinarith [hε.1, hε'.1, hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
    · exact hε.mono (by nlinarith [hε.1, hε'.1, hu.1, hu.2]) (by nlinarith [hu.1, hu.2])

/-- Slots of one cycle have one period. -/
theorem period_zpow (π : Equiv.Perm (Fin n)) (a : Fin n) (q : ℤ) :
    Function.minimalPeriod π ((π ^ q) a) = Function.minimalPeriod π a := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  show (⇑π)^[k] ((π ^ q) a) = (π ^ q) a ↔ (⇑π)^[k] a = a
  have hc : (π ^ k) ((π ^ q) a) = (π ^ q) ((π ^ k) a) := by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ((Commute.refl π).zpow_right q).pow_left k]
  rw [← Equiv.Perm.coe_pow, hc]
  exact (π ^ q).injective.eq_iff

/-- The class of a loop does not depend on the base slots. -/
theorem mk_band_base (h : IsConfLoop π r z) {ε : ℝ} (hε : IsWidth r z ε) {m m' : ℕ}
    {f : Fin m → Fin n} {f' : Fin m' → Fin n} (hf : IsBase π f) (hf' : IsBase π f') :
    OrientedLinkClass.mk _ (isBandFamily h hε hf) =
      OrientedLinkClass.mk _ (isBandFamily h hε hf') := by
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
    ⟨fun u c p => band π r z ε (f c) (p.1 + u * g c, p.2), e, fun _ => 1, fun c => ?_,
      fun u _ => ?_, fun _ => abs_one, by funext c p; simp, fun c s t => ?_⟩)
  · exact contMDiff_band (R := fun _ => r) (Z := fun _ => z)
      (fun a => (h.contDiff_r a).comp contDiff_snd)
      (fun a => (h.contDiff_z a).comp contDiff_snd) contDiff_const (f c)
      ((contDiff_fst.comp contDiff_snd).add (contDiff_fst.mul contDiff_const))
  · obtain ⟨h1, h2, h3, h4, h5⟩ := isBandFamily h hε hf
    have hshift : ∀ v : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 + v, p.2) := fun v =>
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    refine ⟨fun c => (h1 c).comp (hshift _).contMDiff, fun c s t => ?_, fun c s t ht => ?_,
      fun c c' s t s' t' ht ht' he => ?_, fun c s t ht => h5 c _ t ht⟩
    · show band π r z ε (f c) (s + 1 + u * g c, t) = band π r z ε (f c) (s + u * g c, t)
      rw [add_right_comm]
      exact h2 c _ t
    · have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + u * g c, p.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) := by
        have := (hasFDerivAt_id (𝕜 := ℝ) ((s, t) : ℝ × ℝ)).add_const (u * g c, (0 : ℝ))
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by ext <;> simp)
      show Function.Injective (mfderiv _ _ (band π r z ε (f c) ∘ fun p => (p.1 + u * g c, p.2)) (s, t))
      rw [mfderiv_comp (s, t) ((h1 c).mdifferentiableAt (by simp))
        hd.hasMFDerivAt.mdifferentiableAt, hd.hasMFDerivAt.mfderiv]
      intro x y hxy
      exact h3 c (s + u * g c) t ht hxy
    · obtain ⟨rfl, rfl, k, hk⟩ := h4 c c' _ t _ t' ht ht' he
      exact ⟨rfl, rfl, k, by linarith⟩
  · show band π r z ε (f c) (s + 1 * g c, t) = band π r z ε (f' (σ c)) (s, 1 * t)
    have hper : angle π (f' (σ c)) s = angle π (f c) s := by
      simp only [angle, ← hq c, period_zpow]
    obtain ⟨hr, hz⟩ := add_turns h (f c) (angle π (f c) s) (q c)
    rw [hq c] at hr hz
    simp only [band, one_mul, hper, hang, hr, hz]
    exact Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨_, rfl⟩) rfl) rfl

/-- The isotopy class of a loop of configurations. -/
def loopClass (h : IsConfLoop π r z) :
    OrientedLinkClass (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ) :=
  OrientedLinkClass.mk _
    (isBandFamily h (exists_width h).choose_spec (existsUnique_sameCycle_cycleMin π))

/-- Every width and base give the class of the loop. -/
theorem mk_eq_loopClass (h : IsConfLoop π r z) {ε : ℝ} (hε : IsWidth r z ε) {m : ℕ}
    {f : Fin m → Fin n} (hf : IsBase π f) :
    OrientedLinkClass.mk _ (isBandFamily h hε hf) = loopClass h :=
  (mk_band_width h hε (exists_width h).choose_spec hf).trans
    (mk_band_base h (exists_width h).choose_spec hf (existsUnique_sameCycle_cycleMin π))

/-- Homotopic loops have the same class. -/
theorem loopClass_eq_of_confHomotopic {r' z' : Fin n → ℝ → ℝ} (hh : ConfHomotopic π r z r' z')
    (h : IsConfLoop π r z) (h' : IsConfLoop π r' z') : loopClass h = loopClass h' := by
  obtain ⟨R, Z, hR, hZ, hRZ, rfl, rfl, rfl, rfl⟩ := hh
  obtain ⟨ε, hε⟩ := exists_isWidth (fun a => (hR a).continuous) (fun a => (hZ a).continuous) hRZ
  rw [← mk_eq_loopClass h (hε 0 (left_mem_Icc.2 zero_le_one))
      (existsUnique_sameCycle_cycleMin π),
    ← mk_eq_loopClass h' (hε 1 (right_mem_Icc.2 zero_le_one))
      (existsUnique_sameCycle_cycleMin π)]
  exact Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u c p => band π (R u) (Z u) ε (cycleMin π c) p, Equiv.refl _, fun _ => 1,
      fun c => contMDiff_band hR hZ contDiff_const (cycleMin π c)
        (contDiff_fst.comp contDiff_snd),
      fun u hu => isBandFamily (hRZ u hu) (hε u hu) (existsUnique_sameCycle_cycleMin π),
      fun _ => abs_one, rfl, fun c s t => by simp⟩)

/-- Relabelling the strands does not change the class of a loop. -/
theorem loopClass_relabel (h : IsConfLoop π r z) (e : Fin n ≃ Fin n) {π' : Equiv.Perm (Fin n)}
    (h' : IsConfLoop π' (fun b => r (e.symm b)) (fun b => z (e.symm b))) :
    loopClass h' = loopClass h := by
  obtain ⟨ε, hε⟩ := exists_width h
  have hε' : IsWidth (fun b => r (e.symm b)) (fun b => z (e.symm b)) ε :=
    ⟨hε.1, fun θ a b hz hr => e.symm.injective (hε.2 θ _ _ hz hr)⟩
  have hconj : ∀ b, e.symm (π' b) = π (e.symm b) := fun b => h.inj 0 _ _
    ((h'.shift_r b 0).symm.trans (h.shift_r (e.symm b) 0))
    ((h'.shift_z b 0).symm.trans (h.shift_z (e.symm b) 0))
  have hiter : ∀ (k : ℕ) b, e.symm ((⇑π')^[k] b) = (⇑π)^[k] (e.symm b) := fun k b => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ih]
  have hper : ∀ b, Function.minimalPeriod π' b = Function.minimalPeriod π (e.symm b) := fun b => by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
    show (⇑π')^[k] b = b ↔ (⇑π)^[k] (e.symm b) = e.symm b
    rw [← hiter, e.symm.injective.eq_iff]
  have hsc : ∀ a b, π'.SameCycle a b ↔ π.SameCycle (e.symm a) (e.symm b) := by
    have hp : π' = e * π * e⁻¹ := Equiv.ext fun b => by
      show π' b = e (π (e.symm b))
      rw [← hconj, Equiv.apply_symm_apply]
    intro a b
    rw [hp, Equiv.Perm.sameCycle_conj]
    rfl
  have hf : IsBase π fun c => e.symm (cycleMin π' c) := fun k => by
    obtain ⟨c, hc, huniq⟩ := existsUnique_sameCycle_cycleMin π' (e k)
    refine ⟨c, ?_, fun c' hc' => huniq c' ?_⟩
    · have := (hsc _ _).1 hc
      rwa [Equiv.symm_apply_apply] at this
    · show π'.SameCycle (cycleMin π' c') (e k)
      rw [hsc, Equiv.symm_apply_apply]
      exact hc'
  rw [← mk_eq_loopClass h' hε' (existsUnique_sameCycle_cycleMin π'), ← mk_eq_loopClass h hε hf]
  exact OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun c => by
    funext p
    simp [band, angle, hper]

/-- Every braid is the braid of a word. -/
theorem exists_word (β : BraidGroup n) :
    ∃ w : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk w) = β := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  exact ⟨w, rfl⟩

/-- The closed braid of a word as a loop. -/
abbrev wordClass (w : List (Fin (n - 1) × Bool)) :
    OrientedLinkClass (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ) :=
  loopClass (isConfLoop_strandPos w)

/-- The width of the bands of a closed braid is good. -/
theorem isWidth_strandPos (w : List (Fin (n - 1) × Bool)) :
    IsWidth (fun k θ => (strandPos w k θ).1) (fun k θ => (strandPos w k θ).2) 8⁻¹ :=
  ⟨by norm_num, fun θ a b hz hr => ClosedBraidBand.eq_of_strandPos_snd_eq w hz
    (hr.trans_lt (by norm_num))⟩

/-- The closed braid of a word has the class of its loop. -/
theorem mk_band_eq_wordClass (w : List (Fin (n - 1) × Bool)) :
    OrientedLinkClass.mk _
        (ClosedBraidBand.isBandFamily w (existsUnique_sameCycle_cycleMin (strandPerm w))) =
      wordClass w :=
  mk_eq_loopClass (isConfLoop_strandPos w) (isWidth_strandPos w)
    (existsUnique_sameCycle_cycleMin (strandPerm w))

/-- The class is unchanged by a change of the end of the word between two layered words with the
same permutation. -/
theorem wordClass_append (u : List (Fin (n - 1) × Bool)) {x y : List (Fin (n - 1) × Bool)}
    {ρ : Fin n → ℤ} (hx : StrictLayered x ρ) (hy : StrictLayered y ρ)
    (hperm : strandPerm x = strandPerm y) : wordClass (u ++ x) = wordClass (u ++ y) := by
  have hσ : strandPerm (u ++ y) = strandPerm (u ++ x) := by
    rw [strandPerm_append, strandPerm_append, hperm]
  have hy' := isConfLoop_strandPos (u ++ y)
  rw [hσ] at hy'
  refine (loopClass_eq_of_confHomotopic (confHomotopic_strandPos_append u hx hy hperm)
    (isConfLoop_strandPos (u ++ x)) hy').trans ?_
  simpa using loopClass_relabel (isConfLoop_strandPos (u ++ y)) (Equiv.refl _) hy'

/-- The class is unchanged when the first letter of the word is moved to the end. -/
theorem wordClass_rotate (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    wordClass (x :: w) = wordClass (w ++ [x]) := by
  have hφ : ContDiff ℝ ∞ fun θ : ℝ => θ + 2 * Real.pi / (w.length + 1) :=
    contDiff_id.add contDiff_const
  have hh := ConfHomotopic.comp_reparam (isConfLoop_strandPos (x :: w)) hφ (fun θ => by ring)
  have e1 : ∀ k θ, strandPos (w ++ [x]) k θ =
      strandPos (x :: w) ((BraidGroup.adjSwap n x.1).symm k)
        (θ + 2 * Real.pi / (w.length + 1)) := fun k θ => by
    rw [strandPos_append_singleton x w, show (BraidGroup.adjSwap n x.1).symm k =
      BraidGroup.adjSwap n x.1 k from by rw [Equiv.symm_apply_eq, adjSwap_adjSwap]]
  have h' := isConfLoop_strandPos (w ++ [x])
  simp only [e1] at h'
  refine ((loopClass_eq_of_confHomotopic hh (isConfLoop_strandPos (x :: w))
    hh.isConfLoop_right).trans (loopClass_relabel hh.isConfLoop_right _ h').symm).trans ?_
  congr 1 <;> funext k θ <;> rw [e1]

/-- **Closed braids of two words of one braid are isotopic.** -/
theorem mk_band_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    OrientedLinkClass.mk _
        (ClosedBraidBand.isBandFamily w (existsUnique_sameCycle_cycleMin (strandPerm w))) =
      OrientedLinkClass.mk _
        (ClosedBraidBand.isBandFamily w' (existsUnique_sameCycle_cycleMin (strandPerm w'))) := by
  rw [mk_band_eq_wordClass, mk_band_eq_wordClass]
  refine BraidGroup.wordInvariant wordClass wordClass_rotate
    (fun u i b => ?_) (fun u i j hij => ?_) (fun u i j hij => ?_) hw
  · have h := wordClass_append u (strictLayered_cancel i b) (strictLayered_nil _)
      (strandPerm_cancel i b)
    rwa [List.append_nil] at h
  · exact wordClass_append u (strictLayered_far hij) (strictLayered_far' hij)
      (strandPerm_far hij)
  · exact wordClass_append u (strictLayered_braid hij) (strictLayered_braid' hij)
      (strandPerm_braid hij)

end Homfly.LoopBands
