/-
A knot in a thin tube around an unknot is a closed braid.
-/
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.Braid.ConfLoop.HolonomyClose
import Canon.Lemmas.Braid.ConfLoop.Turns
import Canon.Lemmas.Knot.RingKnot.Circle

/-!
# Knots in thin tubes around an unknot

Let an unknot carry a positive frame `e₁`, `e₂`.  A loop of configurations `z` of `N + 1` points
of the plane whose monodromy is one cycle gives a knot in a thin tube along the frame.  For small
tubes it is a closure of the holonomy of `z`, in the coordinates `(re, - im)`, times a power of
the full twist that depends only on the frame.

## Main result

* `Knot.exists_turns_isClosure_ring`
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Knot

open Braid Braid.ClosedBraid

/-- A loop of configurations of the plane is relabelled by the powers of its monodromy. -/
private theorem shift_complex {A : Type*} {σ : Equiv.Perm A} {f : A → ℝ → ℂ}
    (hf : ∀ a θ, f a (θ + 2 * Real.pi) = f (σ a) θ) (k : ℤ) (a : A) (θ : ℝ) :
    f a (θ + k * (2 * Real.pi)) = f ((σ ^ k) a) θ :=
  Complex.ext
    (shift_int_mul (f := fun b x => (f b x).re) (fun b x => by simp only [hf b x]) k a θ)
    (shift_int_mul (f := fun b x => (f b x).im) (fun b x => by simp only [hf b x]) k a θ)

/-- **Knots in thin tubes around an unknot are closed braids.**  There is a number `m` of full
twists, the Gauss integral of the unknot plus the twist of the frame, such that for every smooth
loop of configurations `z` of the
plane whose monodromy `σ` is one cycle, with holonomy `g`, the knot in a thin tube along the frame
is a closure of `g` times the `m`-th power of the full twist. -/
theorem exists_turns_isClosure_ring
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsUnknot)
    {e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂)
    (h₁p : Function.Periodic e₁ (2 * Real.pi)) (h₂p : Function.Periodic e₂ (2 * Real.pi))
    (hd : ∀ t, 0 < ⟪deriv (K 0) t, cross (e₁ t) (e₂ t)⟫_ℝ) :
    ∃ m : ℤ, Jacobi.gaussSelfLinking K + frameTwist (K 0) e₁ = m ∧
      ∀ {N : ℕ} {σ : Equiv.Perm (Fin (N + 1))} {z : Fin (N + 1) → ℝ → ℂ},
      (∀ a, ContDiff ℝ ∞ (z a)) → (∀ θ, Function.Injective fun a => z a θ) →
      (∀ a θ, z a (θ + 2 * Real.pi) = z (σ a) θ) → (∀ a b, σ.SameCycle a b) →
      ∀ {g : BraidGroup (N + 1)},
        Holonomy (fun a θ => (z a θ).re) (fun a θ => -(z a θ).im) 0 (2 * Real.pi) g →
        ∀ a₀ : Fin (N + 1), ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            (∀ t, L 0 t = ringPoint (K 0) e₁ e₂ ((N + 1 : ℕ) * t)
              (ε * z a₀ ((N + 1 : ℕ) * t))) ∧
            IsClosure (g * dualGarside (N + 1) ^ ((N + 1 : ℤ) * m)) L := by
  obtain ⟨m, htw, hm⟩ := exists_turns_ring_isotopic_cyl hK h₁ h₂ h₁p h₂p hd
  refine ⟨m, htw, fun {N σ z} hz hinj hshift hcyc {g} hg a₀ => ?_⟩
  have hper : Function.minimalPeriod σ a₀ = N + 1 := minimalPeriod_eq_of_forall_sameCycle hcyc a₀
  have hwinj : ∀ (s : ℝ) (k : ℤ), z a₀ (s + k * (2 * Real.pi)) = z a₀ s →
      ((N + 1 : ℕ) : ℤ) ∣ k := by
    intro s k h
    rw [shift_complex hshift k a₀ s] at h
    rw [← hper]
    exact minimalPeriod_dvd_of_zpow_apply σ a₀ (hinj s h)
  have hwp : Function.Periodic (z a₀) ((N + 1 : ℕ) * (2 * Real.pi)) := fun s => by
    have h := shift_complex hshift (Function.minimalPeriod σ a₀) a₀ s
    rw [zpow_natCast, pow_minimalPeriod_apply, hper, Int.cast_natCast] at h
    exact h
  obtain ⟨ε₁, hε₁, hring⟩ := hm N.succ_pos (hz a₀) hwp hwinj
  -- the turned feet
  set v : Fin (N + 1) → ℝ → ℂ := fun a θ => Complex.exp (m * θ * Complex.I) * z a θ with hv
  have hvs : ∀ a, ContDiff ℝ ∞ (v a) := fun a =>
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp).mul (hz a)
  have hexp : ∀ θ : ℝ, Complex.exp (m * (θ + 2 * Real.pi : ℝ) * Complex.I) =
      Complex.exp (m * θ * Complex.I) := fun θ => by
    have e : (m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        m * θ * Complex.I + m * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_eq_one_iff.2 ⟨m, rfl⟩, mul_one]
  have hvshift : ∀ a θ, v a (θ + 2 * Real.pi) = v (σ a) θ := fun a θ => by
    simp only [hv, hexp, hshift]
  have hvinj : ∀ θ, Function.Injective fun a => v a θ := fun θ a b h =>
    hinj θ (mul_left_cancel₀ (Complex.exp_ne_zero _) h)
  have hperiod : ∀ a, Function.Periodic (v a) ((N + 1 : ℕ) * (2 * Real.pi)) := fun a s => by
    have h := shift_complex hvshift (Function.minimalPeriod σ a) a s
    rw [zpow_natCast, pow_minimalPeriod_apply, minimalPeriod_eq_of_forall_sameCycle hcyc a,
      Int.cast_natCast] at h
    exact h
  have hwT : (0 : ℝ) < (N + 1 : ℕ) * (2 * Real.pi) := by positivity
  have hbound : ∀ a, ∃ M, ∀ s, |(v a s).re| ≤ M := fun a => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hvs a).continuous.continuousOn
      (s := Icc (0 : ℝ) ((N + 1 : ℕ) * (2 * Real.pi))))
    refine ⟨M, fun s => (Complex.abs_re_le_norm _).trans ?_⟩
    rw [← NormalBand.periodic_toIcoMod (hperiod a) hwT s]
    refine hM _ ?_
    have := toIcoMod_mem_Ico hwT 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  choose M hM using hbound
  refine ⟨min ε₁ (1 / (∑ a, |M a| + 1)), lt_min hε₁ (by positivity), fun ε hε hle => ?_⟩
  obtain ⟨L, L', hL, hL', hiso⟩ := hring ε hε (hle.trans (min_le_left _ _))
  refine ⟨L, hL, ?_⟩
  set r : Fin (N + 1) → ℝ → ℝ := fun a θ => 1 + ε * (v a θ).re with hr
  set h : Fin (N + 1) → ℝ → ℝ := fun a θ => -(ε * (v a θ).im) with hh
  have hpos : ∀ a θ, 0 < r a θ := fun a θ => by
    have h1 : |(v a θ).re| ≤ ∑ b, |M b| :=
      ((hM a θ).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun b _ => abs_nonneg (M b)) (Finset.mem_univ a))
    have h2 : ε * (∑ b, |M b| + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
    simp only [hr]
    nlinarith [neg_abs_le (v a θ).re, hε]
  have hc : IsConfLoop σ r h :=
    { contDiff_r := fun a => contDiff_const.add
        (contDiff_const.mul (Complex.reCLM.contDiff.comp (hvs a)))
      contDiff_z := fun a => (contDiff_const.mul (Complex.imCLM.contDiff.comp (hvs a))).neg
      pos := hpos
      inj := fun θ a b hrab hhab => hvinj θ <| Complex.ext
        (mul_left_cancel₀ hε.ne' (add_left_cancel hrab))
        (mul_left_cancel₀ hε.ne' (neg_injective hhab))
      shift_r := fun a θ => by simp only [hr, hvshift]
      shift_z := fun a θ => by simp only [hh, hvshift] }
  -- the holonomy of the turned loop
  obtain ⟨g', hg', hconj⟩ := exists_holonomy_turns (fun a => (hz a).continuous) hinj
    (fun a => by simpa using hshift a 0) hg m
  obtain ⟨g'', hg''⟩ := exists_holonomy hc.continuous_r hc.continuous_z
    fun θ _ a b hab => hc.ne_or_ne θ hab
  have hconj' : IsConj g' g'' := by
    refine (@Holonomy.isConj_of_family _
      (fun u a θ => max 0 (min u 1) + (1 - max 0 (min u 1) * (1 - ε)) * (v a θ).re)
      (fun u a θ => -((1 - max 0 (min u 1) * (1 - ε)) * (v a θ).im)) σ)
      (fun a => ?_) (fun a => ?_) ?_ ?_ ?_ ?_ ?_
    · have := (hvs a).continuous; fun_prop
    · have := (hvs a).continuous; fun_prop
    · intro u _ θ _ a b hab
      by_contra hc'
      rw [not_or, not_ne_iff, not_ne_iff] at hc'
      have hs : 0 < 1 - max 0 (min u 1) * (1 - ε) := by
        have h0 := le_max_left (0 : ℝ) (min u 1)
        rcases (max_le (zero_le_one' ℝ) (min_le_right u 1)).eq_or_lt with h1 | h1
        · rw [h1]; linarith
        · nlinarith [mul_nonneg h0 hε.le]
      exact hab (hvinj θ (Complex.ext (mul_left_cancel₀ hs.ne' (add_left_cancel hc'.1))
        (mul_left_cancel₀ hs.ne' (neg_injective hc'.2))))
    · intro u _ a
      simpa using congrArg (fun x : ℂ => max 0 (min u 1) +
        (1 - max 0 (min u 1) * (1 - ε)) * x.re) (hvshift a 0)
    · intro u _ a
      simpa using congrArg (fun x : ℂ => -((1 - max 0 (min u 1) * (1 - ε)) * x.im)) (hvshift a 0)
    · exact hg'.congr (fun a θ _ => by simp [hv]) fun a θ _ => by simp [hv]
    · exact hg''.congr (fun a θ _ => by simp [hr]) fun a θ _ => by simp [hh]
  -- the word of the loop
  obtain ⟨e, w, hσw, hhom⟩ := exists_confHomotopic_strandPos hc
  obtain ⟨R, Z, hR, hZ, hI, hR0, hZ0, hR1, hZ1⟩ := id hhom
  have hw : IsConj g'' (BraidGroup.mk (N + 1) (FreeGroup.mk w)) :=
    (@Holonomy.isConj_of_family _ R Z (strandPerm w)) (fun a => (hR a).continuous)
      (fun a => (hZ a).continuous) (fun u hu θ _ a b hab => (hI u hu).ne_or_ne θ hab)
      (fun u hu a => by simpa using (hI u hu).shift_r a 0)
      (fun u hu a => by simpa using (hI u hu).shift_z a 0)
      (by rw [hR0, hZ0]; exact hg''.relabel e.symm)
      (by rw [hR1, hZ1]; exact (readsOn_strandPos w).holonomy)
  obtain ⟨d, hd'⟩ := isConj_iff.1 (((hconj.trans hconj').trans hw).symm)
  have hf : ∀ k, ∃! c : Fin 1, (strandPerm w).SameCycle (e a₀) k := fun k =>
    ⟨0, by rw [← hσw]; exact (sameCycle_conj_iff e σ a₀ k).2 (hcyc _ _),
      fun c _ => Subsingleton.elim c 0⟩
  have hcl : IsClosure (g * dualGarside (N + 1) ^ ((N + 1 : ℤ) * m))
      (closedBraid w (fun _ => e a₀) hf) := by
    rw [← hd']
    exact IsClosure.conj
      ⟨w, _, rfl, isClosedBraid_closedBraid w (fun _ => e a₀) hf, .refl _⟩ d
  have hperw : Function.minimalPeriod (strandPerm w) (e a₀) = N + 1 := by
    rw [← hσw, minimalPeriod_conj, hper]
  have hiso' : L'.IsotopicB (closedBraid w (fun _ => e a₀) hf) :=
    isotopic_of_confHomotopic hhom (fun _ => e a₀) hf L' _ (fun c t => by
      obtain rfl : c = 0 := Subsingleton.elim _ _
      rw [hL', hperw, Equiv.symm_apply_apply]) (fun c t => closedBraid_apply ..)
  exact hcl.of_isotopic (hiso.trans hiso').symm

end Knot

end
