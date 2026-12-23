/-
Links of roots over the circle are transverse ℂ-links.
-/
import Canon.Lemmas.Knot.RootLink.Link
import Canon.Lemmas.Braid.ClosedBraid.PathLoop

/-!
# Roots over the circle and transverse ℂ-links

A loop of `n`-point configurations that consists of the roots of a monic polynomial in `u` whose
coefficients are polynomials in `z`, taken over the circle `|z| = 1`, closes up to a link that is
a transverse ℂ-link after the passage to the 3-sphere.

## Main results

* `Knot.exists_isTransverseCLinkOf_of_rootLoop`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Braid.ClosedBraid

noncomputable section

namespace Knot

namespace RootLink

variable {n : ℕ}

/-- The radii of a loop of roots, shifted off the axis, have a positive lower bound. -/
theorem exists_le_radius {π : Equiv.Perm (Fin n)} {r : Fin n → ℝ → ℝ} (hc : ∀ b, Continuous (r b))
    (hpos : ∀ b θ, 0 < r b θ) (hs : ∀ b θ, r b (θ + 2 * Real.pi) = r (π b) θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b θ, δ ≤ r b θ := by
  have hne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  choose x hx hmin using fun b => isCompact_Icc.exists_isMinOn hne (hc b).continuousOn
  obtain ⟨δ, hδ, hle⟩ := Braid.exists_pos_le_of_finite (fun b => r b (x b)) fun b => hpos b _
  refine ⟨δ, hδ, fun b θ => ?_⟩
  obtain ⟨j, θ₀, hθ₀, rfl⟩ := Braid.exists_int_mul_add_mem_Ico θ
  rw [Braid.shift_int_mul hs j b θ₀]
  exact (hle _).trans (hmin _ ⟨hθ₀.1, hθ₀.2.le⟩)

variable {A : Fin n → Polynomial ℂ} {π : Equiv.Perm (Fin n)}

/-- All small scales satisfy the conditions under which the strands are cut out. -/
theorem Strip.eventually_isSmall (D : Strip A π) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D.IsSmall ε := by
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hpos : 0 < 1 - Real.exp (-(2 * D.η * Real.sin 1)) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos (mul_pos two_pos D.η_pos) hsin
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < 1 := eventually_lt_nhds one_pos
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε * D.bound < 1 / 2 :=
    (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const (by simp)
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), (ε * D.bound) ^ 2 < 1 - Real.exp (-(2 * D.η * Real.sin 1)) :=
    ((continuous_id.mul continuous_const).pow 2).continuousAt.eventually_lt continuousAt_const
      (by simpa using hpos)
  have h4 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ^ 2 * (2 * (D.bound * D.bound')) < D.slope / 2 :=
    ((continuous_id.pow 2).mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using half_pos D.slope_pos)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2,
    nhdsWithin_le_nhds h3, nhdsWithin_le_nhds h4] with ε e0 e1 e2 e3 e4
  exact ⟨e0, e1.le, e2.le, e3, e4.le⟩

/-- The position of a strand, blown up by the scale, is near the root over the circle. -/
theorem Strands.abs_blowUp_le {D : Strip A π} (T : Strands D) {U : Fin n → ℝ → ℂ}
    (hT : ∀ b θ, ‖T.root b θ - U b θ‖ ≤ D.bound' * (2 * (T.ε * D.bound) ^ 2 / D.slope))
    (b : Fin n) (θ : ℝ) :
    |((T.pos b θ).1 - 1) / T.ε - (U b θ).im| ≤
        T.ε * (4 * D.bound ^ 2 + 2 * D.bound' * D.bound ^ 2 / D.slope) ∧
      |(T.pos b θ).2 / T.ε - (U b θ).re| ≤
        T.ε * (4 * D.bound ^ 2 + 2 * D.bound' * D.bound ^ 2 / D.slope) := by
  have hε := T.small.pos
  have hm := D.slope_pos
  have hB := D.one_le_bound
  set u := T.root b θ with hu
  set q := 1 - T.ε * u.im with hq
  have hq2 : 1 / 2 ≤ q := T.half_le b θ
  have hq0 : 0 < q := one_half_pos.trans_le hq2
  have hsq : 1 - T.modulus b θ ≤ (T.ε * D.bound) ^ 2 ∧ T.modulus b θ ≤ 1 := by
    have h1 := T.modulus_sq b θ
    have h2 : 0 ≤ T.modulus b θ := (Real.exp_pos _).le
    have h3 : T.ε ^ 2 * ‖u‖ ^ 2 ≤ (T.ε * D.bound) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (T.norm_root_le b θ) 2)
        (sq_nonneg _)
    have h4 : 0 ≤ T.ε ^ 2 * ‖u‖ ^ 2 := by positivity
    constructor <;> nlinarith
  have hdiff : ∀ x : ℝ, |x| ≤ ‖u - U b θ‖ →
      |x| ≤ T.ε * (2 * D.bound' * D.bound ^ 2 / D.slope) := fun x hx => by
    refine (hx.trans (hT b θ)).trans ?_
    have h : 0 ≤ T.ε * (2 * D.bound' * D.bound ^ 2 / D.slope) :=
      mul_nonneg hε.le (div_nonneg (by have := D.bound'_nonneg; positivity) hm.le)
    calc D.bound' * (2 * (T.ε * D.bound) ^ 2 / D.slope)
        = T.ε * (T.ε * (2 * D.bound' * D.bound ^ 2 / D.slope)) := by ring
      _ ≤ 1 * (T.ε * (2 * D.bound' * D.bound ^ 2 / D.slope)) :=
        mul_le_mul_of_nonneg_right T.small.le_one h
      _ = _ := one_mul _
  have hdivq : ∀ x : ℝ, |x| ≤ T.ε * D.bound ^ 2 → |x / q| ≤ T.ε * (2 * D.bound ^ 2) :=
    fun x hx => by
      rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
      have h0 : 0 ≤ T.ε * D.bound ^ 2 := by positivity
      nlinarith
  have him := T.abs_im_le b θ
  have hre := T.abs_re_le b θ
  rw [← hu] at him hre
  constructor
  · have e : ((T.pos b θ).1 - 1) / T.ε - (U b θ).im =
        (T.modulus b θ - 1) / T.ε / q + T.ε * (u.im * u.im) / q + (u.im - (U b θ).im) := by
      have hq' := hq0.ne'
      simp only [Strands.pos, ← hu, ← hq]
      field_simp
      rw [hq]
      ring
    have h1 : |(T.modulus b θ - 1) / T.ε| ≤ T.ε * D.bound ^ 2 := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, abs_of_nonpos (by linarith [hsq.2])]
      nlinarith [hsq.1]
    have h2 : |T.ε * (u.im * u.im)| ≤ T.ε * D.bound ^ 2 := by
      rw [abs_mul, abs_of_pos hε, abs_mul, sq]
      gcongr
    have h3 := hdiff (u.im - (U b θ).im) (by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _)
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    linarith [hdivq _ h1, hdivq _ h2]
  · have e : (T.pos b θ).2 / T.ε - (U b θ).re =
        T.ε * (u.re * u.im) / q + (u.re - (U b θ).re) := by
      have hq' := hq0.ne'
      simp only [Strands.pos, ← hu, ← hq]
      field_simp
      rw [hq]
      ring
    have h2 : |T.ε * (u.re * u.im)| ≤ T.ε * D.bound ^ 2 := by
      rw [abs_mul, abs_of_pos hε, abs_mul, sq]
      gcongr
    have h3 := hdiff (u.re - (U b θ).re) (by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h0 : 0 ≤ T.ε * D.bound ^ 2 := by positivity
    linarith [hdivq _ h2]

end RootLink

open RootLink in
/-- **Roots over the circle give transverse ℂ-links.** If the strands `U` are the simple roots,
over the circle `|z| = 1`, of a monic polynomial in `u` with polynomial coefficients in `z`,
the link of the strands at radius `R₀ + Im U` and height `Re U` is, in the 3-sphere, equivalent
to a transverse ℂ-link. -/
theorem exists_isTransverseCLinkOf_of_rootLoop {n m : ℕ} (hn : 0 < n)
    (A : Fin n → Polynomial ℂ) (π : Equiv.Perm (Fin n)) (U : Fin n → ℝ → ℂ)
    (hU : ∀ b, ContDiff ℝ ∞ (U b)) (hinj : ∀ θ, Function.Injective fun b => U b θ)
    (hroots : ∀ θ : ℝ, MonicRoots.IsRoots
      (fun l => (A l).eval (Complex.exp (θ * Complex.I))) fun b => U b θ)
    (hπ : ∀ b θ, U b (θ + 2 * Real.pi) = U (π b) θ) (R₀ : ℝ)
    (hR₀ : ∀ b θ, 0 < R₀ + (U b θ).im) (f : Fin m → Fin n)
    (hf : ∀ k, ∃! c, π.SameCycle (f c) k)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (hK : ∀ c t, K c t = cyl (R₀ + (U (f c) (Function.minimalPeriod π (f c) * t)).im,
      (U (f c) (Function.minimalPeriod π (f c) * t)).re) (Function.minimalPeriod π (f c) * t)) :
    ∃ (g : MvPolynomial (Fin 2) ℂ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      IsTransverseCLinkOf g L ∧ K.toSphere.Equivalent L := by
  obtain ⟨D, hD⟩ := exists_strip A π U hU hinj hroots hπ
  set r : Fin n → ℝ → ℝ := fun b θ => R₀ + (U b θ).im with hr
  set z : Fin n → ℝ → ℝ := fun b θ => (U b θ).re with hz
  have hbase : Braid.IsConfLoop π r z :=
    { contDiff_r := fun b => contDiff_const.add (Complex.imCLM.contDiff.comp (hU b))
      contDiff_z := fun b => Complex.reCLM.contDiff.comp (hU b)
      pos := hR₀
      inj := fun θ a b h1 h2 => hinj θ (Complex.ext h2 (add_left_cancel h1))
      shift_r := fun a θ => by simp [hr, hπ]
      shift_z := fun a θ => by simp [hz, hπ] }
  obtain ⟨δ, hδ, hsep⟩ := hbase.exists_separation
  obtain ⟨ρ, hρ, hle⟩ := exists_le_radius (fun b => hbase.continuous_r b) hR₀ hbase.shift_r
  set M := 4 * D.bound ^ 2 + 2 * D.bound' * D.bound ^ 2 / D.slope with hM
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D.IsSmall ε ∧ ε * M < min (δ / 2) ρ :=
    D.eventually_isSmall.and (nhdsWithin_le_nhds ((continuous_id.mul
      continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using lt_min (half_pos hδ) hρ)))
  obtain ⟨ε, hε, hεM⟩ := hev.exists
  rw [lt_min_iff] at hεM
  obtain ⟨S, hS, hspec, huniq, hshift, hest⟩ := D.exists_strands hε
  set T : Strands D := ⟨ε, hε, S, hS, hspec, huniq, hshift⟩ with hT
  have hest' := fun b θ => T.abs_blowUp_le (U := U) (fun b θ => by
    rw [← hD b θ]
    exact hest b θ) b θ
  set r' : Fin n → ℝ → ℝ := fun b θ => R₀ + ((T.pos b θ).1 - 1) / ε with hr'
  set z' : Fin n → ℝ → ℝ := fun b θ => (T.pos b θ).2 / ε with hz'
  have hcr : ∀ b θ, |r' b θ - r b θ| ≤ ε * M := fun b θ => by
    rw [hr', hr, add_sub_add_left_eq_sub]
    exact (hest' b θ).1
  have hcz : ∀ b θ, |z' b θ - z b θ| ≤ ε * M := fun b θ => (hest' b θ).2
  have h1 : Braid.ConfHomotopic π r z r' z' := by
    refine Braid.ConfHomotopic.of_close hbase hsep
      (fun b => contDiff_const.add (((T.contDiff_pos b).fst.sub contDiff_const).div_const _))
      (fun b => (T.contDiff_pos b).snd.div_const _)
      (fun b θ => ?_) (fun b θ => by simp only [hr', T.pos_shift])
      (fun b θ => by simp only [hz', T.pos_shift])
      (fun b θ => (hcr b θ).trans_lt hεM.1) (fun b θ => (hcz b θ).trans_lt hεM.1)
    linarith [(abs_le.1 (hcr b θ)).1, hle b θ]
  have h' := h1.isConfLoop_right
  have hscale : ∀ x : ℝ, x ≠ 0 → 0 < x / ε * x := fun x hx => by
    rw [div_mul_eq_mul_div]
    exact div_pos (mul_self_pos.2 hx) hε.pos
  have h2 : Braid.ConfHomotopic π r' z' (fun b θ => (T.pos b θ).1) fun b θ => (T.pos b θ).2 := by
    refine Braid.ConfHomotopic.of_pattern h' (fun b => (T.contDiff_pos b).fst)
      (fun b => (T.contDiff_pos b).snd) T.pos_fst_pos (fun b θ => by simp [T.pos_shift])
      (fun b θ => by simp [T.pos_shift]) fun θ a b hab => ?_
    rcases h'.ne_or_ne θ hab with h | h
    · refine Or.inl ?_
      have e : r' a θ - r' b θ = ((T.pos a θ).1 - (T.pos b θ).1) / ε := by rw [hr']; ring
      rw [e]
      exact hscale _ fun h0 => h (sub_eq_zero.1 (by rw [e, h0, zero_div]))
    · refine Or.inr ?_
      have e : z' a θ - z' b θ = ((T.pos a θ).2 - (T.pos b θ).2) / ε := by rw [hz']; ring
      rw [e]
      exact hscale _ fun h0 => h (sub_eq_zero.1 (by rw [e, h0, zero_div]))
  have hinj' : ∀ θ, Function.Injective fun b => T.pos b θ := fun θ a b hab =>
    h2.isConfLoop_right.inj θ a b (congrArg Prod.fst hab) (congrArg Prod.snd hab)
  refine ⟨poly (ε : ℂ) A, (T.link f hf hinj').toSphere,
    T.isTransverseCLinkOf_link f hf hinj' hn, ?_⟩
  exact (Link.IsotopicB.toSphere (isotopic_of_confHomotopic (h1.trans h2) f hf K
    (T.link f hf hinj') hK fun c t => rfl)).equivalent

end Knot
