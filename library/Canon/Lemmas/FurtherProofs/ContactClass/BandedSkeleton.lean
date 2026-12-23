/-
The trajectories of the Liouville field that do not leave the page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BandedLiouville
import Canon.Lemmas.FurtherProofs.ContactClass.SlabChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Trajectories of the Liouville field

The Liouville field of the disc with bands carries every point off the skeleton out of the compact
part.  A function of the surface that is positive off the skeleton and zero on it grows
exponentially along the trajectories, and it is bounded.

* `ContactClass.BandedPlane.IsLiouville.mem_skeleton`: a trajectory that stays in the compact part
  begins on the skeleton.
-/

open Set Function Filter Complex FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace ContactClass

/-- A bounded function that grows exponentially is not positive. -/
theorem nonpos_of_le_deriv {f : ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε) (hM : ∀ s, 0 ≤ s → f s ≤ M)
    (hf : ∀ s, 0 ≤ s → ∃ r, HasDerivAt f r s ∧ ε * f s ≤ r) : f 0 ≤ 0 := by
  by_contra! h0
  choose! r hr hrf using hf
  have hg : ∀ s, 0 ≤ s → HasDerivAt (fun s => f s * Real.exp (-(ε * s)))
      (r s * Real.exp (-(ε * s)) + f s * (Real.exp (-(ε * s)) * -(ε * 1))) s := fun s hs =>
    (hr s hs).mul (((hasDerivAt_id s).const_mul ε).neg.exp)
  have hmono : MonotoneOn (fun s => f s * Real.exp (-(ε * s))) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [(hg s (interior_subset hs)).deriv]
    nlinarith [mul_nonneg (Real.exp_pos (-(ε * s))).le (sub_nonneg.2 (hrf s (interior_subset hs)))]
  have hs : 0 ≤ M / (ε * f 0) := div_nonneg (h0.le.trans (hM 0 le_rfl)) (by positivity)
  have h1 := hmono (self_mem_Ici (a := (0 : ℝ))) hs hs
  have h2 : ε * (M / (ε * f 0)) = M / f 0 := by field_simp
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, h2] at h1
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (M / f 0)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (M / f 0)) h0.le
  rw [mul_add, mul_div_cancel₀ _ h0.ne'] at h4
  linarith [hM _ hs]

/-- In a band the profile rises or the height is not zero. -/
theorem exists_le_deriv_saddleProfile :
    ∃ m > 0, ∀ t ∈ Icc (-1 : ℝ) 1, m ≤ t ^ 2 + deriv saddleProfile t := by
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    ((continuous_pow 2).add (contDiff_saddleProfile.continuous_deriv (by simp))).continuousOn
  refine ⟨t ^ 2 + deriv saddleProfile t, ?_, fun r hr => ht hr⟩
  rcases eq_or_ne t 0 with rfl | h
  · linarith [one_le_deriv_saddleProfile_zero]
  · have := deriv_saddleProfile_nonneg t
    positivity

/-- The product of the height and the profile is at least the square of the height. -/
theorem sq_le_mul_saddleProfile {t : ℝ} (h : |t| < 1) : t ^ 2 ≤ t * saddleProfile t := by
  have h1 := abs_lt.1 h
  rcases le_total 0 t with h0 | h0
  · nlinarith [le_saddleProfile h0 h1.2.le]
  · have h2 := le_saddleProfile (neg_nonneg.2 h0) (neg_le.2 h1.1.le)
    rw [saddleProfile_neg] at h2
    nlinarith

/-- The cosine falls along the radial direction at least as fast as it lies below one. -/
theorem one_sub_cos_le {x : ℝ} (hx : |x| < π) (h : -1 / 2 < Real.cos x) :
    1 - Real.cos x ≤ x * Real.sin x := by
  have h1 := abs_lt.1 hx
  have hc : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, div_lt_div_of_pos_right
      h1.2 zero_lt_two⟩
  have h2 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  have h3 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have h4 := Real.sin_sq_add_cos_sq (x / 2)
  have h5 : 1 / 2 < Real.cos (x / 2) := by nlinarith
  have h6 : Real.sin (x / 2) ^ 2 ≤ x / 2 * Real.sin (x / 2) := by
    rcases le_total 0 x with h | h
    · nlinarith [Real.sin_le (show 0 ≤ x / 2 by linarith),
        Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ x / 2 from div_nonneg h zero_le_two)
            (by linarith)]
    · nlinarith [Real.le_sin (show x / 2 ≤ 0 by linarith),
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (show x / 2 ≤ 0 from div_nonpos_of_nonpos_of_nonneg h
            zero_le_two) (by linarith)]
  nlinarith [mul_nonneg ((sq_nonneg (Real.sin (x / 2))).trans h6) (sub_nonneg.2 h5.le)]

/-- A function of the disc that vanishes on the skeleton and is positive off it. -/
def discGrowth (d : ℕ) (ζ : ℂ) : ℝ :=
  (10 - normSq ζ) ^ (d + 1) * (normSq ζ * (normSq ζ ^ d - lobes d ζ))

/-- The same function in the coordinates of a band. -/
def bandGrowth (d : ℕ) (z : ℂ) : ℝ := (25 - z.im ^ 2) ^ (d + 1) * (1 - Real.cos (2 * d * z.re))

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)}

/-- The lobes are bounded by the power of the radius. -/
theorem abs_lobes_le (ζ : ℂ) : |lobes d ζ| ≤ normSq ζ ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num [lobes]
  · rw [lobes, if_neg hd.ne', sub_zero, normSq_eq_norm_sq, ← pow_mul, ← norm_pow]
    exact abs_re_le_norm _

/-- The two functions agree where the bands are glued to the disc. -/
theorem discGrowth_gluePoint (i : Fin d) {z : ℂ} (hz : z ∈ band d) :
    discGrowth d (gluePoint e i z) = bandGrowth d z := by
  have h1 := abs_lt.1 hz.2
  have key : ∀ {w : ℂ} {j : ℕ}, w.im < 5 → discGrowth d (endMap d j w) = bandGrowth d w := by
    intro w j hw
    rw [discGrowth, bandGrowth, normSq_endMap hw, lobes_endMap (Fin.pos i) hw,
      show 25 - w.im ^ 2 = (10 - (5 - w.im)) * (5 - w.im) by ring, mul_pow]
    ring
  unfold gluePoint
  split_ifs with h
  · exact key (by linarith)
  · rw [key (by simp only [neg_im]; exact neg_lt.2 (lt_of_le_of_lt (by norm_num) h1.1)), bandGrowth,
      bandGrowth]
    simp

/-- The middle of a band is where the cosine is one. -/
theorem eq_zero_of_one_le_cos (hd : 0 < d) {δ : ℝ} (hδ : |δ| < π / (2 * d))
    (h : 1 ≤ Real.cos (2 * d * δ)) : δ = 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [abs_lt, lt_div_iff₀ (by positivity), ← neg_div, div_lt_iff₀ (by positivity)] at hδ
  simpa [hd.ne'] using (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1
    (le_antisymm (Real.cos_le_one _) h)

/-- Where the function of the disc is not positive lies the skeleton. -/
theorem eq_zero_or_exists_of_discGrowth_nonpos {ζ : ℂ} (hζ : normSq ζ < 5)
    (h : discGrowth d ζ ≤ 0) :
    ζ = 0 ∨ ∃ j : Fin (2 * d), ζ = ‖ζ‖ * exp ((π * j / d : ℝ) * I) := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  have hq : 0 < normSq ζ := normSq_pos.2 h0
  have h1 : normSq ζ ^ d ≤ lobes d ζ := sub_nonpos.1 (nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right h (pow_pos (by linarith) _)) hq)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num [lobes] at h1
  have h2 : ζ ^ (2 * d) ∈ slitPlane := by
    rw [lobes, if_neg hd.ne', sub_zero] at h1
    exact Or.inl ((pow_pos hq d).trans_le h1)
  obtain ⟨j, hj, z, hre, him, rfl⟩ := exists_endMap_eq hd h2
  have him5 : z.im < 5 := him.trans_lt (sub_lt_self _ hq)
  rw [normSq_endMap him5] at hq
  rw [normSq_endMap him5, lobes_endMap hd him5, le_mul_iff_one_le_right (pow_pos hq d)] at h1
  refine ⟨⟨j, hj⟩, ?_⟩
  rw [endMap, exp_add, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← ofReal_exp, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, eq_zero_of_one_le_cos hd hre h1, add_zero]

/-- The function of the disc is not negative, and it is bounded. -/
theorem discGrowth_mem_Icc {ζ : ℂ} (hζ : normSq ζ < 5) :
    discGrowth d ζ ∈ Icc 0 (2 * 25 ^ (d + 1)) := by
  have h1 := abs_le.1 (abs_lobes_le (d := d) ζ)
  have h2 := normSq_nonneg ζ
  have h3 : 0 ≤ (10 - normSq ζ) ^ (d + 1) := pow_nonneg (sub_nonneg.2 (hζ.le.trans (by norm_num))) _
  refine ⟨mul_nonneg h3 (mul_nonneg h2 (sub_nonneg.2 h1.2)), ?_⟩
  calc discGrowth d ζ ≤ (10 - normSq ζ) ^ (d + 1) * (normSq ζ * (2 * normSq ζ ^ d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h2) h3
    _ = 2 * ((10 - normSq ζ) * normSq ζ) ^ (d + 1) := by rw [mul_pow]; ring
    _ ≤ 2 * 25 ^ (d + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (sub_nonneg.2 (hζ.le.trans (by norm_num))) h2)
            (by nlinarith [sq_nonneg (normSq ζ - 5)]) _) zero_le_two

/-- Along the radial field the function of the disc grows exponentially. -/
theorem exists_hasDerivAt_discGrowth (d : ℕ) {x : ℝ → ℂ} {s c : ℝ} (hc : 0 < c)
    (hx : HasDerivAt x ((c / 2 : ℝ) * x s) s) (hs : normSq (x s) < 9 / 2) :
    ∃ r, HasDerivAt (fun s => discGrowth d (x s)) r s ∧ c / 10 * discGrowth d (x s) ≤ r := by
  have hre : HasDerivAt (fun s => (x s).re) (c / 2 * (x s).re) s :=
    (reCLM.hasFDerivAt.comp_hasDerivAt s hx).congr_deriv (re_ofReal_mul _ _)
  have him : HasDerivAt (fun s => (x s).im) (c / 2 * (x s).im) s :=
    (imCLM.hasFDerivAt.comp_hasDerivAt s hx).congr_deriv (im_ofReal_mul _ _)
  have hq : HasDerivAt (fun s => normSq (x s)) (c * normSq (x s)) s := by
    simp only [normSq_apply]
    exact ((hre.mul hre).add (him.mul him)).congr_deriv (by ring)
  have hL : HasDerivAt (fun s => lobes d (x s)) (c * (d * lobes d (x s))) s := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa [lobes] using hasDerivAt_const s (1 - 2 : ℝ)
    · simp only [lobes, if_neg hd.ne', sub_zero]
      refine (reCLM.hasFDerivAt.comp_hasDerivAt s (hx.pow (2 * d))).congr_deriv ?_
      rw [← pow_sub_one_mul (show 2 * d ≠ 0 by omega) (x s), reCLM_apply, ← re_ofReal_mul,
        ← re_ofReal_mul]
      push_cast
      ring_nf
  refine ⟨_, ((hq.const_sub 10).pow (d + 1)).mul (hq.mul ((hq.pow d).sub hL)), ?_⟩
  have h1 : (d : ℝ) * normSq (x s) ^ (d - 1) * normSq (x s) = d * normSq (x s) ^ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [mul_assoc, pow_sub_one_mul hd.ne']
  have h2 := sub_nonneg.2 (abs_le.1 (abs_lobes_le (d := d) (x s))).2
  have h3 := normSq_nonneg (x s)
  simp only [discGrowth, add_tsub_cancel_right, Pi.pow_apply, Nat.cast_add, Nat.cast_one]
  generalize normSq (x s) = q at *
  have hA : 0 ≤ c * (10 - q) ^ d * (q * (q ^ d - lobes d (x s))) :=
    mul_nonneg (mul_nonneg hc.le (pow_nonneg (sub_nonneg.2 (hs.le.trans (by norm_num))) d))
        (mul_nonneg h3 h2)
  have h4 : (10 - q) / 10 ≤ (d + 1) * (10 - 2 * q) := by
    nlinarith [mul_nonneg (d.cast_nonneg (α := ℝ)) (show 0 ≤ 10 - 2 * q by linarith)]
  have h5 := mul_le_mul_of_nonneg_left h4 hA
  linear_combination h5 - (10 - q) ^ (d + 1) * q * c * h1

/-- Along the Liouville field of a band the function grows exponentially. -/
theorem exists_hasDerivAt_bandGrowth {m c : ℝ} (hc : 0 < c) (hm0 : 0 < m)
    (hm : ∀ t ∈ Icc (-1 : ℝ) 1, m ≤ t ^ 2 + deriv saddleProfile t) {x : ℝ → ℂ} {s : ℝ}
    (hx : HasDerivAt x ⟨c * (5 * deriv saddleProfile (x s).im * (x s).re),
      c * ((x s).im - 5 * saddleProfile (x s).im)⟩ s) (hs : x s ∈ band d)
    (hcos : -1 / 2 < Real.cos (2 * d * (x s).re)) :
    ∃ r, HasDerivAt (fun s => bandGrowth d (x s)) r s ∧ c * m / 25 * bandGrowth d (x s) ≤ r := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt s hx
  have him := imCLM.hasFDerivAt.comp_hasDerivAt s hx
  refine ⟨_, (((him.pow 2).const_sub 25).pow (d + 1)).mul
    ((hre.const_mul (2 * d : ℝ)).cos.const_sub 1), ?_⟩
  have h1 := abs_lt.1 hs.2
  have h2 := sq_le_mul_saddleProfile hs.2
  have h3 : |2 * d * (x s).re| < π := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using Real.pi_pos
    · have hd' : (0 : ℝ) < 2 * d := by positivity
      rw [abs_mul, abs_of_pos hd', ← lt_div_iff₀' hd']
      exact hs.1
  replace h3 := one_sub_cos_le h3 hcos
  have h4 := deriv_saddleProfile_nonneg (x s).im
  have h5 := hm (x s).im ⟨h1.1.le, h1.2.le⟩
  simp only [bandGrowth, add_tsub_cancel_right, Pi.pow_apply, comp_apply, reCLM_apply, imCLM_apply,
    Nat.cast_add, Nat.cast_one]
  have h6 := sub_nonneg.2 (Real.cos_le_one (2 * d * (x s).re))
  generalize (x s).re = δ at *
  generalize (x s).im = t at *
  generalize deriv saddleProfile t = p at *
  have h7 : t ^ 2 < 1 := by nlinarith
  have h8 : m * (25 - t ^ 2) / 25 * (1 - Real.cos (2 * d * δ)) ≤
      (d + 1) * (2 * (5 * (t * saddleProfile t) - t ^ 2)) * (1 - Real.cos (2 * d * δ)) +
        5 * p * (25 - t ^ 2) * (2 * d * δ * Real.sin (2 * d * δ)) := by
    calc m * (25 - t ^ 2) / 25 * (1 - Real.cos (2 * d * δ))
        ≤ (t ^ 2 + p) * (1 - Real.cos (2 * d * δ)) := by
          refine mul_le_mul_of_nonneg_right ?_ h6
          nlinarith [mul_nonneg hm0.le (sq_nonneg t)]
      _ = t ^ 2 * (1 - Real.cos (2 * d * δ)) + p * (1 - Real.cos (2 * d * δ)) := add_mul _ _ _
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ h6) (mul_le_mul ?_ h3 h6 ?_)
          · nlinarith [mul_nonneg (d.cast_nonneg (α := ℝ))
              (show 0 ≤ 5 * (t * saddleProfile t) - t ^ 2 by nlinarith [sq_nonneg t]), sq_nonneg t]
          · nlinarith
          · exact mul_nonneg (mul_nonneg (by norm_num) h4)
              (sub_nonneg.2 (h7.le.trans (by norm_num)))
  have h9 := mul_le_mul_of_nonneg_left h8
    (mul_nonneg hc.le (pow_nonneg (show 0 ≤ 25 - t ^ 2 from sub_nonneg.2
        (h7.le.trans (by norm_num))) d))
  linear_combination h9

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- The functions of the disc and of the bands are one function on the surface. -/
theorem BandedPlane.exists_growth (B : BandedPlane e Y) : ∃ V : Y → ℝ,
    (∀ ζ, normSq ζ < 5 → V (B.disc ζ) = discGrowth d ζ) ∧
      ∀ i, ∀ z ∈ band d, V (B.strip i z) = bandGrowth d z := by
  classical
  let V : Y → ℝ := fun y => if y ∈ B.disc '' {ζ | normSq ζ < 5} then
      discGrowth d (invFunOn B.disc {ζ | normSq ζ < 5} y)
    else if h : ∃ z ∈ band d, ∃ i, B.strip i z = y then bandGrowth d h.choose else 0
  have hV : ∀ ζ ∈ {ζ | normSq ζ < 5}, V (B.disc ζ) = discGrowth d ζ := fun ζ hζ => by
    rw [show V (B.disc ζ) = discGrowth d (invFunOn B.disc {ζ | normSq ζ < 5} (B.disc ζ)) from
      if_pos (mem_image_of_mem _ hζ), B.injOn_disc.leftInvOn_invFunOn hζ]
  refine ⟨V, hV, fun i z hz => ?_⟩
  by_cases h : B.strip i z ∈ B.disc '' {ζ | normSq ζ < 5}
  · obtain ⟨ζ, hζ, h1⟩ := h
    rw [← h1, hV ζ hζ, ← ((B.disc_eq_strip_iff ζ hζ i z hz).1 h1).2, discGrowth_gluePoint i hz]
  · have h1 : ∃ w ∈ band d, ∃ j, B.strip j w = B.strip i z := ⟨z, hz, i, rfl⟩
    obtain ⟨hw, j, hj⟩ := h1.choose_spec
    exact (if_neg h).trans ((dif_pos h1).trans
      (congrArg (bandGrowth d) (B.eq_of_strip_eq j i _ hw z hz hj).2))

variable [IsManifold (𝓡 2) ∞ Y] {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- A trajectory on a surface in the coordinates of a chart: the field that a one-form determines by
its exterior derivative has the coordinates `X`. -/
theorem exists_hasDerivAt_of_field {c : ℂ → Y} {z X : ℂ}
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c z) {κ r : ℝ} (hκ : 0 < κ)
    (ha : ∀ v : ℂ, lam (c z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v] = κ * (X.re * v.im - X.im * v.re))
    (hD : ∀ u v : ℂ, Manifold.extDeriv (𝓡 2) lam (c z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z u,
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z v] = κ * (u.re * v.im - u.im * v.re))
    {y : ℝ → Y} {s : ℝ} (hy : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) y s)
    (heq : ∀ w : TangentSpace (𝓡 2) (y s), Manifold.extDeriv (𝓡 2) lam (y s)
      ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) y s (1 : ℝ), w] = r * lam (y s) ![w]) (hz : c z = y s) :
    ∃ x : ℝ → ℂ, x s = z ∧ HasDerivAt x (r * X) s ∧ c ∘ x =ᶠ[𝓝 s] y := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) hc.localInverse (y s) :=
    hz ▸ hc.localInverse_mdifferentiableAt (by simp)
  have h2 : c ∘ hc.localInverse =ᶠ[𝓝 (y s)] id := hz ▸ hc.localInverse_eventuallyEq_right
  obtain ⟨x, rfl, hx, hxy⟩ : ∃ x : ℝ → ℂ, x s = z ∧ DifferentiableAt ℝ x s ∧ c ∘ x =ᶠ[𝓝 s] y :=
    ⟨hc.localInverse ∘ y, by
      rw [comp_apply, ← hz]
      exact hc.localInverse_left_inv hc.localInverse_mem_target,
      (h1.comp s hy).differentiableAt, hy.continuousAt.eventually h2⟩
  refine ⟨x, rfl, ?_, hxy⟩
  have h3 := mfderiv_comp_apply s (hc.contMDiffAt.mdifferentiableAt (by simp))
    hx.mdifferentiableAt (1 : ℝ)
  rw [hxy.mfderiv_eq, mfderiv_eq_fderiv] at h3
  have hpoint : ∀ {n : ℕ} (β : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin n]→L[ℝ] ℝ) {p q : Y}, p = q →
      ∀ w : Fin n → EuclideanSpace ℝ (Fin 2), β p w = β q w := by
    rintro n β p _ rfl w
    rfl
  have h4 : ∀ w : ℂ, κ * ((deriv x s).re * w.im - (deriv x s).im * w.re) =
      r * (κ * (X.re * w.im - X.im * w.re)) := fun w => by
    have h5 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) =>
      Manifold.extDeriv (𝓡 2) lam (y s) ![u, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c (x s) w]) h3
    exact (hD _ w).symm.trans ((hpoint _ hz _).trans (h5.symm.trans
      ((heq _).trans (congrArg (r * ·) ((hpoint lam hz _).symm.trans (ha w))))))
  refine hx.hasDerivAt.congr_deriv (Complex.ext ?_ ?_)
  · have := h4 I
    simp only [I_re, I_im] at this
    rw [re_ofReal_mul]
    exact mul_left_cancel₀ hκ.ne' (by linear_combination this)
  · have := h4 1
    simp only [one_re, one_im] at this
    rw [im_ofReal_mul]
    exact mul_left_cancel₀ hκ.ne' (by linear_combination -this)

/-- A trajectory of the Liouville field that stays in the compact part begins on the skeleton. -/
theorem BandedPlane.IsLiouville.mem_skeleton {B : BandedPlane e Y} (h : B.IsLiouville lam) {c : ℝ}
    (hc : 0 < c) {y : ℝ → Y} (hy : ∀ s, 0 ≤ s → 0 ≤ B.height (y s))
    (hd : ∀ s, 0 ≤ s → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) y s)
    (heq : ∀ s, 0 ≤ s → ∀ w : TangentSpace (𝓡 2) (y s),
      Manifold.extDeriv (𝓡 2) lam (y s) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) y s (1 : ℝ), w] =
        c * lam (y s) ![w]) : y 0 ∈ B.skeleton := by
  obtain ⟨V, hV₁, hV₂⟩ := B.exists_growth
  obtain ⟨m, hm0, hm⟩ := exists_le_deriv_saddleProfile
  have hm1 : m ≤ 1 := by
    have := hm 1 ⟨by norm_num, le_rfl⟩
    rwa [deriv_saddleProfile_of_le (by norm_num), one_pow, add_zero] at this
  have key : V (y 0) ≤ 0 := by
    refine nonpos_of_le_deriv (f := V ∘ y) (ε := c * m / 25) (M := 2 * 25 ^ (d + 1))
      (by positivity) (fun s hs => ?_) fun s hs => ?_
    · rcases B.exists_eq (y s) with ⟨ζ, hζ, h0⟩ | ⟨i, z, hz, h0⟩
      · rw [comp_apply, ← h0, hV₁ ζ hζ]
        exact (discGrowth_mem_Icc hζ).2
      · rw [comp_apply, ← h0, hV₂ i z hz, bandGrowth, mul_comm]
        have h1 := abs_lt.1 hz.2
        exact mul_le_mul
            (sub_le_comm.1 (le_trans (by norm_num) (Real.neg_one_le_cos (2 * d * z.re))))
          (pow_le_pow_left₀ (by nlinarith) (sub_le_self _ (sq_nonneg _)) _)
              (pow_nonneg (by nlinarith) _)
          zero_le_two
    rcases B.exists_eq_of_nonneg (hy s hs) with ⟨ζ, hζ, h0⟩ | ⟨i, z, hz, hcos, h0⟩
    · have h5 : normSq ζ < 5 := hζ.trans_le (by norm_num)
      obtain ⟨x, rfl, hx, hxy⟩ := exists_hasDerivAt_of_field (X := (1 / 2 : ℝ) * ζ)
        (B.isLocalDiffeomorphAt_disc ζ h5) two_pos (fun v => (h.apply_disc ζ hζ.le v).trans (by
          rw [re_ofReal_mul, im_ofReal_mul]; ring)) (h.extDeriv_disc hζ) (hd s hs) (heq s hs) h0
      obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_discGrowth d hc
        (hx.congr_deriv (by push_cast; ring)) hζ
      refine ⟨r, hr.congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [hxy, hx.continuousAt.preimage_mem_nhds
          ((isOpen_lt continuous_normSq continuous_const).mem_nhds h5)] with t ht ht'
        rw [comp_apply, ← ht, comp_apply, hV₁ _ ht']
      · refine le_trans ?_ hr'
        rw [comp_apply, ← h0, hV₁ _ h5]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (discGrowth_mem_Icc h5).1
    · obtain ⟨x, rfl, hx, hxy⟩ := exists_hasDerivAt_of_field
        (X := ⟨5 * deriv saddleProfile z.im * z.re, z.im - 5 * saddleProfile z.im⟩)
        (B.isLocalDiffeomorphAt_strip i z hz) one_pos
        (fun v => (h.apply_strip i z hz hcos v).trans (by ring))
        (fun u v => (h.extDeriv_strip i hz hcos u v).trans (one_mul _).symm) (hd s hs) (heq s hs) h0
      obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_bandGrowth hc hm0 hm
        (hx.congr_deriv (by apply Complex.ext <;> simp)) hz hcos
      refine ⟨r, hr.congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [hxy, hx.continuousAt.preimage_mem_nhds ((isOpen_band d).mem_nhds hz)]
          with t ht ht'
        rw [comp_apply, ← ht, comp_apply, hV₂ i _ ht']
      · rwa [comp_apply, ← h0, hV₂ i _ hz]
  rcases B.exists_eq (y 0) with ⟨ζ, hζ, h0⟩ | ⟨i, z, hz, h0⟩
  · rw [← h0, hV₁ ζ hζ] at key
    exact h0 ▸ Or.inl ⟨ζ, ⟨hζ, eq_zero_or_exists_of_discGrowth_nonpos hζ key⟩, rfl⟩
  · rw [← h0, hV₂ i z hz] at key
    have h1 := abs_lt.1 hz.2
    exact h0 ▸ Or.inr (mem_iUnion.2 ⟨i, z, ⟨hz, eq_zero_of_one_le_cos (Fin.pos i) hz.1
      (sub_nonpos.1 (nonpos_of_mul_nonpos_right key (pow_pos (by nlinarith) _)))⟩, rfl⟩)

end ContactClass
