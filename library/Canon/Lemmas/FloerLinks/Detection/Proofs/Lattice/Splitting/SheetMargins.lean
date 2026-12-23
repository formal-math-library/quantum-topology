/-
Margins of a placed sheet: far away and near the lines where it is straightened.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates
import Canon.Lemmas.FloerLinks.Detection.Sampling.Crossing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Margins of a placed sheet

Outside a bounded set a placed sheet stays away from the value one, in its imaginary part or by a
negative real part.  On a segment of a coarse edge along which the map depends near its zeros
on one coordinate alone, the zeros are covered by finitely many balls in which it follows that
coordinate at a positive rate, and off them it stays away from the value one.  These are the
margins that sampling needs.

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.exists_farMargin`: the margin at infinity.
* `FloerLinks.Lattice.exists_crossingCover`: the cover of the crossings with a segment.
-/

noncomputable section

open Set Metric Filter Topology Function Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ}

/-- Two numbers on the circle far from one have a margin. -/
theorem exists_margin_of_ne_one {z : ℂ} (h : ‖z‖ = 1) (h1 : z ≠ 1) :
    ∃ μ > 0, μ < |z.im| ∨ z.re < -μ := by
  rcases eq_or_ne z.im 0 with hi | hi
  · have hre : z.re = -1 := by
      have := Complex.abs_re_eq_norm.2 hi
      rw [h] at this
      rcases eq_or_eq_neg_of_abs_eq this with e | e
      · exact absurd (Complex.ext e hi) h1
      · exact e
    exact ⟨1 / 2, by norm_num, .inr (by rw [hre]; norm_num)⟩
  · exact ⟨|z.im| / 2, by positivity, .inl (by linarith [abs_pos.2 hi])⟩

variable {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- **The margin at infinity.**  Outside a bounded set a placed sheet keeps away from one. -/
theorem IsPlacedSheet.exists_farMargin (hN : 0 < N) (h : IsPlacedSheet N κ L c₀ P φ e g) :
    ∃ R μ, 0 < μ ∧ ∀ x : ℝ × ℝ × ℝ, latticeSpace N x ∈ openRegion N L.sheets c₀ → R < ‖x‖ →
      μ ≤ |(g (latticeSpace N x)).im| ∨ (g (latticeSpace N x)).re < 0 := by
  obtain ⟨r, γ, hγ, hfar⟩ := h.bounded
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  refine ⟨‖T‖ * max r 0, γ / 2, by positivity, fun x hx hR => ?_⟩
  have hlt : r < ‖latticeSpace N x‖ := lt_of_not_ge fun hle => hR.not_ge <|
    calc ‖x‖ = ‖T (latticeSpace N x)‖ := by rw [hT, latticeCoords_latticeSpace hN]
      _ ≤ ‖T‖ * ‖latticeSpace N x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * max r 0 := by gcongr; exact hle.trans (le_max_left _ _)
  refine or_iff_not_imp_right.2 fun hre => ?_
  -- on the circle the chord to one is at most twice the imaginary part if the real part is positive
  have hn := h.norm_eq_one _ hx
  have hsq : ∀ w : ℂ, w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have h₁ := hsq (g (latticeSpace N x) - 1)
  have h₂ := hsq (g (latticeSpace N x))
  rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h₁
  rw [hn] at h₂
  have h₃ : γ ^ 2 ≤ ‖g (latticeSpace N x) - 1‖ ^ 2 := by
    gcongr
    exact hfar _ hx hlt
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [sq_abs]
  nlinarith [not_lt.1 hre]

/-- The coordinates as those of space. -/
theorem coords_eq_pointCoord (x : ℝ × ℝ × ℝ) (p : Plane) :
    Sampling.coords x (Sampling.axisIndex p) = pointCoord p x := by
  cases p <;> rfl

/-- **The crossings with a segment.**  If near each zero on a segment along an axis the map
depends on that coordinate alone with a non-zero derivative, the zeros are covered by finitely
many sets in which the imaginary part follows the coordinate at a positive rate, and elsewhere on
the segment the map keeps away from one. -/
theorem exists_crossingCover {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hN : 0 < N) {r : Plane}
    {S : Set (ℝ × ℝ × ℝ)} (hS : IsCompact S) (hnorm : ∀ x ∈ S, ‖G (latticeSpace N x)‖ = 1)
    (hcross : ∀ x ∈ S, G (latticeSpace N x) = 1 →
      fderiv ℝ (fun z => (G z).im) (latticeSpace N x) (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
        ∃ U ∈ 𝓝 (latticeSpace N x), ∀ z ∈ U, G z = G (latticeSpace N x +
          (z (axisIndex r) - latticeSpace N x (axisIndex r)) •
            EuclideanSpace.single (axisIndex r) (1 : ℝ))) :
    ∃ (Z : Finset (ℝ × ℝ × ℝ)) (ρ k : ℝ × ℝ × ℝ → ℝ),
      (∀ z ∈ Z, 0 < ρ z ∧ 0 < k z ∧ ∀ x ∈ ball z (ρ z), ∀ y ∈ ball z (ρ z),
        (Sampling.coords x (Sampling.axisIndex r) = Sampling.coords y (Sampling.axisIndex r) →
          (G (latticeSpace N x)).im = (G (latticeSpace N y)).im) ∧
        k z * |Sampling.coords x (Sampling.axisIndex r) -
          Sampling.coords y (Sampling.axisIndex r)| ≤
          |(G (latticeSpace N x)).im - (G (latticeSpace N y)).im|) ∧
      ∃ μ > 0, ∀ x ∈ S, μ ≤ |(G (latticeSpace N x)).im| ∨ (G (latticeSpace N x)).re ≤ -μ ∨
        ∃ z ∈ Z, x ∈ ball z (ρ z / 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set u : Space := EuclideanSpace.single (axisIndex r) (1 : ℝ)
  have hloc : ∀ x ∈ S ∩ (fun x => G (latticeSpace N x)) ⁻¹' {1}, ∃ ρ > 0, ∃ k > 0,
      ∀ y ∈ ball x ρ, ∀ y' ∈ ball x ρ,
        (Sampling.coords y (Sampling.axisIndex r) = Sampling.coords y' (Sampling.axisIndex r) →
          (G (latticeSpace N y)).im = (G (latticeSpace N y')).im) ∧
        k * |Sampling.coords y (Sampling.axisIndex r) -
          Sampling.coords y' (Sampling.axisIndex r)| ≤
          |(G (latticeSpace N y)).im - (G (latticeSpace N y')).im| := by
    rintro x ⟨hxS, hx1⟩
    obtain ⟨hder, U, hU, hflat⟩ := hcross x hxS hx1
    set z₀ := latticeSpace N x
    set t₀ := z₀ (axisIndex r)
    let prof : ℝ → ℝ := fun t => (G (z₀ + (t - t₀) • u)).im
    have hprof : ∀ t, HasDerivAt prof (fderiv ℝ (fun z => (G z).im) (z₀ + (t - t₀) • u) u) t := by
      intro t
      have hline : HasDerivAt (fun t => z₀ + (t - t₀) • u) u t := by
        simpa using (((hasDerivAt_id' t).sub_const t₀).smul_const u).const_add z₀
      exact (((Complex.imCLM.contDiff.comp hG).differentiable (by simp)) _).hasFDerivAt
        |>.comp_hasDerivAt t hline
    have hdc : Continuous fun t => fderiv ℝ (fun z => (G z).im) (z₀ + (t - t₀) • u) u :=
      (((Complex.imCLM.contDiff.comp hG).continuous_fderiv (by simp)).comp
        (by fun_prop)).clm_apply continuous_const
    set d := fderiv ℝ (fun z => (G z).im) z₀ u with hddef
    have hd0 : 0 < |d| := abs_pos.2 hder
    obtain ⟨τ, hτ, hτd⟩ := Metric.continuousAt_iff.1 (hdc.continuousAt (x := t₀)) (|d| / 2)
      (by positivity)
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1
      (contDiff_latticeSpace.continuous.continuousAt.preimage_mem_nhds hU)
    refine ⟨min ρ (τ * N), by positivity, |d| / 2 / N, by positivity, fun y hy y' hy' => ?_⟩
    have hval : ∀ w ∈ ball x (min ρ (τ * N)), (G (latticeSpace N w)).im =
        prof (pointCoord r w / N) ∧ dist (pointCoord r w / N) t₀ < τ := fun w hw => by
      rw [mem_ball, lt_min_iff] at hw
      refine ⟨?_, ?_⟩
      · rw [hflat _ (hρU hw.1)]
        simp only [prof, latticeSpace_apply, z₀, t₀]
      · have ht₀ : t₀ = pointCoord r x / N := latticeSpace_apply x r
        rw [ht₀, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN', div_lt_iff₀ hN']
        refine lt_of_le_of_lt ?_ hw.2
        rw [dist_eq_norm]
        cases r <;> simp [pointCoord, Prod.norm_def]
    simp only [coords_eq_pointCoord]
    obtain ⟨e₁, d₁⟩ := hval y hy
    obtain ⟨e₂, d₂⟩ := hval y' hy'
    refine ⟨fun heq => by rw [e₁, e₂, heq], ?_⟩
    rw [e₁, e₂]
    set a := pointCoord r y / N with hadef
    set b := pointCoord r y' / N with hbdef
    have hlow : ∀ a b : ℝ, a < b → dist a t₀ < τ → dist b t₀ < τ →
        |d| / 2 * (b - a) ≤ |prof b - prof a| := by
      intro a b hab ha hb
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope prof _ hab
        (fun t _ => (hprof t).continuousAt.continuousWithinAt) fun t _ => hprof t
      have hcd : dist c t₀ < τ := by
        rw [Real.dist_eq, abs_lt] at ha hb ⊢
        constructor <;> linarith [hc.1, hc.2, ha.1, hb.2]
      have := hτd hcd
      rw [sub_self, zero_smul, add_zero, ← hddef, Real.dist_eq] at this
      rw [eq_div_iff (by linarith)] at hslope
      rw [← hslope, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < b - a)]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have := abs_sub_abs_le_abs_sub d (fderiv ℝ (fun z => (G z).im) (z₀ + (c - t₀) • u) u)
      rw [abs_sub_comm] at this
      linarith
    have hab : |d| / 2 / N * |pointCoord r y - pointCoord r y'| = |d| / 2 * |a - b| := by
      rw [hadef, hbdef, ← sub_div, abs_div, abs_of_pos hN']
      ring
    rw [hab]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · rw [abs_sub_comm (prof a), abs_of_neg (sub_neg.2 hlt), neg_sub]
      exact hlow a b hlt d₁ d₂
    · simp [heq]
    · rw [abs_of_pos (sub_pos.2 hgt)]
      exact hlow b a hgt d₂ d₁
  choose! ρ hρ k hk hball using hloc
  have hZ : IsCompact (S ∩ (fun x => G (latticeSpace N x)) ⁻¹' {1}) :=
    hS.inter_right (isClosed_singleton.preimage
      (hG.continuous.comp contDiff_latticeSpace.continuous))
  obtain ⟨Z, hZS, hcover⟩ := hZ.elim_nhds_subcover (fun x => ball x (ρ x / 2))
    fun x hx => ball_mem_nhds x (by linarith [hρ x hx])
  refine ⟨Z, ρ, k, fun z hz => ⟨hρ z (hZS z hz), hk z (hZS z hz), hball z (hZS z hz)⟩, ?_⟩
  have hrest : IsCompact (S \ ⋃ z ∈ Z, ball z (ρ z / 2)) :=
    hS.diff (isOpen_biUnion fun _ _ => isOpen_ball)
  rcases (S \ ⋃ z ∈ Z, ball z (ρ z / 2)).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have := sdiff_eq_empty.1 hempty hx
    simp only [mem_iUnion, exists_prop] at this
    exact .inr (.inr this)
  let F : ℝ × ℝ × ℝ → ℝ := fun x => max |(G (latticeSpace N x)).im| (-(G (latticeSpace N x)).re)
  obtain ⟨x₁, hx₁, hmin⟩ := hrest.exists_isMinOn hne
    (f := F) ((continuous_abs.comp (Complex.continuous_im.comp
      (hG.continuous.comp contDiff_latticeSpace.continuous))).max (Complex.continuous_re.comp
        (hG.continuous.comp contDiff_latticeSpace.continuous)).neg).continuousOn
  have hpos : 0 < F x₁ := by
    obtain ⟨μ, hμ, h⟩ := exists_margin_of_ne_one (hnorm x₁ hx₁.1)
      fun h1 => hx₁.2 (hcover ⟨hx₁.1, h1⟩)
    rcases h with h | h
    · exact (hμ.trans h).trans_le (le_max_left _ _)
    · exact (hμ.trans (by linarith)).trans_le (le_max_right _ _)
  refine ⟨F x₁, hpos, fun x hx => ?_⟩
  by_cases hc : x ∈ ⋃ z ∈ Z, ball z (ρ z / 2)
  · simp only [mem_iUnion, exists_prop] at hc
    exact .inr (.inr hc)
  · have hFx : F x₁ ≤ max |(G (latticeSpace N x)).im| (-(G (latticeSpace N x)).re) := hmin ⟨hx, hc⟩
    rcases le_max_iff.1 hFx with h | h
    · exact .inl h
    · exact .inr (.inl (by linarith))

end FloerLinks.Lattice

end
