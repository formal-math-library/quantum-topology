/-
The level function of the resolution of a straight pair, in the cover.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Staircase
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Tubes
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The level function of a straight pair

The product of the two maps of a straight pair is linear in the height on the collars, so it
extends over the tubes and beyond the wall and has a real turn on the whole cover.  Adding the two
collapses, faded out towards the cores and beyond the wall, gives a level function: its whole levels
in the exterior are the resolution, and along every line parallel to a strand or to the axis it
does not fall and rises where it is whole.

## Main definitions

* `FloerLinks.GrigsbyNi.LiftedExterior.IsLevelMap`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.exists_isLevelMap`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon.Sutured Manifold3.DoubleSum

/-- A power of a point of the unit circle in terms of its angle. -/
theorem div_norm_zpow {v : ℂ} (hv : v ≠ 0) (m : ℤ) :
    (v / (‖v‖ : ℂ)) ^ m = (Circle.exp (2 * π * (m * (v.arg / (2 * π)))) : ℂ) := by
  have h : v / (‖v‖ : ℂ) = Complex.exp (v.arg * Complex.I) := by
    rw [div_eq_iff (by simpa using hv), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  rw [h, ← Complex.exp_int_mul, Circle.coe_exp,
    show 2 * π * (m * (v.arg / (2 * π))) = m * v.arg by field_simp]
  push_cast
  ring_nf

/-- A continuous turn of a smooth map to the circle is smooth. -/
theorem contDiff_of_exp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : E → ℝ}
    {P : E → ℂ} (hΛ : Continuous Λ) (hP : ContDiff ℝ ∞ P)
    (h : ∀ x, (Circle.exp (2 * π * Λ x) : ℂ) = P x) : ContDiff ℝ ∞ Λ :=
  contDiff_iff_contDiffAt.2 fun x => by
    refine ((contDiffAt_const (c := Λ x)).add ((contDiff_nearTurn.comp (hP.mul
      (contDiff_const (c := (starRingEnd ℂ) (P x))))).contDiffAt (x := x))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (hΛ.sub continuous_const).abs continuous_const).mem_nhds
      (show |Λ x - Λ x| < 1 / 6 by norm_num)] with y hy
    have he : P y * (starRingEnd ℂ) (P x) = (Circle.exp (2 * π * (Λ y - Λ x)) : ℂ) := by
      rw [← h y, ← h x, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.exp_neg,
        ← Circle.exp_add]
      ring_nf
    have hre : 1 / 4 ≤ (Circle.exp (2 * π * (Λ y - Λ x)) : ℂ).re := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← cos_abs]
      have hb : |2 * π * (Λ y - Λ x)| ≤ π / 3 := by
        rw [abs_mul, abs_of_pos two_pi_pos]
        nlinarith [pi_pos, show |Λ y - Λ x| < 1 / 6 from hy]
      have h1 := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hb
      rw [cos_pi_div_three] at h1
      linarith
    show Λ y = Λ x + nearTurn (P y * (starRingEnd ℂ) (P x))
    rw [he, nearTurn_eq hre,
      signedTurn_exp (lt_trans (show |Λ y - Λ x| < 1 / 6 from hy) (by norm_num))]
    ring

/-- A smooth step in the norm, constant near the origin, is smooth. -/
theorem contDiff_norm_step {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ fun v : ℂ => smoothTransition ((‖v‖ - r) * s) := contDiff_iff_contDiffAt.2 fun v => by
  by_cases hv : v = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖v‖ < r by rw [hv, norm_zero]; exact hr)] with w hw
    exact smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [show ‖w‖ < r from hw]) hs.le)
  · exact smoothTransition.contDiff.contDiffAt.comp v
      (((contDiffAt_norm ℝ hv).sub contDiffAt_const).mul contDiffAt_const)

/-- Two real functions with the same points of the circle on a preconnected space differ by one
whole number. -/
theorem exists_int_eq_add {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] {a b : S → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (he : ∀ x, (Circle.exp (2 * π * a x) : ℂ) = Circle.exp (2 * π * b x)) :
    ∃ j : ℤ, ∀ x, a x = b x + j := by
  choose d hd using fun x => exp_two_pi_eq_iff.1 (Subtype.ext (he x))
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => hS.elim x⟩
  have hdc : Continuous d := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 <| by
    have : ((↑) : ℤ → ℝ) ∘ d = fun x => a x - b x := funext fun x => by simp [hd x]
    rw [this]
    exact ha.sub hb
  exact ⟨d x₀, fun x => by rw [hd x, PreconnectedSpace.constant ‹_› hdc (x := x) (y := x₀)]⟩

/-- The outside of a disc times the line is connected. -/
theorem isPreconnected_norm_ge_prod_univ {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected ({z : ℂ | r ≤ ‖z‖} ×ˢ (univ : Set ℝ)) := by
  refine IsPreconnected.prod ?_ isPreconnected_univ
  have himg : {z : ℂ | r ≤ ‖z‖} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ici r ×ˢ univ) := by
    ext z
    refine ⟨fun hz => ⟨(‖z‖, z.arg), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩, ?_⟩
    rintro ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
    show r ≤ ‖_‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hr.trans ha)]
    exact ha
  rw [himg]
  exact (isPreconnected_Ici.prod isPreconnected_univ).image _
    ((Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {φ ψ : N → ℂ} {k : ℕ} {ε : ℤ} {w : ℝ}

/-- A real function on the cover whose whole levels in the exterior are the resolution, that
gains `2 k` in one turn, does not fall along the lines parallel to the strands and to the axis,
rises where it is whole and is linear on the cores and far from the axis. -/
structure IsLevelMap (φ ψ : N → ℂ) (k : ℕ) (w : ℝ) (G : ℂ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ G
  add_one : ∀ p : ℂ × ℝ, G (p.1, p.2 + 1) = G p + 2 * k
  exp_eq : ∀ p ∈ X.liftedSide,
    (Circle.exp (2 * π * G p) : ℂ) = resolved w φ ψ (X.proj p)
  tube_nonneg : ∀ i (s : ℝ) (v : ℂ), ‖v‖ ≤ 1 → 0 ≤ deriv (fun x => G (X.tube i (x, v))) s
  tube_pos : ∀ i (s : ℝ) (v : ℂ) (m : ℤ), ‖v‖ ≤ 1 → G (X.tube i (s, v)) = m →
    0 < deriv (fun x => G (X.tube i (x, v))) s
  core : ∀ i, ∃ c : ℝ, ∀ s : ℝ, G (X.tube i (s, 0)) = 2 * k * s + c
  wall_nonneg : ∀ (z : ℂ) (t : ℝ), X.radius ≤ ‖z‖ → 0 ≤ deriv (fun x => G (z, x)) t
  wall_pos : ∀ (z : ℂ) (t : ℝ) (m : ℤ), X.radius ≤ ‖z‖ → G (z, t) = m →
    0 < deriv (fun x => G (z, x)) t
  outer : ∃ r < (1 : ℝ), ∃ c : ℝ, X.radius < r ∧
    ∀ (z : ℂ) (t : ℝ), r ≤ ‖z‖ → G (z, t) = 2 * k * t + c

/-- Along a line on which the two maps turn linearly, a sum of a linear function and the faded
collapses does not fall, and rises where it is whole. -/
theorem deriv_faded {w μ c a b : ℝ} {k : ℕ} (hw : IsWindow w) (hk : 0 < k) (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hcab : ∃ j : ℤ, c = a + b + j) {f : ℝ → ℝ}
    (hf : ∀ x, f x = 2 * k * x + c + 1 / 2 +
      μ * (stair w (k * x + a) - (k * x + a) + (stair w (k * x + b) - (k * x + b)))) (s : ℝ) :
    0 ≤ deriv f s ∧ ∀ m : ℤ, f s = m → 0 < deriv f s := by
  obtain ⟨j, rfl⟩ := hcab
  have hd : ∀ u : ℝ, HasDerivAt (fun x => stair w (k * x + u) - (k * x + u))
      (deriv (stair w) (k * s + u) * k - k) s := fun u => by
    have hl : HasDerivAt (fun x : ℝ => k * x + u) k s := by
      simpa using ((hasDerivAt_id s).const_mul (k : ℝ)).add_const u
    exact ((((contDiff_stair w).differentiable (by simp)) _).hasDerivAt.comp s hl).sub hl
  have hD : HasDerivAt f (2 * k + μ * (deriv (stair w) (k * s + a) * k - k +
      (deriv (stair w) (k * s + b) * k - k))) s := by
    have h0 : HasDerivAt (fun x : ℝ => 2 * k * x + (a + b + j) + 1 / 2) (2 * k) s := by
      simpa using (((hasDerivAt_id s).const_mul (2 * k : ℝ)).add_const (a + b + j)).add_const (1 / 2)
    exact (h0.add (((hd a).add (hd b)).const_mul μ)).congr_of_eventuallyEq
      (Eventually.of_forall hf)
  have hA := deriv_stair_nonneg hw (k * s + a)
  have hB := deriv_stair_nonneg hw (k * s + b)
  rw [hD.deriv]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have heq : 2 * (k : ℝ) + μ * (deriv (stair w) (k * s + a) * k - k +
      (deriv (stair w) (k * s + b) * k - k)) = 2 * k * (1 - μ) +
      μ * k * (deriv (stair w) (k * s + a) + deriv (stair w) (k * s + b)) := by ring
  rw [heq]
  refine ⟨add_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hμ.2))
    (mul_nonneg (mul_nonneg hμ.1 hk'.le) (add_nonneg hA hB)), fun m hm => ?_⟩
  rcases hμ.2.lt_or_eq with h1 | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sub_pos.2 h1))
      (mul_nonneg (mul_nonneg hμ.1 hk'.le) (add_nonneg hA hB))
  -- at a whole value one of the staircases is not whole
  have hne : (∀ i : ℤ, stair w (k * s + a) ≠ i) ∨ ∀ i : ℤ, stair w (k * s + b) ≠ i := by
    by_contra! h
    obtain ⟨⟨i, hi⟩, i', hi'⟩ := h
    rw [hf, hi, hi'] at hm
    have h2 : ((2 * (m - j - i - i') : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_inj.1 h2
    omega
  have hpos : 0 < deriv (stair w) (k * s + a) + deriv (stair w) (k * s + b) := by
    rcases hne with h | h <;> obtain ⟨i, hi⟩ := exists_window_of_ne_int hw h <;>
      linarith [deriv_stair_pos hw hi]
  simp only [sub_self, mul_zero, zero_add, one_mul]
  positivity

variable {X}

/-- The constants of a straight pair on common collars. -/
theorem IsStraightPair.exists_collars (h : X.IsStraightPair φ ψ k ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ δ < X.radius ∧ X.radius + δ < 1 ∧
      ∃ α β : Fin n → ℝ, ∃ α₀ β₀ : ℝ,
        (∀ i (s : ℝ) (v : ℂ), |‖v‖ - 1| < δ →
          φ (X.proj (X.tube i (s, v))) = (Circle.exp (2 * π * (k * s + α i)) : ℂ) *
            (v / (‖v‖ : ℂ)) ^ ε ∧
          ψ (X.proj (X.tube i (s, v))) = (Circle.exp (2 * π * (k * s + β i)) : ℂ) *
            (v / (‖v‖ : ℂ)) ^ (-ε)) ∧
        ∀ (z : ℂ) (t : ℝ), |‖z‖ - X.radius| < δ →
          φ (X.proj (z, t)) = (Circle.exp (2 * π * (k * t + α₀)) : ℂ) *
            (z / (‖z‖ : ℂ)) ^ (ε * n) ∧
          ψ (X.proj (z, t)) = (Circle.exp (2 * π * (k * t + β₀)) : ℂ) *
            (z / (‖z‖ : ℂ)) ^ (-(ε * n)) := by
  obtain ⟨δ₁, hδ₁, hφt⟩ := h.left.exists_tube
  obtain ⟨δ₂, hδ₂, hψt⟩ := h.right.exists_tube
  obtain ⟨δ₃, hδ₃, α₀, hφw⟩ := h.left.exists_wall
  obtain ⟨δ₄, hδ₄, β₀, hψw⟩ := h.right.exists_wall
  choose α hα using hφt
  choose β hβ using hψt
  obtain ⟨δ, hδ, hlt⟩ := exists_between (show (0 : ℝ) <
      min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min (1 / 2) (min X.radius (1 - X.radius))) by
    simp only [lt_min_iff]
    exact ⟨⟨⟨hδ₁, hδ₂⟩, hδ₃, hδ₄⟩, by norm_num, X.radius_pos, sub_pos.2 X.radius_lt_one⟩)
  simp only [lt_min_iff] at hlt
  refine ⟨δ, hδ, hlt.2.1, hlt.2.2.1, by linarith [hlt.2.2.2], α, β, α₀, β₀,
    fun i s v hv => ⟨hα i s v (hv.trans hlt.1.1.1), hβ i s v (hv.trans hlt.1.1.2)⟩,
    fun z t hz => ⟨hφw z t (hz.trans hlt.1.2.1), ?_⟩⟩
  rw [hψw z t (hz.trans hlt.1.2.2), neg_mul]

/-- **The level function.** For every window the resolution of a straight pair has one. -/
theorem IsStraightPair.exists_isLevelMap (h : X.IsStraightPair φ ψ k ε) (hw : IsWindow w) :
    ∃ G, X.IsLevelMap φ ψ k w G := by
  obtain ⟨δ, hδ, hδ2, hδr, hδ1, α, β, α₀, β₀, htube, hwall⟩ := h.exists_collars
  have hφ := h.isCrossing.left
  have hψ := h.isCrossing.right
  set π' := X.proj
  have hπc : ∀ {g : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g →
      ∀ p ∈ X.domain, ContDiffAt ℝ ∞ (fun p => g (π' p)) p := fun hg p hp =>
    contMDiffAt_iff_contDiffAt.1 ((hg (π' p)).comp p
      (X.contMDiffOn_proj.contMDiffAt (X.isOpen_domain.mem_nhds hp)))
  set prodMap : ℂ × ℝ → ℂ := fun p => φ (π' p) * ψ (π' p)
  have hprod : ∀ p ∈ X.domain, ContDiffAt ℝ ∞ prodMap p := fun p hp =>
    (hπc hφ.contMDiff p hp).mul (hπc hψ.contMDiff p hp)
  set lin : ℝ → ℝ → ℂ := fun c x => (Circle.exp (2 * π * (2 * k * x + c)) : ℂ)
  have hlin : ∀ c, ContDiff ℝ ∞ (lin c) := fun c => by
    simp only [lin, Circle.coe_exp]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const))).mul
      contDiff_const)
  have hsum : ∀ {u : ℂ} {x a b : ℝ} {m : ℤ}, u ≠ 0 →
      ((Circle.exp (2 * π * (k * x + a)) : ℂ) * (u / (‖u‖ : ℂ)) ^ m) *
        ((Circle.exp (2 * π * (k * x + b)) : ℂ) * (u / (‖u‖ : ℂ)) ^ (-m)) = lin (a + b) x := by
    intro u x a b m hu
    have hu' : u / (‖u‖ : ℂ) ≠ 0 := div_ne_zero hu (by simpa using hu)
    rw [mul_mul_mul_comm, ← zpow_add₀ hu', add_neg_cancel, zpow_zero, mul_one, ← Circle.coe_mul,
      ← Circle.exp_add]
    simp only [lin]
    ring_nf
  have htubeP : ∀ i (s : ℝ) (v : ℂ), |‖v‖ - 1| < δ →
      prodMap (X.tube i (s, v)) = lin (α i + β i) s := fun i s v hv => by
    obtain ⟨h1, h2⟩ := htube i s v hv
    simp only [prodMap, h1, h2, π']
    exact hsum fun e => by rw [e, norm_zero] at hv; norm_num at hv; linarith
  have hwallP : ∀ (z : ℂ) (t : ℝ), |‖z‖ - X.radius| < δ →
      prodMap (z, t) = lin (α₀ + β₀) t := fun z t hz => by
    obtain ⟨h1, h2⟩ := hwall z t hz
    simp only [prodMap, h1, h2, π']
    exact hsum fun e => by
      rw [e, norm_zero, zero_sub, abs_neg, abs_of_pos X.radius_pos] at hz; linarith
  -- the product, linear in the tubes and beyond the wall
  classical
  set g : Fin n → ℝ × ℂ → ℂ := fun i q =>
    if ‖q.2‖ < 1 then lin (α i + β i) q.1 else prodMap (X.tube i q)
  set f : ℂ × ℝ → ℂ := fun p => if ‖p.1‖ ≤ X.radius then prodMap p else lin (α₀ + β₀) p.2
  set P := X.glue g f
  have hg : ∀ i (q : ℝ × ℂ), ‖q.2‖ < 2 → ContDiffAt ℝ ∞ (g i) q := fun i q hq2 => by
    by_cases hq : ‖q.2‖ < 1
    · refine ((hlin (α i + β i)).comp contDiff_fst).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hq] with p hp
      exact if_pos hp
    · refine ((hprod _ (X.tube_mem_domain i hq2 fun e => hq (by rw [e, norm_zero]; exact one_pos))).comp
        q (X.contDiff_tube i).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
        (show 1 - δ < ‖q.2‖ by linarith)] with p hp
      simp only [g]
      split_ifs with hp1
      · exact (htubeP i p.1 p.2 (abs_lt.2 ⟨by linarith [show 1 - δ < ‖p.2‖ from hp], by linarith⟩)).symm
      · rfl
  have hf : ∀ p, p ∉ X.tubes 1 → ContDiffAt ℝ ∞ f p := fun p hpt => by
    by_cases hp : ‖p.1‖ < X.radius + δ
    · refine (hprod p ⟨hp.trans hδ1, fun i t he => hpt (mem_iUnion.2
        ⟨i, (t, 0), by simp, he⟩)⟩).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp] with q hq
      simp only [f]
      split_ifs with hq1
      · rfl
      · exact (hwallP q.1 q.2 (abs_lt.2 ⟨by linarith,
          by linarith [show ‖q.1‖ < X.radius + δ from hq]⟩)).symm
    · refine ((hlin (α₀ + β₀)).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (show X.radius < ‖p.1‖ by linarith)] with q hq
      exact if_neg (not_le.2 hq)
  have hfg : ∀ i (q : ℝ × ℂ), 1 < ‖q.2‖ → ‖q.2‖ < 2 → g i q = f (X.tube i q) := fun i q h1 h2 => by
    simp only [g, f, if_neg (not_lt.2 h1.le), if_pos (X.norm_tube_lt i q h2).le]
  have hPs : ContDiff ℝ ∞ P :=
    X.contDiff_glue one_lt_two (fun i q hq => (hg i q hq).contDiffWithinAt) hf hfg
  have hPn : ∀ p, ‖P p‖ = 1 := by
    have h1 : ∀ p, ‖prodMap p‖ = 1 := fun p => by
      simp only [prodMap, norm_mul, hφ.norm_eq_one, hψ.norm_eq_one, mul_one]
    have h2 : ∀ c x, ‖lin c x‖ = 1 := fun c x => Circle.norm_coe _
    intro p
    show ‖X.glue g f p‖ = 1
    by_cases hp : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ X.tube i q = p
    · obtain ⟨i, q, hq, rfl⟩ := hp
      rw [X.glue_tube g f i hq]
      simp only [g]
      split_ifs <;> simp [h1, h2]
    · push Not at hp
      rw [X.glue_eq g f fun i q hq he => absurd he (hp i q hq)]
      simp only [f]
      split_ifs <;> simp [h1, h2]
  -- its turn on the whole cover
  set Pc : C(ℂ × ℝ, Circle) := ⟨fun p => ⟨P p, mem_sphere_zero_iff_norm.2 (hPn p)⟩,
    hPs.continuous.subtype_mk _⟩
  have : SimplyConnectedSpace (ℂ × ℝ) := inferInstance
  have : LocallyPathConnectedSpace (ℂ × ℝ) := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts Pc
    (0 : ℂ × ℝ) ((Pc 0 : ℂ).arg) (Circle.exp_arg _)
  set Λ : ℂ × ℝ → ℝ := fun p => L p / (2 * π)
  have hexp : ∀ p, (Circle.exp (2 * π * Λ p) : ℂ) = P p := fun p => by
    have h1 : Circle.exp (L p) = Pc p := congrFun hL p
    simp only [Λ]
    rw [mul_div_cancel₀ _ two_pi_pos.ne', h1]
    rfl
  have hΛ : ContDiff ℝ ∞ Λ := contDiff_of_exp_eq (L.continuous.div_const _) hPs hexp
  -- on the tubes and beyond the wall the turn is linear
  have hΛtube : ∀ i, ∃ c : ℝ, (∃ j : ℤ, c = α i + β i + j) ∧
      ∀ (s : ℝ) (v : ℂ), ‖v‖ < 1 + δ → Λ (X.tube i (s, v)) = 2 * k * s + c := fun i => by
    have : PreconnectedSpace (ball (0 : ℂ) (1 + δ)) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
    obtain ⟨j, hj⟩ := exists_int_eq_add (S := ℝ × ball (0 : ℂ) (1 + δ))
      (a := fun q => Λ (X.tube i (q.1, q.2))) (b := fun q => 2 * k * q.1 + (α i + β i))
      (hΛ.continuous.comp ((X.contDiff_tube i).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
      ((continuous_const.mul continuous_fst).add continuous_const) fun ⟨s, v, hv⟩ => by
        rw [hexp]
        show P (X.tube i (s, v)) = lin (α i + β i) s
        rw [mem_ball_zero_iff] at hv
        simp only [P]
        rw [X.glue_tube g f i (q := (s, v)) (by show ‖v‖ < 2; linarith)]
        simp only [g]
        split_ifs with h1
        · rfl
        · exact htubeP i s v (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact ⟨α i + β i + j, ⟨j, rfl⟩, fun s v hv => by
      rw [hj (s, ⟨v, mem_ball_zero_iff.2 hv⟩)]; ring⟩
  have hPside : ∀ p ∈ X.liftedSide, P p = prodMap p := by
    rintro p ⟨hp, hp'⟩
    by_cases ht : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ X.tube i q = p
    · obtain ⟨i, q, hq, rfl⟩ := ht
      simp only [P]
      rw [X.glue_tube g f i hq]
      exact if_neg fun h1 => hp' i q h1 rfl
    · push Not at ht
      simp only [P]
      rw [X.glue_eq g f fun i q hq he => absurd he (ht i q hq)]
      exact if_pos hp
  have houtP : ∀ (z : ℂ) (t : ℝ), X.radius ≤ ‖z‖ → P (z, t) = lin (α₀ + β₀) t := fun z t hz => by
    simp only [P]
    rw [X.glue_eq g f fun i q hq he => absurd
      (show ‖(X.tube i q).1‖ = ‖z‖ by rw [he]) (lt_of_lt_of_le (X.norm_tube_lt i q hq) hz).ne]
    simp only [f]
    split_ifs with h1
    · exact hwallP z t (by rw [le_antisymm h1 hz, sub_self, abs_zero]; exact hδ)
    · rfl
  have hW := isPreconnected_norm_ge_prod_univ X.radius_pos.le
  have hWs := isPreconnected_iff_preconnectedSpace.1 hW
  obtain ⟨j₀, hj₀⟩ := exists_int_eq_add (S := ↥({z : ℂ | X.radius ≤ ‖z‖} ×ˢ (univ : Set ℝ)))
    (hΛ.continuous.comp continuous_subtype_val)
    (((continuous_const (y := (2 * k : ℝ))).mul (continuous_snd.comp continuous_subtype_val)).add
      (continuous_const (y := α₀ + β₀))) fun q => (hexp q.1).trans (houtP _ _ q.2.1)
  have hΛwall : ∀ (z : ℂ) (t : ℝ), X.radius ≤ ‖z‖ → Λ (z, t) = 2 * k * t + (α₀ + β₀ + j₀) :=
    fun z t hz => by
      have h1 : Λ (z, t) = 2 * k * t + (α₀ + β₀) + j₀ := hj₀ ⟨(z, t), hz, trivial⟩
      rw [h1]; ring
  -- one turn of the cover
  have hπ1 : ∀ p : ℂ × ℝ, π' (p.1, p.2 + 1) = π' p := X.proj_add_one
  have hlin1 : ∀ c x, lin c (x + 1) = lin c x := fun c x => by
    simp only [lin]
    exact congrArg Subtype.val (exp_two_pi_eq_iff.2 ⟨2 * k, by push_cast; ring⟩)
  have hP1 : ∀ p : ℂ × ℝ, P (p.1, p.2 + 1) = P p := by
    refine fun p => X.glue_add_one g f id (fun i s v hv => ?_) (fun p => ?_) p
    · have hp1 : prodMap (X.tube i (s + 1, v)) = prodMap (X.tube (X.next i) (s, v)) := by
        simp only [prodMap, X.tube_add_one, hπ1]
      simp only [id, g]
      split_ifs with h1
      · rw [hlin1]
        -- the constants of consecutive strands differ by a whole number
        have hc : |‖(1 : ℂ)‖ - 1| < δ := by simpa using hδ
        have e1 := htubeP i (s + 1) 1 hc
        have e2 := htubeP (X.next i) s 1 hc
        rw [hlin1] at e1
        rw [← e1, ← e2]
        simp only [prodMap, X.tube_add_one, hπ1]
      · exact hp1
    · simp only [id, f, prodMap, hπ1, hlin1]
  obtain ⟨j₁, hj₁⟩ := exists_int_eq_add (a := fun p : ℂ × ℝ => Λ (p.1, p.2 + 1)) (b := Λ)
    (hΛ.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))) hΛ.continuous
    fun p => by rw [hexp, hexp, hP1]
  have hΛ1 : ∀ p : ℂ × ℝ, Λ (p.1, p.2 + 1) = Λ p + 2 * k := fun p => by
    have hn : X.radius ≤ ‖(1 : ℂ)‖ := by simpa using X.radius_lt_one.le
    have h1 := hj₁ (1, 0)
    rw [hΛwall 1 (0 + 1) hn, hΛwall 1 0 hn] at h1
    rw [hj₁ p]
    linarith
  -- the fading of the collapses
  set s₁ : ℂ → ℝ := fun v => smoothTransition ((‖v‖ - (1 - δ)) * (2 / δ))
  set s₂ : ℂ → ℝ := fun v => smoothTransition ((‖v‖ - (X.radius + δ / 2)) * (2 / δ))
  set μ := X.glue (fun _ q => s₁ q.2) fun p => 1 - s₂ p.1
  have hs₁ : ∀ {v : ℂ}, 1 ≤ ‖v‖ → s₁ v = 1 := fun {v} hv => smoothTransition.one_of_one_le (by
    rw [mul_div_assoc', le_div_iff₀ hδ]; linarith)
  have hs₁0 : ∀ {v : ℂ}, ‖v‖ ≤ 1 - δ → s₁ v = 0 := fun {v} hv => smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hs₂ : ∀ {v : ℂ}, ‖v‖ ≤ X.radius + δ / 2 → s₂ v = 0 := fun {v} hv =>
    smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hs₂1 : ∀ {v : ℂ}, X.radius + δ ≤ ‖v‖ → s₂ v = 1 := fun {v} hv =>
    smoothTransition.one_of_one_le (by rw [mul_div_assoc', le_div_iff₀ hδ]; linarith)
  have hμ : ContDiff ℝ ∞ μ := X.contDiff_glue one_lt_two
    (fun i => ((contDiff_norm_step (r := 1 - δ) (by linarith) (by positivity)).comp
      contDiff_snd).contDiffOn)
    (fun p _ => ((contDiff_const.sub ((contDiff_norm_step (r := X.radius + δ / 2)
      (by linarith [X.radius_pos]) (by positivity)).comp contDiff_fst))).contDiffAt)
    fun i q h1 h2 => by
      show s₁ q.2 = 1 - s₂ _
      rw [hs₁ h1.le, hs₂ (by linarith [X.norm_tube_lt i q h2]), sub_zero]
  have hμtube : ∀ i (s : ℝ) (v : ℂ), ‖v‖ ≤ 1 → μ (X.tube i (s, v)) = s₁ v := fun i s v hv =>
    X.glue_tube _ _ i (q := (s, v)) (by show ‖v‖ < 2; linarith)
  have hμwall : ∀ (z : ℂ) (t : ℝ), X.radius ≤ ‖z‖ → μ (z, t) = 1 - s₂ z := fun z t hz =>
    X.glue_eq _ _ fun i q hq he => absurd (show ‖(X.tube i q).1‖ = ‖z‖ by rw [he])
      (lt_of_lt_of_le (X.norm_tube_lt i q hq) hz).ne
  have hμside : ∀ p ∈ X.liftedSide, μ p = 1 := by
    rintro p ⟨hp, hp'⟩
    by_cases ht : ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ X.tube i q = p
    · obtain ⟨i, q, hq, rfl⟩ := ht
      simp only [μ]
      rw [X.glue_tube _ _ i hq]
      exact hs₁ (not_lt.1 fun h1 => hp' i q h1 rfl)
    · push Not at ht
      simp only [μ]
      rw [X.glue_eq _ _ fun i q hq he => absurd he (ht i q hq), hs₂ (by linarith), sub_zero]
  have hμ1 : ∀ p : ℂ × ℝ, μ (p.1, p.2 + 1) = μ p :=
    X.glue_add_one _ _ id (fun i s v _ => rfl) fun p => rfl
  set C : ℂ × ℝ → ℝ := fun p => collapse w (φ (π' p)) + collapse w (ψ (π' p))
  have hC : ∀ p ∈ X.domain, ContDiffAt ℝ ∞ C p := fun p hp =>
    ((contDiff_collapse w).contDiffAt.comp p (hπc hφ.contMDiff p hp)).add
      ((contDiff_collapse w).contDiffAt.comp p (hπc hψ.contMDiff p hp))
  -- the collapses are faded out where the covering map has no meaning
  have hμC : ContDiff ℝ ∞ fun p => μ p * C p := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ X.domain
    · exact hμ.contDiffAt.mul (hC p hp)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    by_cases hp1 : ‖p.1‖ < 1
    · obtain ⟨i, t, hit⟩ : ∃ i t, X.tube i (t, 0) = p := by
        by_contra! hno
        exact hp ⟨hp1, hno⟩
      obtain ⟨L, hL⟩ := X.exists_hasStrictFDerivAt_tube i (q := (t, 0)) (by simp)
      rw [← hit, ← hL.map_nhds_eq_of_equiv, eventuallyEq_iff_exists_mem]
      refine ⟨X.tube i '' {q | ‖q.2‖ < 1 - δ}, image_mem_map ((isOpen_lt continuous_snd.norm
        continuous_const).mem_nhds (show ‖((t, 0) : ℝ × ℂ).2‖ < 1 - δ by simp; linarith)), ?_⟩
      rintro _ ⟨⟨s, v⟩, hv, rfl⟩
      have hv' : ‖v‖ < 1 - δ := hv
      show μ _ * C _ = 0
      rw [hμtube i s v (by linarith), hs₁0 hv'.le, zero_mul]
    · filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (show X.radius + δ < ‖p.1‖ by linarith [not_lt.1 hp1])] with q hq
      have hq' : X.radius + δ < ‖q.1‖ := hq
      rw [show μ q = 1 - s₂ q.1 from hμwall q.1 q.2 (by linarith), hs₂1 hq'.le, sub_self, zero_mul]
  have hline : ∀ i (v : ℂ), ‖v‖ ≤ 1 → ∀ s : ℝ,
      0 ≤ deriv (fun x => Λ (X.tube i (x, v)) + 1 / 2 + μ (X.tube i (x, v)) * C (X.tube i (x, v))) s ∧
      ∀ m : ℤ, Λ (X.tube i (s, v)) + 1 / 2 + μ (X.tube i (s, v)) * C (X.tube i (s, v)) = m →
        0 < deriv (fun x => Λ (X.tube i (x, v)) + 1 / 2 +
          μ (X.tube i (x, v)) * C (X.tube i (x, v))) s := fun i v hv s => by
    obtain ⟨c, ⟨j, hj⟩, hc⟩ := hΛtube i
    refine deriv_faded hw h.pos (μ := s₁ v) (c := c) (a := α i + ε * (v.arg / (2 * π)))
      (b := β i + ((-ε : ℤ) : ℝ) * (v.arg / (2 * π))) ⟨smoothTransition.nonneg _,
      smoothTransition.le_one _⟩ ⟨j, by rw [hj]; push_cast; ring⟩
      (f := fun x => Λ (X.tube i (x, v)) + 1 / 2 + μ (X.tube i (x, v)) * C (X.tube i (x, v)))
      (fun x => ?_) s
    show _ + _ + _ * _ = _
    rw [hc x v (by linarith), hμtube i x v hv]
    rcases le_or_gt ‖v‖ (1 - δ) with h1 | h1
    · rw [hs₁0 h1, zero_mul, zero_mul]
    have hv0 : v ≠ 0 := fun e => by rw [e, norm_zero] at h1; linarith
    obtain ⟨e1, e2⟩ := htube i x v (abs_lt.2 ⟨by linarith, by linarith⟩)
    simp only [C, π', e1, e2, div_norm_zpow hv0, ← Circle.coe_mul, ← Circle.exp_add, ← mul_add,
      stair]
    ring_nf
  have hwline : ∀ (z : ℂ), X.radius ≤ ‖z‖ → ∀ t : ℝ,
      0 ≤ deriv (fun x => Λ (z, x) + 1 / 2 + μ (z, x) * C (z, x)) t ∧
      ∀ m : ℤ, Λ (z, t) + 1 / 2 + μ (z, t) * C (z, t) = m →
        0 < deriv (fun x => Λ (z, x) + 1 / 2 + μ (z, x) * C (z, x)) t := fun z hz t => by
    refine deriv_faded hw h.pos (μ := 1 - s₂ z) (c := α₀ + β₀ + j₀)
      (a := α₀ + ((ε * n : ℤ) : ℝ) * (z.arg / (2 * π)))
      (b := β₀ + ((-(ε * n) : ℤ) : ℝ) * (z.arg / (2 * π)))
      ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩
      ⟨j₀, by push_cast; ring⟩
      (f := fun x => Λ (z, x) + 1 / 2 + μ (z, x) * C (z, x)) (fun x => ?_) t
    show _ + _ + _ * _ = _
    rw [hΛwall z x hz, hμwall z x hz]
    rcases le_or_gt (X.radius + δ) ‖z‖ with h1 | h1
    · rw [hs₂1 h1, sub_self, zero_mul, zero_mul]
    have hz0 : z ≠ 0 := fun e => by rw [e, norm_zero] at hz; linarith [X.radius_pos]
    obtain ⟨e1, e2⟩ := hwall z x (abs_lt.2 ⟨by linarith, by linarith⟩)
    simp only [C, π', e1, e2, div_norm_zpow hz0, ← Circle.coe_mul, ← Circle.exp_add, ← mul_add,
      stair]
    ring_nf
  refine ⟨fun p => Λ p + 1 / 2 + μ p * C p, (hΛ.add contDiff_const).add hμC,
    fun p => ?_, fun p hp => ?_, ?_, ?_, fun i => ?_, ?_, ?_,
    ⟨X.radius + δ, hδ1, α₀ + β₀ + j₀ + 1 / 2, by linarith, fun z t hz => ?_⟩⟩
  · simp only [hΛ1, hμ1, C, hπ1]; ring
  · show (Circle.exp (2 * π * (Λ p + 1 / 2 + μ p * C p)) : ℂ) = _
    rw [hμside p hp, one_mul, show Λ p + 1 / 2 + C p = Λ p + (C p + 1 / 2) by ring, mul_add,
      Circle.exp_add, Circle.coe_mul, hexp, hPside p hp]
    rfl
  · exact fun i s v hv => (hline i v hv s).1
  · exact fun i s v m hv hm => (hline i v hv s).2 m hm
  · obtain ⟨c, -, hc⟩ := hΛtube i
    refine ⟨c + 1 / 2, fun s => ?_⟩
    show Λ _ + 1 / 2 + μ _ * C _ = _
    rw [hc s 0 (by rw [norm_zero]; linarith), hμtube i s 0 (by simp), hs₁0 (by rw [norm_zero]; linarith)]
    ring
  · exact fun z t hz => (hwline z hz t).1
  · exact fun z t m hz hm => (hwline z hz t).2 m hm
  · show Λ _ + 1 / 2 + μ _ * C _ = _
    rw [hΛwall z t (by linarith), hμwall z t (by linarith), hs₂1 hz]
    ring

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
