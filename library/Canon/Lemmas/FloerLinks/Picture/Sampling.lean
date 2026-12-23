/-
Closed curves approximated by the polygons through equally spaced points of them.
-/
import Canon.Lemmas.Diagram.PolygonLoop
import Canon.Lemmas.Knot.Mollify
import Canon.Lemmas.Knot.NearPath
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Sampling a closed curve

The polygon through the `n + 1` equally spaced points of a closed `C¹` curve `γ` of period `2π`
is, for large `n`, uniformly close to `γ` in the first order: it stays within `ε h` of it, `h`
being the step, and on short intervals its secants are within `ε` of the velocities of `γ`.

## Main definitions and results

* `FloerLinks.Picture.sample γ n`: the equally spaced points.
* `FloerLinks.Picture.IsFine γ P ε ρ h`: the closeness just described.
* `FloerLinks.Picture.exists_forall_isFine`: fine polygons exist.
* `FloerLinks.Picture.IsFine.add_nodes`: they stay fine when the vertices are moved a little.
-/

open Set

namespace FloerLinks.Picture

/-- The `n + 1` equally spaced points of a curve of period `2π`. -/
noncomputable def sample (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin 3) :=
  fun i => γ (Diagram.polygonAngle n (i : ℕ))

/-- The path `P` is fine for the curve `γ`: it stays within `ε h` of `γ`, and between two
parameters within `ρ` of `θ` it moves as `γ` does at `θ`, up to `ε` times the elapsed time. -/
structure IsFine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (γ P : ℝ → F)
    (ε ρ h : ℝ) : Prop where
  close : ∀ θ, ‖P θ - γ θ‖ ≤ ε * h
  secant : ∀ θ s t, |s - θ| ≤ ρ → |t - θ| ≤ ρ →
    ‖P t - P s - (t - s) • deriv γ θ‖ ≤ ε * |t - s|

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The length of a step. -/
theorem polygonAngle_add_one (n : ℕ) (x : ℝ) :
    Diagram.polygonAngle n (x + 1) = Diagram.polygonAngle n x + 2 * Real.pi / (n + 1) := by
  unfold Diagram.polygonAngle
  ring

/-- The polygon passes through the equally spaced points of the curve. -/
theorem sample_polygonEdgeAt (hper : Function.Periodic γ (2 * Real.pi)) (n : ℕ) (x : ℝ) :
    sample γ n (Diagram.polygonEdgeAt n x) = γ (Diagram.polygonAngle n (⌊x⌋ : ℝ)) := by
  set q : ℤ := ⌊x⌋ / ((n : ℤ) + 1) with hq
  have h1 : (((Diagram.polygonEdgeAt n x : ℕ) : ℤ)) = ⌊x⌋ % ((n : ℤ) + 1) :=
    Diagram.polygonEdgeAt_coe n x
  have h2 := Int.emod_add_mul_ediv ⌊x⌋ ((n : ℤ) + 1)
  have h3 : ((Diagram.polygonEdgeAt n x : ℕ) : ℝ) = (⌊x⌋ : ℝ) + ((-q : ℤ) : ℝ) * ((n : ℝ) + 1) := by
    have : ((Diagram.polygonEdgeAt n x : ℕ) : ℤ) = ⌊x⌋ + -q * ((n : ℤ) + 1) := by
      rw [h1, hq]
      linarith
    exact_mod_cast this
  unfold sample
  rw [h3, Diagram.polygonAngle_add_int_mul]
  exact hper.int_mul (-q) _

/-- The slope of the polygon from the node `z` on. -/
noncomputable def slopeFrom (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (n : ℕ) (z : ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  (((n : ℝ) + 1) / (2 * Real.pi)) •
    (γ (Diagram.polygonAngle n ((z : ℝ) + 1)) - γ (Diagram.polygonAngle n z))

/-- Between two nodes the polygon is affine. -/
theorem polygonLoop_sample_eq (hper : Function.Periodic γ (2 * Real.pi)) (n : ℕ) (z : ℤ) {θ : ℝ}
    (h0 : Diagram.polygonAngle n z ≤ θ) (h1 : θ ≤ Diagram.polygonAngle n ((z : ℝ) + 1)) :
    Diagram.polygonLoop (sample γ n) θ =
      γ (Diagram.polygonAngle n z) + (θ - Diagram.polygonAngle n z) • slopeFrom γ n z := by
  have hc : 0 < ((n : ℝ) + 1) / (2 * Real.pi) := div_pos (by positivity) Real.two_pi_pos
  have hx0 : (z : ℝ) ≤ θ * ((n : ℝ) + 1) / (2 * Real.pi) := by
    rw [← Diagram.polygonAngle_mul_div' n (z : ℝ), mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h0 hc.le
  have hx1 : θ * ((n : ℝ) + 1) / (2 * Real.pi) ≤ (z : ℝ) + 1 := by
    rw [← Diagram.polygonAngle_mul_div' n ((z : ℝ) + 1), mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h1 hc.le
  have hnext : sample γ n (Diagram.polygonEdgeAt n (z : ℝ) + 1) =
      γ (Diagram.polygonAngle n ((z : ℝ) + 1)) := by
    rw [← Diagram.polygonEdgeAt_add_one, sample_polygonEdgeAt hper, Int.floor_add_one,
      Int.floor_intCast]
    push_cast
    rfl
  unfold Diagram.polygonLoop
  rw [Diagram.polygonRun_of_floor_le (sample γ n) (z : ℝ) (by rwa [Int.floor_intCast])
    (by rwa [Int.floor_intCast]), hnext, sample_polygonEdgeAt hper, Int.floor_intCast,
    AffineMap.lineMap_apply_module', slopeFrom, smul_smul, add_comm]
  congr 2
  have e : Diagram.polygonAngle n z * (((n : ℝ) + 1) / (2 * Real.pi)) = z := by
    rw [← mul_div_assoc]
    exact Diagram.polygonAngle_mul_div' n _
  rw [sub_mul, e]
  ring

/-- The node before a parameter is less than one step before it. -/
theorem exists_node (n : ℕ) (θ : ℝ) : ∃ z : ℤ, Diagram.polygonAngle n z ≤ θ ∧
    θ < Diagram.polygonAngle n ((z : ℝ) + 1) := by
  refine ⟨⌊θ * ((n : ℝ) + 1) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have := (Diagram.polygonAngle_strictMono n).monotone
      (Int.floor_le (θ * ((n : ℝ) + 1) / (2 * Real.pi)))
    rwa [Diagram.polygonAngle_mul_div] at this
  · have := Diagram.polygonAngle_strictMono n
      (Int.lt_floor_add_one (θ * ((n : ℝ) + 1) / (2 * Real.pi)))
    rwa [Diagram.polygonAngle_mul_div] at this

/-- The polygon has a right derivative at every parameter: the slope of its segment. -/
theorem exists_hasDerivWithinAt_sample (hper : Function.Periodic γ (2 * Real.pi)) (n : ℕ)
    (θ : ℝ) : ∃ z : ℤ, Diagram.polygonAngle n z ≤ θ ∧ θ < Diagram.polygonAngle n ((z : ℝ) + 1) ∧
      HasDerivWithinAt (Diagram.polygonLoop (sample γ n)) (slopeFrom γ n z) (Ici θ) θ := by
  obtain ⟨z, h0, h1⟩ := exists_node n θ
  refine ⟨z, h0, h1, ?_⟩
  have hd : HasDerivAt (fun x : ℝ => γ (Diagram.polygonAngle n z) +
      (x - Diagram.polygonAngle n z) • slopeFrom γ n z) (slopeFrom γ n z) θ := by
    simpa using (((hasDerivAt_id θ).sub_const (Diagram.polygonAngle n z)).smul_const
      (slopeFrom γ n z)).const_add (γ (Diagram.polygonAngle n z))
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (polygonLoop_sample_eq hper n z h0 h1.le)
  have hmem : Ico θ (Diagram.polygonAngle n ((z : ℝ) + 1)) ∈ nhdsWithin θ (Ici θ) :=
    Ico_mem_nhdsGE h1
  filter_upwards [hmem] with x hx
  exact polygonLoop_sample_eq hper n z (h0.trans hx.1) hx.2.le

/-- The velocity of a periodic curve is periodic. -/
theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {c : ℝ}
    (hf : Function.Periodic f c) : Function.Periodic (deriv f) c := fun x => by
  rw [← deriv_comp_add_const f c x]
  congr 1
  exact funext hf

/-- A difference of values is close to the velocity at one parameter times the elapsed time. -/
theorem norm_sub_sub_smul_deriv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Differentiable ℝ f) {θ s t ε : ℝ}
    (hst : s ≤ t) (h : ∀ x ∈ Icc s t, ‖deriv f x - deriv f θ‖ ≤ ε) :
    ‖f t - f s - (t - s) • deriv f θ‖ ≤ ε * (t - s) := by
  have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun x => f x - (x - s) • deriv f θ) (f' := fun x => deriv f x - deriv f θ) (C := ε)
    (a := s) (b := t) (hf.continuous.sub (by fun_prop)).continuousOn
    (fun x _ => by
      refine HasDerivAt.hasDerivWithinAt ?_
      have := (hf x).hasDerivAt.sub (((hasDerivAt_id x).sub_const s).smul_const (deriv f θ))
      rw [one_smul] at this
      exact this)
    (fun x hx => h x ⟨hx.1, hx.2.le⟩) t ⟨hst, le_rfl⟩
  simp only [sub_self, zero_smul, sub_zero] at h1
  rwa [sub_right_comm]

/-- **Fine polygons.**  For every `ε` there is a scale `ρ` such that all polygons through
sufficiently many equally spaced points of a periodic `C¹` curve are fine. -/
theorem exists_forall_isFine (hγ : ContDiff ℝ 1 γ) (hper : Function.Periodic γ (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) : ∃ ρ, 0 < ρ ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      IsFine γ (Diagram.polygonLoop (sample γ n)) ε ρ (2 * Real.pi / (n + 1)) := by
  have hd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  obtain ⟨η, hη, H⟩ := Knot.exists_forall_norm_sub_le_of_periodic
    (hγ.continuous_deriv le_rfl) (periodic_deriv hper) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / (η / 4))
  refine ⟨η / 4, div_pos hη zero_lt_four, N, fun n hn => ?_⟩
  set h := 2 * Real.pi / ((n : ℝ) + 1) with hh
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh0 : 0 < h := div_pos Real.two_pi_pos hn1
  have hhη : h < η / 4 := by
    rw [hh, div_lt_iff₀ hn1]
    rw [div_lt_iff₀ (by linarith)] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hslope : ∀ (z : ℤ) θ, |Diagram.polygonAngle n z - θ| ≤ η / 2 →
      ‖slopeFrom γ n z - deriv γ θ‖ ≤ ε / 2 := by
    intro z θ hz
    obtain ⟨hz1, hz2⟩ := abs_le.1 hz
    have e := polygonAngle_add_one n (z : ℝ)
    rw [← hh] at e
    have hb := norm_sub_sub_smul_deriv_le hd (θ := θ)
      (s := Diagram.polygonAngle n z) (t := Diagram.polygonAngle n ((z : ℝ) + 1)) (ε := ε / 2)
      (by linarith) (fun x hx => H θ x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    rw [e, add_sub_cancel_left, ← e] at hb
    have e2 : slopeFrom γ n z - deriv γ θ = h⁻¹ • (γ (Diagram.polygonAngle n ((z : ℝ) + 1)) -
        γ (Diagram.polygonAngle n z) - h • deriv γ θ) := by
      rw [slopeFrom, smul_sub h⁻¹, inv_smul_smul₀ hh0.ne', hh, inv_div]
    rw [e2, norm_smul, norm_inv, Real.norm_of_nonneg hh0.le, inv_mul_le_iff₀ hh0]
    linarith
  refine ⟨fun θ => ?_, ?_⟩
  · obtain ⟨z, h0, h1⟩ := exists_node n θ
    rw [polygonLoop_sample_eq hper n z h0 h1.le]
    have e := polygonAngle_add_one n (z : ℝ)
    rw [← hh] at e
    set a := Diagram.polygonAngle n z
    have hb := norm_sub_sub_smul_deriv_le hd (θ := θ) (s := a) (t := θ) (ε := ε / 2) h0
      (fun x hx => H θ x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have hs := hslope z θ (abs_le.2 ⟨by linarith, by linarith⟩)
    have e2 : γ a + (θ - a) • slopeFrom γ n z - γ θ =
        (θ - a) • (slopeFrom γ n z - deriv γ θ) - (γ θ - γ a - (θ - a) • deriv γ θ) := by
      module
    rw [e2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h0)]
    have hle : θ - a ≤ h := sub_le_iff_le_add'.2 (h1.le.trans e.le)
    nlinarith [norm_nonneg (slopeFrom γ n z - deriv γ θ)]
  · intro θ s t hs ht
    wlog hst : s ≤ t generalizing s t with hw
    · have h1 := hw t s ht hs (le_of_not_ge hst)
      rw [abs_sub_comm t s, show Diagram.polygonLoop (sample γ n) t -
        Diagram.polygonLoop (sample γ n) s - (t - s) • deriv γ θ =
        -(Diagram.polygonLoop (sample γ n) s - Diagram.polygonLoop (sample γ n) t -
          (s - t) • deriv γ θ) by module, norm_neg]
      exact h1
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    choose f hf0 hf1 hfd using fun x => exists_hasDerivWithinAt_sample hper n x
    have hb : ∀ x ∈ Ico s t, ‖slopeFrom γ n (f x) - deriv γ θ‖ ≤ ε := by
      intro x hx
      have e := polygonAngle_add_one n (f x : ℝ)
      rw [← hh] at e
      have := hslope (f x) θ (abs_le.2
        ⟨by linarith [hf1 x, hx.1], by linarith [hf0 x, hx.2]⟩)
      exact this.trans (half_le_self hε.le)
    have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := fun x => Diagram.polygonLoop (sample γ n) x - (x - s) • deriv γ θ)
      (f' := fun x => slopeFrom γ n (f x) - deriv γ θ) (C := ε) (a := s) (b := t)
      ((Diagram.continuous_polygonLoop _).sub (by fun_prop)).continuousOn
      (fun x _ => by
        have := (hfd x).sub
          ((((hasDerivAt_id x).sub_const s).smul_const (deriv γ θ)).hasDerivWithinAt)
        rw [one_smul] at this
        exact this)
      hb t ⟨hst, le_rfl⟩
    simp only [sub_self, zero_smul, sub_zero] at h1
    rw [abs_of_nonneg (sub_nonneg.2 hst), sub_right_comm]
    exact h1

variable {n : ℕ}

/-- The polygon through sums of points is the sum of the polygons. -/
theorem polygonLoop_add (v w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    Diagram.polygonLoop (v + w) θ = Diagram.polygonLoop v θ + Diagram.polygonLoop w θ := by
  simp only [Diagram.polygonLoop, Diagram.polygonRun, Knot.polygonPath,
    AffineMap.lineMap_apply_module, Pi.add_apply]
  module

/-- The polygon stays in every ball around the origin that contains its vertices. -/
theorem norm_polygonLoop_le {w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)} {b : ℝ}
    (hw : ∀ i, ‖w i‖ ≤ b) (θ : ℝ) : ‖Diagram.polygonLoop w θ‖ ≤ b :=
  mem_closedBall_zero_iff.1 <| (convex_closedBall _ _).lineMap_mem
    (mem_closedBall_zero_iff.2 (hw _)) (mem_closedBall_zero_iff.2 (hw _))
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The path of period `n + 1` moves at most as fast as its longest edge is long. -/
theorem norm_polygonRun_sub_le_mul (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) {Λ : ℝ}
    (hΛ : ∀ i, ‖w (i + 1) - w i‖ ≤ Λ) (q : ℕ) :
    ∀ {s t : ℝ}, s ≤ t → t ≤ s + q →
      ‖Diagram.polygonRun w t - Diagram.polygonRun w s‖ ≤ Λ * (t - s) := by
  induction q with
  | zero =>
    intro s t h1 h2
    rw [Nat.cast_zero, add_zero] at h2
    simp [le_antisymm h2 h1]
  | succ q ih =>
    intro s t h1 h2
    push_cast at h2
    rcases le_total t (s + 1) with h3 | h3
    · exact Diagram.norm_polygonRun_sub_le w hΛ h1 h3
    · calc ‖Diagram.polygonRun w t - Diagram.polygonRun w s‖
          ≤ ‖Diagram.polygonRun w t - Diagram.polygonRun w (s + 1)‖ +
            ‖Diagram.polygonRun w (s + 1) - Diagram.polygonRun w s‖ :=
            norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ Λ * (t - (s + 1)) + Λ * (s + 1 - s) := add_le_add (ih h3 (by linarith))
            (Diagram.norm_polygonRun_sub_le w hΛ (le_add_of_nonneg_right zero_le_one) le_rfl)
        _ = Λ * (t - s) := by ring

/-- Moving the vertices of a fine polygon by at most `ε h` leaves it fine, with `3ε`. -/
theorem IsFine.add_nodes {v r : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)} {ε ρ : ℝ}
    (hε : 0 ≤ ε) (h : IsFine γ (Diagram.polygonLoop v) ε ρ (2 * Real.pi / (n + 1)))
    (hr : ∀ i, ‖r i‖ ≤ ε * (2 * Real.pi / (n + 1))) :
    IsFine γ (Diagram.polygonLoop (v + r)) (3 * ε) ρ (2 * Real.pi / (n + 1)) := by
  set d := 2 * Real.pi / ((n : ℝ) + 1) with hd
  have hd0 : 0 < d := div_pos Real.two_pi_pos (by positivity)
  have hlip : ∀ s t, ‖Diagram.polygonLoop r t - Diagram.polygonLoop r s‖ ≤ 2 * ε * |t - s| := by
    intro s t
    wlog hst : s ≤ t generalizing s t with hw
    · rw [norm_sub_rev, abs_sub_comm]
      exact hw t s (le_of_not_ge hst)
    have hle : s * ((n : ℝ) + 1) / (2 * Real.pi) ≤ t * ((n : ℝ) + 1) / (2 * Real.pi) := by
      gcongr
    refine (norm_polygonRun_sub_le_mul r (Λ := 2 * (ε * d))
      (fun i => (norm_sub_le _ _).trans (by linarith [hr (i + 1), hr i])) _ hle
      (sub_le_iff_le_add'.1 (Nat.le_ceil _))).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.2 hst), hd]
    field_simp
  refine ⟨fun θ => ?_, fun θ s t hs ht => ?_⟩
  · rw [polygonLoop_add, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    nlinarith [h.close θ, norm_polygonLoop_le hr θ]
  · rw [polygonLoop_add, polygonLoop_add, add_sub_add_comm, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    linarith [h.secant θ s t hs ht, hlip s t]

end FloerLinks.Picture
