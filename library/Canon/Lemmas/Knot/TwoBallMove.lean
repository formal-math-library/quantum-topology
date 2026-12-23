/-
Four knots that differ by a local move in two disjoint balls.
-/
import Canon.Knot.LocalMove.Filtration
import Canon.Lemmas.Knot.BallTangleCurves
import Canon.Lemmas.Knot.CappedSum
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.SummandGroup
import Canon.Lemmas.Knot.SumPositionWindow
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# A trefoil tied in each of two balls

Let `k` be a left-handed trefoil that runs along the unit circle of the plane `z = 0` outside a
large round ball on the left of the plane `x = 0`. The arc of `k` in this ball and the arc of the
circle there form a local move. In the circle the move can be made in this ball and in its image
under the half turn about the `z`-axis, independently: the results are the circle, two trefoils
and the sum of two trefoils, of which only the first is trivial.

## Main results

* `Knot.LocalMove.exists_isMoveFamily_trefoils`: a family of four knots on two balls of which
  exactly the one with no move made is trivial.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.TwoBall

/-- The knot follows the unit circle of the plane `z = 0` at the parameters with `-η < cos t` and
at the points with first coordinate larger than `-η`, and it has norm at most `M`. -/
structure IsWindowed (η M : ℝ)
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop where
  eq_circle : ∀ t, (-η < Real.cos t ∨ -η < k 0 t 0) → k 0 t = unknot 0 t
  norm_le : ∀ t, ‖k 0 t‖ ≤ M
  pos : 0 < η
  lt_one : η < 1
  one_le : 1 ≤ M

variable {η M : ℝ} {k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The distance of the centre of the ball from the origin. -/
def dist₀ (η M : ℝ) : ℝ := (M ^ 2 + 1) / η

/-- The centre of the ball. -/
def centre (η M : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-dist₀ η M, 0, 0]

/-- The radius of the ball. -/
def rad (η M : ℝ) : ℝ := dist₀ η M - η / 2

/-- The cosine of the parameters at which the unit circle meets the boundary sphere. -/
def cut (η M : ℝ) : ℝ := -(η / 2) - (1 - η ^ 2 / 4) / (2 * dist₀ η M)

/-- The squared distance of a point from the centre of the ball. -/
theorem dist_centre_sq (p : EuclideanSpace ℝ (Fin 3)) :
    dist p (centre η M) ^ 2 = ‖p‖ ^ 2 + 2 * dist₀ η M * p 0 + dist₀ η M ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [centre, Fin.sum_univ_three]
  ring

/-- The unit circle has norm one. -/
theorem unknot_norm (t : ℝ) : ‖unknot 0 t‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, show unknot 0 t = !₂[Real.cos t, Real.sin t, 0] from rfl]
  simp [Fin.sum_univ_three]

/-- The first coordinate of the unit circle. -/
theorem unknot_zero (t : ℝ) : unknot 0 t 0 = Real.cos t := rfl

namespace IsWindowed

variable (h : IsWindowed η M k)
include h

theorem unknot : IsWindowed η M Knot.unknot := by
  refine ⟨fun _ _ => rfl, fun t => ?_, h.pos, h.lt_one, h.one_le⟩
  nlinarith [unknot_norm t, h.one_le, norm_nonneg (Knot.unknot 0 t)]

theorem dist₀_mul : dist₀ η M * η = M ^ 2 + 1 := div_mul_cancel₀ _ h.pos.ne'

theorem two_lt_dist₀ : 2 < dist₀ η M := by
  nlinarith [h.dist₀_mul, h.pos, h.lt_one, h.one_le]

theorem rad_pos : 0 < rad η M := by
  have := h.two_lt_dist₀
  unfold rad
  linarith [h.lt_one]

theorem cut_mul : 2 * dist₀ η M * cut η M = -(dist₀ η M * η) - (1 - η ^ 2 / 4) := by
  have := h.two_lt_dist₀
  unfold cut
  field_simp

theorem cut_lt : cut η M < -(η / 2) := by
  nlinarith [h.cut_mul, h.two_lt_dist₀, h.pos, h.lt_one]

theorem lt_cut : -η < cut η M := by
  nlinarith [h.cut_mul, h.two_lt_dist₀, h.pos, h.lt_one, h.dist₀_mul, h.one_le]

omit h in
theorem rad_sq : rad η M ^ 2 = dist₀ η M ^ 2 - dist₀ η M * η + η ^ 2 / 4 := by
  unfold rad
  ring

theorem dist_unknot_sq (t : ℝ) : dist (Knot.unknot 0 t) (centre η M) ^ 2 - rad η M ^ 2 =
    2 * dist₀ η M * (Real.cos t - cut η M) := by
  rw [dist_centre_sq, unknot_norm, unknot_zero, rad_sq, mul_sub (2 * dist₀ η M), h.cut_mul]
  ring

/-- Deep on the left, a windowed knot lies well inside the ball. -/
theorem deep {t : ℝ} (ht : Real.cos t ≤ -η) :
    k 0 t 0 ≤ -η ∧ dist (k 0 t) (centre η M) ^ 2 ≤ rad η M ^ 2 - 1 := by
  have hx : k 0 t 0 ≤ -η := by
    by_contra hx
    have := h.eq_circle t (Or.inr (not_le.1 hx))
    rw [this, unknot_zero] at hx
    exact hx ht
  refine ⟨hx, ?_⟩
  rw [dist_centre_sq, rad_sq]
  nlinarith [h.norm_le t, norm_nonneg (k 0 t), h.dist₀_mul, h.two_lt_dist₀,
    mul_le_mul_of_nonneg_left hx (le_of_lt (lt_trans two_pos h.two_lt_dist₀)), sq_nonneg η]

theorem dist_sq_cases (t : ℝ) :
    (Real.cos t ≤ -η ∧ dist (k 0 t) (centre η M) ^ 2 ≤ rad η M ^ 2 - 1) ∨
      (-η < Real.cos t ∧
        dist (k 0 t) (centre η M) ^ 2 - rad η M ^ 2 =
          2 * dist₀ η M * (Real.cos t - cut η M)) := by
  rcases le_or_gt (Real.cos t) (-η) with ht | ht
  · exact Or.inl ⟨ht, (h.deep ht).2⟩
  · exact Or.inr ⟨ht, by rw [h.eq_circle t (Or.inl ht), h.dist_unknot_sq]⟩

/-- A windowed knot is in the closed ball exactly at the parameters with `cos t ≤ cut`. -/
theorem mem_closedBall_iff (t : ℝ) :
    k 0 t ∈ closedBall (centre η M) (rad η M) ↔ Real.cos t ≤ cut η M := by
  rw [mem_closedBall, ← pow_le_pow_iff_left₀ dist_nonneg h.rad_pos.le two_ne_zero]
  rcases h.dist_sq_cases t with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iff_of_true (by linarith) (by linarith [h.lt_cut])
  · exact ⟨fun hd => by nlinarith [h.two_lt_dist₀], fun hc => by nlinarith [h.two_lt_dist₀]⟩

/-- A windowed knot is in the open ball at the parameters with `cos t < cut`. -/
theorem mem_ball_of_lt {t : ℝ} (hc : Real.cos t < cut η M) :
    k 0 t ∈ Metric.ball (centre η M) (rad η M) := by
  rw [mem_ball, ← pow_lt_pow_iff_left₀ dist_nonneg h.rad_pos.le two_ne_zero]
  rcases h.dist_sq_cases t with ⟨-, h2⟩ | ⟨-, h2⟩
  · linarith
  · nlinarith [h.two_lt_dist₀]

/-- Near a parameter with `-η < cos t` a windowed knot is the unit circle. -/
theorem eventuallyEq_unknot {t : ℝ} (ht : -η < Real.cos t) :
    k 0 =ᶠ[𝓝 t] Knot.unknot 0 :=
  Filter.Eventually.mono (p := fun s => -η < Real.cos s)
    ((Real.continuous_cos.isOpen_preimage _ isOpen_Ioi).mem_nhds ht)
    fun s hs => h.eq_circle s (Or.inl hs)

theorem nonpos {t : ℝ} (ht : Real.cos t ≤ -η) : k 0 t 0 < 0 :=
  lt_of_le_of_lt (h.deep ht).1 (neg_neg_of_pos h.pos)

end IsWindowed

/-! ### The tangles in the ball -/

/-- The parameter at which the arc enters the ball. -/
def enter (η M : ℝ) : ℝ := Real.arccos (cut η M)

namespace IsWindowed

variable (h : IsWindowed η M k)
include h

theorem cos_enter : Real.cos (enter η M) = cut η M :=
  Real.cos_arccos (by linarith [h.lt_cut, h.lt_one]) (by linarith [h.cut_lt, h.pos])

theorem enter_mem : Real.pi / 2 < enter η M ∧ enter η M < Real.pi := by
  refine ⟨?_, ?_⟩
  · rw [enter, ← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by linarith [h.lt_cut, h.lt_one], by linarith [h.cut_lt, h.pos]⟩
      ⟨by norm_num, by norm_num⟩ (by linarith [h.cut_lt, h.pos])
  · rw [enter, ← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩
      ⟨by linarith [h.lt_cut, h.lt_one], by linarith [h.cut_lt, h.pos]⟩
      (by linarith [h.lt_cut, h.lt_one])

theorem cos_lt_cut {t : ℝ} (h1 : enter η M < t) (h2 : t < 2 * Real.pi - enter η M) :
    Real.cos t < cut η M := by
  have := h.enter_mem
  rw [← h.cos_enter]
  rcases le_or_gt t Real.pi with ht | ht
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) ht h1
  · rw [← Real.cos_two_pi_sub t]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)

theorem mem_Icc_of_cos_le {t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi))
    (hc : Real.cos t ≤ cut η M) : t ∈ Icc (enter η M) (2 * Real.pi - enter η M) := by
  have := h.enter_mem
  rw [← h.cos_enter] at hc
  constructor
  · by_contra hlt
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi ht.1 (by linarith) (not_le.1 hlt)).not_ge hc
  · by_contra hlt
    rw [← Real.cos_two_pi_sub t] at hc
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith)
      (by linarith [not_le.1 hlt])).not_ge hc

/-- At the two ends the arc crosses the sphere transversally. -/
theorem transverse (s : ℝ)
    (hc : Real.cos (enter η M + (2 * Real.pi - 2 * enter η M) * s) = cut η M) :
    inner ℝ (deriv (fun s => k 0 (enter η M + (2 * Real.pi - 2 * enter η M) * s)) s)
      (k 0 (enter η M + (2 * Real.pi - 2 * enter η M) * s) - centre η M) ≠ 0 := by
  set u := enter η M + (2 * Real.pi - 2 * enter η M) * s
  have hu : -η < Real.cos u := hc ▸ h.lt_cut
  have hd : HasDerivAt (Knot.unknot 0) !₂[-Real.sin u, Real.cos u, 0] u :=
    hasDerivAt_unknotCurve u
  rw [deriv_comp_mul_left (f := fun x => k 0 (enter η M + x)), deriv_comp_const_add,
    (h.eventuallyEq_unknot hu).deriv_eq, hd.deriv, (h.eventuallyEq_unknot hu).eq_of_nhds]
  have hsin : Real.sin u ≠ 0 := fun h0 => by
    rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h1 | h1 <;>
      linarith [h.cut_lt, h.lt_cut, h.pos, h.lt_one]
  have h2 := h.two_lt_dist₀
  rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three]
  have hv : Knot.unknot 0 u = !₂[Real.cos u, Real.sin u, 0] := rfl
  simp only [hv, centre, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  simp
  refine ⟨by linarith [h.enter_mem.2], ?_⟩
  intro h0
  exact mul_ne_zero hsin (show dist₀ η M ≠ 0 by linarith) (by linarith)

/-- The part of the knot in the ball. -/
def tangle : BallTangle (centre η M) (rad η M) where
  arcs := 1
  circles := 0
  arc := fun _ s => k 0 (enter η M + (2 * Real.pi - 2 * enter η M) * s)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => (k.contDiff 0).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ s _ => by
    rw [deriv_comp_mul_left (f := fun x => k 0 (enter η M + x)), deriv_comp_const_add]
    exact smul_ne_zero (by linarith [h.enter_mem.2]) (k.deriv_ne_zero 0 _)
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' s hs s' hs' e => by
    obtain ⟨-, n, hn⟩ := k.injective e
    have hlt : |(n : ℝ)| < 1 := by
      have h2 : (n : ℝ) * (2 * Real.pi) = (2 * Real.pi - 2 * enter η M) * (s - s') := by linarith
      rw [abs_lt]
      constructor <;> nlinarith [hs.1, hs.2, hs'.1, hs'.2, h.enter_mem.1, h.enter_mem.2,
        Real.pi_pos]
    have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    refine ⟨Subsingleton.elim i i', ?_⟩
    subst hn0
    have h2 : (2 * Real.pi - 2 * enter η M) * (s - s') = 0 := by
      push_cast at hn
      linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by linarith [h.enter_mem.2]))
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun _ s hs => h.mem_ball_of_lt (h.cos_lt_cut
    (by nlinarith [hs.1, h.enter_mem.2]) (by nlinarith [hs.2, h.enter_mem.2]))
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun _ => by
    have hc : Real.cos (enter η M + (2 * Real.pi - 2 * enter η M) * 0) = cut η M := by
      rw [mul_zero, add_zero, h.cos_enter]
    rw [mem_sphere, ← pow_left_inj₀ dist_nonneg h.rad_pos.le two_ne_zero,
      h.eq_circle _ (Or.inl (hc.symm ▸ h.lt_cut))]
    have := h.dist_unknot_sq (enter η M + (2 * Real.pi - 2 * enter η M) * 0)
    rw [hc] at this
    linarith
  arc_one_mem_sphere := fun _ => by
    have hc : Real.cos (enter η M + (2 * Real.pi - 2 * enter η M) * 1) = cut η M := by
      rw [mul_one, show enter η M + (2 * Real.pi - 2 * enter η M) = 2 * Real.pi - enter η M by ring,
        Real.cos_two_pi_sub, h.cos_enter]
    rw [mem_sphere, ← pow_left_inj₀ dist_nonneg h.rad_pos.le two_ne_zero,
      h.eq_circle _ (Or.inl (hc.symm ▸ h.lt_cut))]
    have := h.dist_unknot_sq (enter η M + (2 * Real.pi - 2 * enter η M) * 1)
    rw [hc] at this
    linarith
  arc_zero_transverse := fun _ => h.transverse 0 (by simp [h.cos_enter])
  arc_one_transverse := fun _ => h.transverse 1 (by
    rw [mul_one, show enter η M + (2 * Real.pi - 2 * enter η M) = 2 * Real.pi - enter η M by ring,
      Real.cos_two_pi_sub, h.cos_enter])

/-- The oriented points of the arc are those of the knot at the parameters in the ball. -/
theorem mem_tangle_iff {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ h.tangle.tangents ↔
      ∃ (t a : ℝ), Real.cos t ≤ cut η M ∧ 0 < a ∧ q = (k 0 t, a • deriv (k 0) t) := by
  have hL : (0 : ℝ) < 2 * Real.pi - 2 * enter η M := by linarith [h.enter_mem.2]
  have hd : ∀ s, deriv (fun s => k 0 (enter η M + (2 * Real.pi - 2 * enter η M) * s)) s =
      (2 * Real.pi - 2 * enter η M) •
        deriv (k 0) (enter η M + (2 * Real.pi - 2 * enter η M) * s) := fun s => by
    rw [deriv_comp_mul_left (f := fun x => k 0 (enter η M + x)), deriv_comp_const_add]
  constructor
  · rintro (⟨i, s, hs, a, ha, rfl⟩ | ⟨j, -⟩)
    · refine ⟨enter η M + (2 * Real.pi - 2 * enter η M) * s, a * (2 * Real.pi - 2 * enter η M),
        (h.mem_closedBall_iff _).1 ?_, mul_pos ha hL, by
          simp only [tangle]; rw [hd, smul_smul]⟩
      rcases eq_or_lt_of_le hs.1 with e | e
      · subst e
        exact sphere_subset_closedBall (h.tangle.arc_zero_mem_sphere i)
      rcases eq_or_lt_of_le hs.2 with e' | e'
      · subst e'
        exact sphere_subset_closedBall (h.tangle.arc_one_mem_sphere i)
      · exact ball_subset_closedBall (h.tangle.arc_mem_ball i s ⟨e, e'⟩)
    · exact j.elim0
  · rintro ⟨t, a, hc, ha, rfl⟩
    obtain ⟨n, u, hu, rfl⟩ : ∃ (n : ℤ), ∃ u ∈ Ico 0 (2 * Real.pi), t = u + n * (2 * Real.pi) :=
      ⟨toIcoDiv Real.two_pi_pos 0 t, toIcoMod Real.two_pi_pos 0 t, by
        simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t, by
        have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
        simp only [zsmul_eq_mul] at this
        exact this.symm⟩
    rw [Real.cos_periodic.int_mul n u] at hc
    rw [(k.periodic 0).int_mul n u,
      (Link.deriv_periodic_of_periodic (k.periodic 0)).int_mul n u]
    obtain ⟨h1, h2⟩ := h.mem_Icc_of_cos_le hu hc
    refine Or.inl ⟨⟨0, one_pos⟩, (u - enter η M) / (2 * Real.pi - 2 * enter η M),
      ⟨div_nonneg (by linarith) hL.le, (div_le_one hL).2 (by linarith)⟩,
      a / (2 * Real.pi - 2 * enter η M), div_pos ha hL, ?_⟩
    simp only [tangle]
    rw [hd, smul_smul, div_mul_cancel₀ _ hL.ne', mul_div_cancel₀ _ hL.ne', add_sub_cancel]

end IsWindowed

/-- The move that ties the arc of `k` in the ball. -/
def move (h : IsWindowed η M k) : LocalMove where
  center := centre η M
  radius := rad η M
  radius_pos := h.rad_pos
  source := h.unknot.tangle
  target := h.tangle
  coincide_near_sphere := by
    refine ⟨1 / (2 * rad η M), by have := h.rad_pos; positivity, ?_⟩
    have key : ∀ {k k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
        (hk : IsWindowed η M k) (hk' : IsWindowed η M k'),
        {q ∈ hk.tangle.tangents | rad η M - 1 / (2 * rad η M) < dist q.1 (centre η M)} ⊆
          {q ∈ hk'.tangle.tangents | rad η M - 1 / (2 * rad η M) < dist q.1 (centre η M)} := by
      rintro k k' hk hk' q ⟨hq, hd⟩
      refine ⟨?_, hd⟩
      obtain ⟨t, a, hc, ha, rfl⟩ := hk.mem_tangle_iff.1 hq
      have hr : 1 < rad η M := by
        have := hk.two_lt_dist₀
        unfold rad
        linarith [hk.lt_one]
      have ht : -η < Real.cos t := by
        by_contra ht
        have h2 := (hk.deep (not_lt.1 ht)).2
        have h0 : 1 / (2 * rad η M) * (2 * rad η M) = 1 := div_mul_cancel₀ _ (by linarith)
        have h1 : 1 / (2 * rad η M) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have h3 := pow_lt_pow_left₀ hd (by linarith) two_ne_zero
        nlinarith [sq_nonneg (1 / (2 * rad η M))]
      refine hk'.mem_tangle_iff.2 ⟨t, a, hc, ha, ?_⟩
      rw [(hk.eventuallyEq_unknot ht).deriv_eq, (hk.eventuallyEq_unknot ht).eq_of_nhds,
        (hk'.eventuallyEq_unknot ht).deriv_eq, (hk'.eventuallyEq_unknot ht).eq_of_nhds]
    exact Subset.antisymm (key h.unknot h) (key h h.unknot)

/-! ### Two windowed knots side by side -/

/-- The knot `K` follows `A` on the left and the half turn of `B` on the right. -/
def IsGlued (A B K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  (∀ t, Real.cos t ≤ 0 → K 0 t = A 0 t) ∧ ∀ t, 0 ≤ Real.cos t → K 0 t = B.swapSides 0 t

theorem swapSides_unknot (t : ℝ) : unknot.swapSides 0 t = unknot 0 t := rotZ_pi_circle t

theorem rotZ_pi_rotZ_pi (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ Real.pi (rotZ Real.pi p) = p := by
  rw [rotZ_pi, rotZ_pi]
  ext i
  fin_cases i <;> simp

theorem deriv_swapSides (B : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (t : ℝ) : deriv (B.swapSides 0) t = rotZ Real.pi (deriv (B 0) (t + Real.pi)) :=
  ((rotZ Real.pi).hasFDerivAt.comp_hasDerivAt t
    (((B.contDiff 0).differentiable (by simp) (t + Real.pi)).hasDerivAt.comp_add_const t
      Real.pi)).deriv

variable {A B K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

namespace IsGlued

/-- Away from the far right a glued knot is its left knot. -/
theorem left (hA : IsWindowed η M A) (hB : IsWindowed η M B) (hK : IsGlued A B K) {t : ℝ}
    (ht : Real.cos t < η) : K 0 =ᶠ[𝓝 t] A 0 := by
  have he : ∀ᶠ s in 𝓝 t, Real.cos s < η :=
    (Real.continuous_cos.isOpen_preimage _ isOpen_Iio).mem_nhds ht
  refine he.mono fun s hs => ?_
  rcases le_or_gt (Real.cos s) 0 with h0 | h0
  · exact hK.1 s h0
  · rw [hK.2 s h0.le, Link.swapSides_apply,
      hB.eq_circle _ (Or.inl (by rw [Real.cos_add_pi]; linarith)),
      ← Link.swapSides_apply, swapSides_unknot, hA.eq_circle s (Or.inl (by linarith [hA.pos]))]

/-- Away from the far left a glued knot is the half turn of its right knot. -/
theorem right (hA : IsWindowed η M A) (hB : IsWindowed η M B) (hK : IsGlued A B K) {t : ℝ}
    (ht : -η < Real.cos t) : K 0 =ᶠ[𝓝 t] B.swapSides 0 := by
  have he : ∀ᶠ s in 𝓝 t, -η < Real.cos s :=
    (Real.continuous_cos.isOpen_preimage _ isOpen_Ioi).mem_nhds ht
  refine he.mono fun s hs => ?_
  rcases lt_or_ge (Real.cos s) 0 with h0 | h0
  · rw [hK.1 s h0.le, Link.swapSides_apply,
      hB.eq_circle _ (Or.inl (by rw [Real.cos_add_pi]; linarith [hB.pos])),
      ← Link.swapSides_apply, swapSides_unknot, hA.eq_circle s (Or.inl hs)]
  · exact hK.2 s h0

theorem apply_zero_neg (hA : IsWindowed η M A) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ closedBall (centre η M) (rad η M)) : p 0 < 0 := by
  rw [mem_closedBall] at hp
  have h1 : |(p - centre η M) 0| ≤ dist p (centre η M) := by
    rw [dist_eq_norm]; exact PiLp.norm_apply_le (p - centre η M) 0
  have h2 : (p - centre η M) 0 = p 0 + dist₀ η M := by simp [centre]
  rw [h2] at h1
  have h3 := (le_abs_self (p 0 + dist₀ η M)).trans (h1.trans hp)
  unfold rad at h3
  linarith [hA.pos]

theorem cos_lt_of_mem_left (hA : IsWindowed η M A) (hB : IsWindowed η M B) (hK : IsGlued A B K)
    {t : ℝ} (ht : K 0 t ∈ closedBall (centre η M) (rad η M)) : Real.cos t < η := by
  by_contra hc
  have h1 := apply_zero_neg hA ht
  rw [(hK.right hA hB (by linarith [hA.pos])).eq_of_nhds, Link.swapSides_apply,
    rotZ_pi_apply_zero] at h1
  linarith [hB.nonpos (t := t + Real.pi) (by rw [Real.cos_add_pi]; linarith)]

theorem cos_gt_of_mem_right (hA : IsWindowed η M A) (hB : IsWindowed η M B) (hK : IsGlued A B K)
    {t : ℝ} (ht : rotZ Real.pi (K 0 t) ∈ closedBall (centre η M) (rad η M)) :
    -η < Real.cos t := by
  by_contra hc
  have h1 := apply_zero_neg hA ht
  rw [rotZ_pi_apply_zero, (hK.left hA hB (by linarith [hA.pos])).eq_of_nhds] at h1
  linarith [hA.nonpos (not_lt.1 hc)]

/-- The oriented points in the first ball are those of the arc of `A`. -/
theorem tangents_left (hA : IsWindowed η M A) (hB : IsWindowed η M B) (hK : IsGlued A B K) :
    {q ∈ K.tangents | q.1 ∈ closedBall (centre η M) (rad η M)} = hA.tangle.tangents := by
  ext q
  rw [hA.mem_tangle_iff]
  constructor
  · rintro ⟨⟨i, t, a, ha, rfl⟩, hb⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have he := hK.left hA hB (hK.cos_lt_of_mem_left hA hB hb)
    exact ⟨t, a, (hA.mem_closedBall_iff t).1 (he.eq_of_nhds ▸ hb), ha, by
      rw [he.eq_of_nhds, he.deriv_eq]⟩
  · rintro ⟨t, a, hc, ha, rfl⟩
    have he := hK.left hA hB (t := t) (by linarith [hA.cut_lt, hA.pos])
    exact ⟨⟨0, t, a, ha, by rw [he.eq_of_nhds, he.deriv_eq]⟩, (hA.mem_closedBall_iff t).2 hc⟩

/-- The oriented points in the second ball are the half turn of those of the arc of `B`. -/
theorem tangents_right (hA : IsWindowed η M A) (hB : IsWindowed η M B) (hK : IsGlued A B K) :
    {q ∈ K.tangents | q.1 ∈ rotZ Real.pi '' closedBall (centre η M) (rad η M)} =
      (fun q => (rotZ Real.pi q.1, rotZ Real.pi q.2)) '' hB.tangle.tangents := by
  ext q
  constructor
  · rintro ⟨⟨i, t, a, ha, rfl⟩, p, hp, hpe⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hpe' : rotZ Real.pi (K 0 t) = p := by
      show rotZ Real.pi (K 0 t) = p
      rw [← show rotZ Real.pi p = K 0 t from hpe, rotZ_pi_rotZ_pi]
    have he := hK.right hA hB (hK.cos_gt_of_mem_right hA hB (hpe'.symm ▸ hp))
    rw [he.eq_of_nhds, Link.swapSides_apply, rotZ_pi_rotZ_pi] at hpe'
    refine ⟨_, hB.mem_tangle_iff.2 ⟨t + Real.pi, a, (hB.mem_closedBall_iff _).1 (hpe'.symm ▸ hp),
      ha, rfl⟩, ?_⟩
    simp only
    rw [he.eq_of_nhds, he.deriv_eq, deriv_swapSides, map_smul]
    rfl
  · rintro ⟨_, hq, rfl⟩
    obtain ⟨u, a, hc, ha, rfl⟩ := hB.mem_tangle_iff.1 hq
    obtain ⟨t, rfl⟩ : ∃ t, u = t + Real.pi := ⟨u - Real.pi, by ring⟩
    have ht : -η < Real.cos t := by
      rw [Real.cos_add_pi] at hc
      linarith [hB.cut_lt, hB.pos]
    have he := hK.right hA hB ht
    refine ⟨⟨0, t, a, ha, ?_⟩, mem_image_of_mem _ ((hB.mem_closedBall_iff _).2 hc)⟩
    rw [he.eq_of_nhds, he.deriv_eq, deriv_swapSides]
    simp only [map_smul]
    rfl

/-- Outside the two balls the knot runs along the circle. -/
theorem eventuallyEq_outside (hA : IsWindowed η M A) (hB : IsWindowed η M B) (hK : IsGlued A B K)
    {t : ℝ} (h1 : K 0 t ∉ closedBall (centre η M) (rad η M))
    (h2 : K 0 t ∉ rotZ Real.pi '' closedBall (centre η M) (rad η M)) :
    K 0 =ᶠ[𝓝 t] unknot 0 := by
  have hr : -η < Real.cos t → Real.cos t < η := fun h => by
    have : B 0 (t + Real.pi) ∉ closedBall (centre η M) (rad η M) := fun hb => h2
      ⟨_, hb, by rw [(hK.right hA hB h).eq_of_nhds]; rfl⟩
    rw [hB.mem_closedBall_iff, Real.cos_add_pi, not_le] at this
    linarith [hB.lt_cut]
  rcases lt_or_ge (Real.cos t) η with hc | hc
  · have he := hK.left hA hB hc
    rw [he.eq_of_nhds, hA.mem_closedBall_iff, not_le] at h1
    exact he.trans (hA.eventuallyEq_unknot (by linarith [hA.lt_cut]))
  · linarith [hr (by linarith [hA.pos])]

/-- Two glued knots have the same oriented points outside the two balls. -/
theorem outside_subset {A' B' K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hA : IsWindowed η M A) (hB : IsWindowed η M B) (hK : IsGlued A B K)
    (hA' : IsWindowed η M A') (hB' : IsWindowed η M B') (hK' : IsGlued A' B' K') :
    {q ∈ K.tangents | q.1 ∉ closedBall (centre η M) (rad η M) ∧
        q.1 ∉ rotZ Real.pi '' closedBall (centre η M) (rad η M)} ⊆ K'.tangents := by
  rintro _ ⟨⟨i, t, a, ha, rfl⟩, h1, h2⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have he := hK.eventuallyEq_outside hA hB h1 h2
  rw [he.eq_of_nhds] at h1 h2
  have hc : cut η M < Real.cos t := not_le.1 fun hc => h1 ((hA.unknot.mem_closedBall_iff t).2 hc)
  have he' := (hK'.left hA' hB' (t := t) ?_).trans
    (hA'.eventuallyEq_unknot (t := t) (by linarith [hA.lt_cut]))
  · exact ⟨0, t, a, ha, by rw [he.eq_of_nhds, he.deriv_eq, he'.eq_of_nhds, he'.deriv_eq]⟩
  · by_contra hη
    refine h2 ⟨unknot 0 (t + Real.pi), (hA.unknot.mem_closedBall_iff _).2 ?_, swapSides_unknot t⟩
    rw [Real.cos_add_pi]
    linarith [hA.lt_cut, not_lt.1 hη]

end IsGlued

/-- The half turn preserves the orientation. -/
theorem det_rotZ_pi_pos : 0 < (rotZ Real.pi).det := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change 0 < LinearMap.det (rotZ Real.pi : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [b, LinearMap.toMatrix_apply, rotZ_pi]

/-- The two places of the ball: itself and its half turn. -/
def place (i : Fin 2) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then id else rotZ Real.pi

/-- Both places are orientation preserving embeddings of the ball. -/
theorem isPlacement_place (h : IsWindowed η M k) (i : Fin 2) :
    (move h).IsPlacement (place i) := by
  have hu : ∀ x ∈ (move h).ball, UniqueDiffWithinAt ℝ (move h).ball x :=
    fun x hx => BallCurve.uniqueDiffWithinAt_closedBall h.rad_pos hx
  fin_cases i
  · exact ⟨contDiffOn_id, injOn_id _, fun x hx => by
      show 0 < (fderivWithin ℝ id _ x).det
      rw [fderivWithin_id (hu x hx)]
      simp [ContinuousLinearMap.det]⟩
  · exact ⟨(rotZ Real.pi).contDiff.contDiffOn, (rotZ_injective _).injOn, fun x hx => by
      show 0 < (fderivWithin ℝ (rotZ Real.pi) _ x).det
      rw [(rotZ Real.pi).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hu x hx)]
      exact det_rotZ_pi_pos⟩

/-- The images of a tangle in the two places. -/
theorem push_place (h : IsWindowed η M k) (T : BallTangle (centre η M) (rad η M)) :
    (move h).push (place 0) T.tangents = T.tangents ∧
      (move h).push (place 1) T.tangents =
        (fun q => (rotZ Real.pi q.1, rotZ Real.pi q.2)) '' T.tangents := by
  have hu : ∀ q ∈ T.tangents, UniqueDiffWithinAt ℝ (move h).ball q.1 := by
    intro q hq
    refine BallCurve.uniqueDiffWithinAt_closedBall h.rad_pos ?_
    rcases hq with ⟨i, s, hs, a, -, rfl⟩ | ⟨j, s, a, -, rfl⟩
    · rcases eq_or_lt_of_le hs.1 with rfl | h1
      · exact sphere_subset_closedBall (T.arc_zero_mem_sphere i)
      rcases eq_or_lt_of_le hs.2 with rfl | h2
      · exact sphere_subset_closedBall (T.arc_one_mem_sphere i)
      · exact ball_subset_closedBall (T.arc_mem_ball i s ⟨h1, h2⟩)
    · exact ball_subset_closedBall (T.circle_mem_ball j s)
  constructor
  · refine (image_congr fun q hq => ?_).trans (image_id' _)
    show (id q.1, fderivWithin ℝ id _ q.1 q.2) = q
    rw [fderivWithin_id (hu q hq)]
    rfl
  · refine image_congr fun q hq => ?_
    show (rotZ Real.pi q.1, fderivWithin ℝ (rotZ Real.pi) _ q.1 q.2) = _
    rw [(rotZ Real.pi).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hu q hq)]

/-- The knots glued from the arcs chosen by `S` form a family of the move. -/
theorem isMoveFamily (h : IsWindowed η M k)
    (K : Finset (Fin 2) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : ∀ S, IsGlued (if 0 ∈ S then k else unknot) (if 1 ∈ S then k else unknot) (K S)) :
    (move h).IsMoveFamily place (fun _ => false) K := by
  have hw : ∀ p : Prop, ∀ [Decidable p], IsWindowed η M (if p then k else unknot) := by
    intro p _
    split_ifs
    exacts [h, h.unknot]
  have him : ∀ i : Fin 2, place i '' (move h).ball =
      if i = 0 then closedBall (centre η M) (rad η M)
      else rotZ Real.pi '' closedBall (centre η M) (rad η M) := fun i => by
    fin_cases i <;> simp [place, move, LocalMove.ball]
  refine ⟨isPlacement_place h, fun i j hij => ?_, fun S i => ?_, fun S => ?_⟩
  · have hd : Disjoint (closedBall (centre η M) (rad η M))
        (rotZ Real.pi '' closedBall (centre η M) (rad η M)) := by
      rw [Set.disjoint_left]
      rintro p hp ⟨q, hq, rfl⟩
      have h1 := IsGlued.apply_zero_neg h hp
      rw [rotZ_pi_apply_zero] at h1
      linarith [IsGlued.apply_zero_neg h hq]
    show Disjoint _ _
    rw [him, him]
    fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]
  · have h0 := (hK S).tangents_left (hw _) (hw _)
    have h1 := (hK S).tangents_right (hw _) (hw _)
    have hp := push_place h
    rw [him]
    fin_cases i
    · by_cases hS : (0 : Fin 2) ∈ S <;>
        simp_all [LocalMove.side, move]
    · by_cases hS : (1 : Fin 2) ∈ S <;>
        simp_all [LocalMove.side, move]
  · simp only [him, Fin.forall_fin_two]
    exact Subset.antisymm
      (fun q hq => ⟨(hK S).outside_subset (hw _) (hw _) (hw _) (hw _) (hK ∅) hq, hq.2⟩)
      (fun q hq => ⟨(hK ∅).outside_subset (hw _) (hw _) (hw _) (hw _) (hK S) hq, hq.2⟩)

end Knot.TwoBall

namespace Knot.LocalMove

open TwoBall

/-- A move and a family of four knots on two disjoint balls: the knot with no move made is the
trivial knot, and the other three are knotted. -/
theorem exists_isMoveFamily_trefoils :
    ∃ (m : LocalMove) (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (K : Finset (Fin 2) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      m.IsMoveFamily f (fun _ => false) K ∧ K ∅ = unknot ∧
        ∀ S, S ≠ ∅ → ¬ (K S).IsotopicB unknot := by
  obtain ⟨k, hk, hcap⟩ := exists_isotopic_isRightCapped leftTrefoil
  obtain ⟨η₀, hη₀, hwin⟩ := hcap.exists_window (k.contDiff 0).continuous (k.periodic 0)
  obtain ⟨M₀, hM₀⟩ := (Function.Periodic.isBounded_of_continuous (k.periodic 0) (by positivity)
    (k.contDiff 0).continuous).exists_norm_le
  have h : IsWindowed (min η₀ (1 / 2)) (max M₀ 1) k :=
    ⟨fun t ht => hwin t (ht.imp (lt_of_le_of_lt (neg_le_neg (min_le_left _ _)))
        (lt_of_le_of_lt (neg_le_neg (min_le_left _ _)))),
      fun t => (hM₀ _ ⟨t, rfl⟩).trans (le_max_left _ _), lt_min hη₀ one_half_pos,
      (min_le_right _ _).trans_lt one_half_lt_one, le_max_right _ _⟩
  have hleft := hcap.swap
  obtain ⟨kk, -, hkk⟩ := exists_isSumPosition_of_capped k k.swapSides hcap hleft
  obtain ⟨-, -, hkk₂, hkk₁⟩ := id hkk
  have hk' : k.swapSides.IsotopicB leftTrefoil := k.isotopic_swapSides.trans hk
  let K : Finset (Fin 2) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    fun S => if 0 ∈ S then (if 1 ∈ S then kk else k) else (if 1 ∈ S then k.swapSides else unknot)
  refine ⟨move h, place, K, isMoveFamily h K fun S => ?_, by simp [K], fun S hS hu => ?_⟩
  · by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
      simp only [K, h0, h1, if_true, if_false]
    · exact ⟨hkk₁, hkk₂⟩
    · exact ⟨fun _ _ => rfl, fun t ht => by rw [swapSides_unknot]; exact hcap.eq_circle ht⟩
    · exact ⟨fun t ht => hleft.eq_circle ht, fun _ _ => rfl⟩
    · exact ⟨fun _ _ => rfl, fun t _ => (swapSides_unknot t).symm⟩
  · by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
      simp only [K, h0, h1, if_true, if_false] at hu
    · exact IsConnectedSum.not_isotopic_unknot_of_leftTrefoil
        (⟨k, k.swapSides, kk, hk, hk', Link.IsotopicB.refl kk, hkk⟩ :
          IsConnectedSum leftTrefoil leftTrefoil kk) hu
    · exact not_isotopic_leftTrefoil_unknot (hk.symm.trans hu)
    · exact not_isotopic_leftTrefoil_unknot (hk'.symm.trans hu)
    · exact hS (Finset.eq_empty_of_forall_notMem fun i => by fin_cases i <;> assumption)

end Knot.LocalMove
