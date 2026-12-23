/-
Fillings continued by rays over the outside of counterclockwise segments.
-/
import Canon.Lemmas.Braid.PolyAngle
import Canon.Lemmas.Knot.Filling.Sheet

/-!
# Rays beyond counterclockwise segments

Segments that run counterclockwise about the axis are continued by outward rays: over `t X` for
`t ≥ 1` lies the point at the height of `X` whose fourth coordinate is `-log t`.  A filling
together with these rays is a sheet over the plane except at finitely many points.

* `Knot.Filling.rays`, `Knot.Filling.rayPoint`: the rays, and their points over a point of the
  plane in terms of the strands.
* `Knot.Filling.IsFilling.sheetAt_union_rays`: the regular points.
* `Knot.Filling.exists_sections`: over a point with regular points only, a proper sheet consists
  of sections.
-/

open Topology PolyLink Filter Set Braid
open scoped Real

noncomputable section

namespace Knot.Filling

/-- The point of `ℝ³` from which the ray through `x` starts. -/
def back (x : ℂ × ℂ) : R3 := drop ((Real.exp x.2.im : ℂ) * x.1, x.2)

/-- The outward rays from the points of `K`: over `t X`, `t ≥ 1`, the height of `X` and the
fourth coordinate `-log t`. -/
def rays (K : Set R3) : Set (ℂ × ℂ) := {x | x.2.im ≤ 0 ∧ back x ∈ K}

theorem continuous_back : Continuous back := by
  unfold back
  have := continuous_drop
  fun_prop

theorem isClosed_rays {K : Set R3} (hK : IsClosed K) : IsClosed (rays K) :=
  (isClosed_le (f := fun x : ℂ × ℂ => x.2.im) (by fun_prop) continuous_const).inter
    (hK.preimage continuous_back)

@[simp] theorem proj_back (x : ℂ × ℂ) : proj (back x) = (Real.exp x.2.im : ℂ) * x.1 := by
  apply Complex.ext <;> simp [back, proj]

/-- A point with vanishing fourth coordinate starts its ray. -/
theorem back_of_im_eq_zero {x : ℂ × ℂ} (h : x.2.im = 0) : back x = drop x := by
  apply ext3 <;> simp [back, h]

/-- The rays over a bounded part of the plane form a compact set if they avoid the axis. -/
theorem isCompact_rays_inter {K : Set R3} (hK : IsCompact K) (hoff : ∀ X ∈ K, proj X ≠ 0) (M : ℝ) :
    IsCompact (rays K ∩ {x | ‖x.1‖ ≤ M}) := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_rays hK.isClosed).inter (isClosed_le (by fun_prop) continuous_const)) ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [rays]
  obtain ⟨X₀, hX₀, hmin⟩ := hK.exists_isMinOn hne continuous_proj.norm.continuousOn
  obtain ⟨Z, hZ⟩ := (hK.image (f := fun X : R3 => |X 2|) (by fun_prop)).bddAbove
  have hc : 0 < ‖proj X₀‖ := norm_pos_iff.2 (hoff X₀ hX₀)
  refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ))
    (r := max M (Z + |Real.log (‖proj X₀‖ / max M 1)|))).subset fun x ⟨⟨him, hx⟩, hM⟩ => ?_
  simp only [mem_ofPred_eq] at hM
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  refine max_le_max hM ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_))
  · exact hZ ⟨back x, hx, by simp [back]⟩
  · rw [abs_of_nonpos him]
    refine le_trans ?_ (neg_le_abs _)
    have h1 : ‖proj X₀‖ ≤ Real.exp x.2.im * max M 1 := (hmin hx).trans <| by
      show ‖proj (back x)‖ ≤ _
      rw [proj_back, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM.trans (le_max_left _ _)) (Real.exp_pos _).le
    rw [neg_le_neg_iff, Real.log_le_iff_le_exp (by positivity)]
    exact (div_le_iff₀ (by positivity)).2 h1

/-! ### Proper sheets -/

/-- The points of `T` over `w`. -/
def fibre (T : Set (ℂ × ℂ)) (w : ℂ) : Set ℂ := {p | (w, p) ∈ T}

/-- Near `w₀` all points of a proper set are in a given neighbourhood of those over `w₀`. -/
theorem eventually_fibre_subset {T : Set (ℂ × ℂ)}
    (hT : ∀ M, IsCompact (T ∩ {x | ‖x.1‖ ≤ M})) {w₀ : ℂ} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (h : ∀ p ∈ fibre T w₀, (w₀, p) ∈ O) :
    ∀ᶠ w in 𝓝 w₀, ∀ p ∈ fibre T w, (w, p) ∈ O := by
  have hC := ((hT (‖w₀‖ + 1)).diff hO).image continuous_fst
  have hball : ∀ᶠ w in 𝓝 w₀, ‖w‖ < ‖w₀‖ + 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  have hnot : w₀ ∉ Prod.fst '' ((T ∩ {x | ‖x.1‖ ≤ ‖w₀‖ + 1}) \ O) := by
    rintro ⟨⟨w, p⟩, ⟨⟨hp, -⟩, hpO⟩, rfl⟩
    exact hpO (h p hp)
  filter_upwards [hball, hC.isClosed.isOpen_compl.mem_nhds hnot] with w hw hwC p hp
  by_contra hpO
  exact hwC ⟨(w, p), ⟨⟨hp, hw.le⟩, hpO⟩, rfl⟩

/-- Isolated points of a proper set over one point are finitely many. -/
theorem finite_fibre {T : Set (ℂ × ℂ)} (hT : ∀ M, IsCompact (T ∩ {x | ‖x.1‖ ≤ M})) {w₀ : ℂ}
    (hiso : ∀ p ∈ fibre T w₀, ∃ N ∈ 𝓝 (w₀, p), ∀ p', (w₀, p') ∈ T → (w₀, p') ∈ N → p' = p) :
    (fibre T w₀).Finite := by
  have hsub : fibre T w₀ = Prod.snd '' (T ∩ {x | ‖x.1‖ ≤ ‖w₀‖} ∩ {x | x.1 = w₀}) := by
    ext p
    refine ⟨fun hp => ⟨(w₀, p), ⟨⟨hp, le_refl ‖w₀‖⟩, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨⟨w, p⟩, ⟨⟨hp, -⟩, rfl⟩, rfl⟩
    exact hp
  have hc : IsCompact (fibre T w₀) := hsub ▸
    (((hT ‖w₀‖).inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd)
  refine hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_)
  obtain ⟨N, hN, hu⟩ := hiso p hp
  obtain ⟨N', hN'N, hN'o, hpN'⟩ := mem_nhds_iff.1 hN
  refine ⟨Prod.mk w₀ ⁻¹' N', hN'o.preimage (Continuous.prodMk_right w₀), ?_⟩
  ext p'
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ => hu p' h2 (hN'N h1), fun e => e ▸ ⟨hpN', hp⟩⟩

/-- **Sections.**  Over a point all whose points are points of sheets a proper set consists of
finitely many continuous sections. -/
theorem exists_sections {T : Set (ℂ × ℂ)} (hT : ∀ M, IsCompact (T ∩ {x | ‖x.1‖ ≤ M})) {w₀ : ℂ}
    (h : ∀ p ∈ fibre T w₀, SheetAt T (w₀, p) Set.univ) :
    ∃ k, ∃ N ∈ 𝓝 w₀, ∃ e : Fin k → ℂ → ℂ, (∀ a, ContinuousOn (e a) N) ∧
      ∀ w ∈ N, Function.Injective (e · w) ∧ range (e · w) = fibre T w := by
  have hfin : (fibre T w₀).Finite := finite_fibre hT fun p hp => by
    obtain ⟨N, hN, hu⟩ := (h p hp).exists_injective
    exact ⟨N, hN, fun p' hp' hpN' => hu _ _ _ hp' hpN' hp (mem_of_mem_nhds hN)⟩
  obtain ⟨k, f, hf, hrange⟩ := hfin.fin_param
  have hmem : ∀ a, f a ∈ fibre T w₀ := fun a => hrange ▸ mem_range_self a
  choose σ U hU N hN hσ hσ0 hS using fun a => h (f a) (hmem a)
  obtain ⟨η, hη, hsep⟩ : ∃ η > 0, ∀ a b, a ≠ b → 2 * η < dist (f a) (f b) := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ a b, a ≠ b → 2 * η < dist (f a) (f b) := by
      refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun η h => absurd hab h
      have hd : (0 : ℝ) < dist (f a) (f b) := dist_pos.2 fun e => hab (hf e)
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos hd))] with η hη _
      linarith
    obtain ⟨η, h1, h2⟩ :=
      ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and this).exists
    exact ⟨η, h1, h2⟩
  have hUN : ∀ a, ∃ O : Set (ℂ × ℂ), IsOpen O ∧ (w₀, f a) ∈ O ∧
      O ⊆ U a ×ˢ (N a ∩ Metric.ball (f a) η) := fun a => by
    obtain ⟨O, hO1, hO2, hO3⟩ := mem_nhds_iff.1 (prod_mem_nhds (hU a)
      (inter_mem (hN a) (Metric.ball_mem_nhds (f a) hη)))
    exact ⟨O, hO2, hO3, hO1⟩
  choose O hOo hOx hOsub using hUN
  have hsub := eventually_fibre_subset hT (isOpen_iUnion hOo) fun p hp => by
    obtain ⟨a, rfl⟩ := (hrange.symm ▸ hp : p ∈ range f)
    exact mem_iUnion.2 ⟨a, hOx a⟩
  have hcont : ∀ a, ∀ᶠ w in 𝓝 w₀, σ a w ∈ N a ∩ Metric.ball (f a) η := fun a => by
    have hc : ContinuousAt (σ a) w₀ := ((hσ a).mono fun w hw => ⟨hw, trivial⟩).continuousAt (hU a)
    exact hc.preimage_mem_nhds (by rw [hσ0 a]; exact inter_mem (hN a) (Metric.ball_mem_nhds _ hη))
  obtain ⟨W, hW, hWall⟩ := eventually_iff_exists_mem.1 (hsub.and ((eventually_all.2 hcont).and
    (eventually_all.2 fun a => eventually_mem_set.2 (hU a))))
  refine ⟨k, W, hW, σ, fun a => (hσ a).mono fun w hw => ⟨(hWall w hw).2.2 a, trivial⟩,
    fun w hw => ⟨fun a b hab => ?_, ?_⟩⟩
  · by_contra hne
    have h1 : dist (σ a w) (f a) < η := ((hWall w hw).2.1 a).2
    have h2 : dist (σ b w) (f b) < η := ((hWall w hw).2.1 b).2
    simp only at hab
    rw [← hab] at h2
    linarith [hsep a b hne, dist_triangle_left (f a) (f b) (σ a w)]
  · ext p
    constructor
    · rintro ⟨a, rfl⟩
      exact (hS a w ((hWall w hw).2.2 a) _ ((hWall w hw).2.1 a).1).2 ⟨trivial, rfl⟩
    · intro hp
      obtain ⟨a, ha⟩ := mem_iUnion.1 ((hWall w hw).1 p hp)
      exact ⟨a, ((hS a w ((hWall w hw).2.2 a) p (hOsub a ha).2.1).1 hp).2.symm⟩

/-- A sheet may be described by any part of the plane that is the same near its point. -/
theorem SheetAt.congr_domain {S : Set (ℂ × ℂ)} {x : ℂ × ℂ} {H H' : Set ℂ} (h : SheetAt S x H)
    (heq : ∀ᶠ w in 𝓝 x.1, w ∈ H ↔ w ∈ H') : SheetAt S x H' := by
  obtain ⟨σ, U, hU, N, hN, hσ, hx, hS⟩ := h
  refine ⟨σ, U ∩ {w | w ∈ H ↔ w ∈ H'}, inter_mem hU heq, N, hN,
    hσ.mono fun w hw => ⟨hw.1.1, hw.1.2.2 hw.2⟩, hx, fun w hw p hp => ?_⟩
  rw [hS w hw.1 p hp, (show w ∈ H ↔ w ∈ H' from hw.2)]

/-! ### The rays in terms of the strands -/

/-- The branch near the direction `θ₀` of the angle of a point of the plane. -/
def angleNear (θ₀ : ℝ) (w : ℂ) : ℝ := θ₀ + Complex.arg (w * Complex.exp (-(θ₀ * Complex.I)))

theorem polar_angleNear (θ₀ : ℝ) (w : ℂ) :
    w = ‖w‖ * Complex.exp (angleNear θ₀ w * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (w * Complex.exp (-(θ₀ * Complex.I)))
  have h1 : ‖w * Complex.exp (-(θ₀ * Complex.I))‖ = ‖w‖ := by
    rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [h1] at h
  simp only [angleNear]
  push_cast
  rw [add_mul, Complex.exp_add, ← mul_assoc, mul_comm (‖w‖ : ℂ) _, mul_assoc, h, mul_comm w,
    ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem angleNear_of_polar (θ₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ}
    (hθ : θ - θ₀ ∈ Ioc (-π) π) : angleNear θ₀ (ρ * Complex.exp (θ * Complex.I)) = θ := by
  rw [angleNear, mul_assoc, ← Complex.exp_add, ← neg_mul, ← add_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_add, ← sub_eq_add_neg, Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2 ⟨hθ.1, by linarith [hθ.2]⟩, add_sub_cancel]

theorem continuousAt_angleNear {θ₀ : ℝ} {w : ℂ}
    (hw : w * Complex.exp (-(θ₀ * Complex.I)) ∈ Complex.slitPlane) :
    ContinuousAt (angleNear θ₀) w :=
  continuousAt_const.add ((Complex.continuousAt_arg hw).comp
    (f := fun w => w * Complex.exp (-(θ₀ * Complex.I))) (by fun_prop))

variable {m : ℕ} {K : Set R3} {r z : Fin (m + 1) → ℝ → ℝ}

/-- The point of the ray of the strand `a` over `w`, for the angle of `w` near `θ₀`; it is a
point of the rays when its fourth coordinate is not positive. -/
def rayPoint (r z : Fin (m + 1) → ℝ → ℝ) (a : Fin (m + 1)) (θ₀ : ℝ) (w : ℂ) : ℂ :=
  (z a (angleNear θ₀ w) : ℂ) +
    ((Real.log (r a (angleNear θ₀ w)) - Real.log ‖w‖ : ℝ) : ℂ) * Complex.I

@[simp] theorem rayPoint_re (a : Fin (m + 1)) (θ₀ : ℝ) (w : ℂ) :
    (rayPoint r z a θ₀ w).re = z a (angleNear θ₀ w) := by simp [rayPoint]

@[simp] theorem rayPoint_im (a : Fin (m + 1)) (θ₀ : ℝ) (w : ℂ) :
    (rayPoint r z a θ₀ w).im = Real.log (r a (angleNear θ₀ w)) - Real.log ‖w‖ := by simp [rayPoint]

theorem cyl_eq_drop (ρ ζ θ : ℝ) :
    ClosedBraid.cyl (ρ, ζ) θ = drop ((ρ : ℂ) * Complex.exp (θ * Complex.I), (ζ : ℂ)) := by
  apply ext3
  · simp [ClosedBraid.cyl, Complex.exp_ofReal_mul_I_re]
  · simp [ClosedBraid.cyl, Complex.exp_ofReal_mul_I_im]
  · simp [ClosedBraid.cyl]

/-- The point from which a ray starts, in polar form. -/
theorem back_eq_cyl (θ₀ : ℝ) (w p : ℂ) :
    back (w, p) = ClosedBraid.cyl (Real.exp p.im * ‖w‖, p.re) (angleNear θ₀ w) := by
  rw [cyl_eq_drop, back]
  conv_lhs => rw [polar_angleNear θ₀ w]
  apply ext3 <;> simp [mul_assoc]

/-- The point from which the ray of a strand starts is the point of the strand. -/
theorem back_rayPoint (h : IsStrands K r z) (a : Fin (m + 1)) (θ₀ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    back (w, rayPoint r z a θ₀ w) =
      ClosedBraid.cyl (r a (angleNear θ₀ w), z a (angleNear θ₀ w)) (angleNear θ₀ w) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [back_eq_cyl θ₀ w, rayPoint_re, rayPoint_im, ← Real.log_div (h.radius_pos a _).ne' hn.ne',
    Real.exp_log (div_pos (h.radius_pos a _) hn), div_mul_cancel₀ _ hn.ne']

/-- The strands lie in their point set. -/
theorem back_rayPoint_mem (h : IsStrands K r z) (a : Fin (m + 1)) (θ₀ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    back (w, rayPoint r z a θ₀ w) ∈ K := by
  rw [back_rayPoint h a θ₀ hw]
  exact (h.mem_iff _ _ _ (h.radius_pos a _)).2 ⟨a, rfl, rfl⟩

/-- The points of the rays over a point off the axis. -/
theorem mem_rays_iff (h : IsStrands K r z) (θ₀ : ℝ) {w : ℂ} (hw : w ≠ 0) (p : ℂ) :
    (w, p) ∈ rays K ↔ p.im ≤ 0 ∧ ∃ a, p = rayPoint r z a θ₀ w := by
  refine and_congr_right fun _ => ?_
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [back_eq_cyl θ₀ w p, h.mem_iff _ _ _ (by positivity)]
  refine exists_congr fun a => ⟨fun ha => Complex.ext ?_ ?_, fun ha => ?_⟩
  · rw [rayPoint_re, ha.2]
  · rw [rayPoint_im, ha.1, Real.log_mul (Real.exp_pos _).ne' hn.ne', Real.log_exp,
      add_sub_cancel_right]
  · refine ⟨?_, by rw [ha, rayPoint_re]⟩
    rw [ha, rayPoint_im, ← Real.log_div (h.radius_pos a _).ne' hn.ne',
      Real.exp_log (div_pos (h.radius_pos a _) hn), div_mul_cancel₀ _ hn.ne']

/-- The points of the rays over one point of the plane are distinct for different strands. -/
theorem rayPoint_injective (h : IsStrands K r z) (θ₀ : ℝ) (w : ℂ) :
    Function.Injective fun a => rayPoint r z a θ₀ w := fun a b hab => by
  refine h.injective (angleNear θ₀ w) a b ?_ ?_
  · have := congrArg Complex.im hab
    simp only [rayPoint_im, sub_left_inj] at this
    exact Real.log_injOn_pos (h.radius_pos a _) (h.radius_pos b _) this
  · simpa using congrArg Complex.re hab

theorem continuousAt_rayPoint (h : IsStrands K r z) (a : Fin (m + 1)) {θ₀ : ℝ} {w : ℂ}
    (hw : w * Complex.exp (-(θ₀ * Complex.I)) ∈ Complex.slitPlane) :
    ContinuousAt (rayPoint r z a θ₀) w := by
  have hne : w ≠ 0 := fun e => Complex.slitPlane_ne_zero hw (by rw [e, zero_mul])
  have hθ := continuousAt_angleNear hw
  refine ((Complex.continuous_ofReal.continuousAt).comp
    ((h.continuous_height a).continuousAt.comp hθ)).add
    (((Complex.continuous_ofReal.continuousAt).comp ?_).mul continuousAt_const)
  exact (((h.continuous_radius a).continuousAt.comp hθ).log (h.radius_pos a _).ne').sub
    (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hne))

/-- Rotated back by its own angle, a point is on the positive axis. -/
theorem mul_exp_mem_slitPlane {θ₀ ρ : ℝ} (hρ : 0 < ρ) :
    (ρ * Complex.exp (θ₀ * Complex.I)) * Complex.exp (-(θ₀ * Complex.I)) ∈ Complex.slitPlane := by
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  exact Complex.ofReal_mem_slitPlane.2 hρ

/-- **The rays are sheets**, on the part of the plane beyond their starts. -/
theorem sheetAt_rays (h : IsStrands K r z) (a : Fin (m + 1)) {θ₀ ρ : ℝ} (hρ : 0 < ρ) :
    SheetAt (rays K) (ρ * Complex.exp (θ₀ * Complex.I),
        rayPoint r z a θ₀ (ρ * Complex.exp (θ₀ * Complex.I)))
      {w | (rayPoint r z a θ₀ w).im ≤ 0} := by
  set w₀ : ℂ := ρ * Complex.exp (θ₀ * Complex.I) with hw₀
  have hslit : ∀ᶠ w in 𝓝 w₀, w * Complex.exp (-(θ₀ * Complex.I)) ∈ Complex.slitPlane :=
    ((by fun_prop : Continuous fun w : ℂ => w * Complex.exp (-(θ₀ * Complex.I))).continuousAt
      ).preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (mul_exp_mem_slitPlane hρ))
  set F := fun b => rayPoint r z b θ₀ with hF
  have hFc : ∀ b, ContinuousAt (F b) w₀ := fun b =>
    continuousAt_rayPoint h b (mul_exp_mem_slitPlane hρ)
  have hne : ∀ b, b ≠ a → ∀ᶠ y in 𝓝 (w₀, F a w₀), F b y.1 ≠ y.2 := fun b hb => by
    have h1 : ContinuousAt (fun y : ℂ × ℂ => F b y.1 - y.2) (w₀, F a w₀) :=
      ((hFc b).comp (f := Prod.fst) (x := (w₀, F a w₀)) continuousAt_fst).sub continuousAt_snd
    have h2 := h1.eventually_ne (show F b w₀ - F a w₀ ≠ 0 from
      sub_ne_zero.2 fun e => hb (rayPoint_injective h θ₀ w₀ e))
    exact h2.mono fun y hy => sub_ne_zero.1 hy
  obtain ⟨U, hU, N, hN, hsub⟩ := exists_prod_subset
    (eventually_all.2 fun b => eventually_imp_distrib_left.2 (hne b))
  refine ⟨F a, U ∩ {w | w * Complex.exp (-(θ₀ * Complex.I)) ∈ Complex.slitPlane},
    inter_mem hU hslit, N, hN,
    fun w hw => (continuousAt_rayPoint h a hw.1.2).continuousWithinAt, rfl, fun w hw p hp => ?_⟩
  have hw0 : w ≠ 0 := fun e => Complex.slitPlane_ne_zero hw.2 (by rw [e, zero_mul])
  rw [mem_rays_iff h θ₀ hw0]
  refine ⟨fun ⟨him, b, hb⟩ => ?_, fun ⟨him, hb⟩ => ⟨hb ▸ him, a, hb⟩⟩
  have hba : b = a := by
    by_contra hne'
    exact hsub (mk_mem_prod hw.1 hp) b hne' hb.symm
  subst hba
  refine ⟨?_, hb⟩
  show (rayPoint r z b θ₀ w).im ≤ 0
  rw [← hb]
  exact him

/-! ### Regular points -/

variable {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)}

/-- The segments other than a given one stay away from its inner points. -/
theorem eventually_mem_segment (hE : E.Finite)
    (hopen : ∀ e ∈ E, ∀ e' ∈ E, ∀ X ∈ openSegment ℝ e.1 e.2, X ∈ segment ℝ e'.1 e'.2 → e' = e)
    {e : R3 × R3} (he : e ∈ E) {X : R3} (hX : X ∈ openSegment ℝ e.1 e.2) :
    ∀ᶠ Y in 𝓝 X, Y ∈ carrier E → Y ∈ segment ℝ e.1 e.2 := by
  have hclosed : IsClosed (carrier (E \ {e})) :=
    (isCompact_carrier hE.sdiff).isClosed
  have hXn : X ∉ carrier (E \ {e}) := fun h => by
    obtain ⟨e', he', hXe'⟩ := mem_carrier.1 h
    exact he'.2 (hopen e he e' he'.1 X hX hXe')
  filter_upwards [hclosed.isOpen_compl.mem_nhds hXn] with Y hY hYc
  obtain ⟨e', he', hYe'⟩ := mem_carrier.1 hYc
  by_contra hne
  exact hY (mem_carrier.2 ⟨e', ⟨he', fun h => hne (h ▸ hYe')⟩, hYe'⟩)

/-- The signed area along a ray through a point of the line. -/
theorem area2_mul {A B Y P : R3} (hY : area2 A B Y = 0) {t : ℝ} (h0 : P 0 = t * Y 0)
    (h1 : P 1 = t * Y 1) : area2 A B P = (1 - t) * cross2 A B := by
  simp only [area2, cross2] at hY ⊢
  rw [h0, h1]
  linear_combination t * hY

/-- A point of a segment is on its line. -/
theorem area2_eq_zero_of_mem_segment {A B Y : R3} (hY : Y ∈ segment ℝ A B) : area2 A B Y = 0 := by
  obtain ⟨s, -, -, rfl⟩ := mem_segment_iff.1 hY
  simp [area2]
  ring

/-- The side of a segment on which a point lies whose ray starts on the segment. -/
theorem area2_drop_of_back_mem {A B : R3} {x : ℂ × ℂ} (hx : back x ∈ segment ℝ A B) :
    area2 A B (drop (x.1, 0)) = (1 - Real.exp (-x.2.im)) * cross2 A B := by
  refine area2_mul (area2_eq_zero_of_mem_segment hx) ?_ ?_ <;>
    simp [back, Real.exp_neg, Complex.exp_ofReal_re]

/-- The sides of a segment in terms of the ray of its strand. -/
theorem eventually_area2_rayPoint (h : IsStrands (carrier E) r z) (hE : E.Finite)
    (hopen : ∀ e ∈ E, ∀ e' ∈ E, ∀ X ∈ openSegment ℝ e.1 e.2, X ∈ segment ℝ e'.1 e'.2 → e' = e)
    {e : R3 × R3} (he : e ∈ E) {a : Fin (m + 1)} {θ₀ : ℝ}
    (hX : ClosedBraid.cyl (r a θ₀, z a θ₀) θ₀ ∈ openSegment ℝ e.1 e.2) :
    ∀ᶠ w in 𝓝 ((r a θ₀ : ℂ) * Complex.exp (θ₀ * Complex.I)),
      area2 e.1 e.2 (drop (w, 0)) =
        (1 - Real.exp (-(rayPoint r z a θ₀ w).im)) * cross2 e.1 e.2 := by
  set w₀ : ℂ := (r a θ₀ : ℂ) * Complex.exp (θ₀ * Complex.I) with hw₀
  have hr := h.radius_pos a θ₀
  have hθ₀ : angleNear θ₀ w₀ = θ₀ :=
    angleNear_of_polar θ₀ hr (by simp [Real.pi_pos, Real.pi_pos.le])
  have hw0 : w₀ ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  have hYc : ContinuousAt (fun w => back (w, rayPoint r z a θ₀ w)) w₀ :=
    continuous_back.continuousAt.comp (f := fun w => (w, rayPoint r z a θ₀ w))
      (continuousAt_id.prodMk (continuousAt_rayPoint h a (mul_exp_mem_slitPlane hr)))
  have hnear := hYc.eventually (show ∀ᶠ Z in 𝓝 (back (w₀, rayPoint r z a θ₀ w₀)),
      Z ∈ carrier E → Z ∈ segment ℝ e.1 e.2 by
    rw [back_rayPoint h a θ₀ hw0, hθ₀]
    exact eventually_mem_segment hE hopen he hX)
  filter_upwards [hnear, isOpen_ne.mem_nhds hw0] with w hw hwne
  exact area2_drop_of_back_mem (x := (w, rayPoint r z a θ₀ w))
    (hw (back_rayPoint_mem h a θ₀ hwne))

/-- Off the rays nothing lies over the axis. -/
theorem fst_ne_zero_of_mem_rays (hoff : ∀ X ∈ K, proj X ≠ 0) {x : ℂ × ℂ} (hx : x ∈ rays K) :
    x.1 ≠ 0 := fun e => hoff _ hx.2 (by simp [e])

/-- A filling and its rays over bounded parts of the plane are compact. -/
theorem IsFilling.isCompact_union_rays (hS : IsFilling E S)
    (hoff : ∀ X ∈ carrier E, proj X ≠ 0) (M : ℝ) :
    IsCompact ((S ∪ rays (carrier E)) ∩ {x | ‖x.1‖ ≤ M}) := by
  rw [union_inter_distrib_right]
  exact (hS.isCompact.inter_right (isClosed_le (by fun_prop) continuous_const)).union
    (isCompact_rays_inter (isCompact_carrier hS.finite) hoff M)

/-- A point of the rays is the point of a strand. -/
theorem exists_rayPoint (h : IsStrands (carrier E) r z) (hoff : ∀ X ∈ carrier E, proj X ≠ 0)
    {x : ℂ × ℂ} (hx : x ∈ rays (carrier E)) :
    ∃ (a : Fin (m + 1)) (θ₀ ρ : ℝ), 0 < ρ ∧ x.1 = ρ * Complex.exp (θ₀ * Complex.I) ∧
      x.2 = rayPoint r z a θ₀ x.1 := by
  have hx0 := fst_ne_zero_of_mem_rays hoff hx
  obtain ⟨-, a, ha⟩ := (mem_rays_iff h x.1.arg hx0 x.2).1 hx
  exact ⟨a, x.1.arg, ‖x.1‖, norm_pos_iff.2 hx0, (Complex.norm_mul_exp_arg_mul_I x.1).symm, ha⟩

/-- **Regular points.**  A filling with the rays is a sheet over the plane at every point that is
neither one of the finitely many branch points nor a vertex. -/
theorem IsFilling.sheetAt_union_rays (hS : IsFilling E S) (h : IsStrands (carrier E) r z)
    (hpos : ∀ e ∈ E, 0 < cross2 e.1 e.2) (hoff : ∀ X ∈ carrier E, proj X ≠ 0)
    (hopen : ∀ e ∈ E, ∀ e' ∈ E, ∀ X ∈ openSegment ℝ e.1 e.2, X ∈ segment ℝ e'.1 e'.2 → e' = e)
    {x : ℂ × ℂ} (hx : x ∈ S ∪ rays (carrier E))
    (hbr : x ∈ S → 0 < x.2.im → SheetAt S x Set.univ)
    (hvert : x.2.im = 0 → ∀ e ∈ E, drop x ≠ e.1 ∧ drop x ≠ e.2) :
    SheetAt (S ∪ rays (carrier E)) x Set.univ := by
  have him : Continuous fun y : ℂ × ℂ => y.2.im := by fun_prop
  rcases lt_trichotomy x.2.im 0 with hneg | h0 | hp
  · have hxR : x ∈ rays (carrier E) :=
      hx.resolve_left fun hxS => absurd (hS.im_nonneg x hxS) (not_le.2 hneg)
    obtain ⟨a, θ₀, ρ, hρ, hx1, hx2⟩ := exists_rayPoint h hoff hxR
    have hsheet := sheetAt_rays h a hρ (θ₀ := θ₀)
    rw [← hx1, ← hx2] at hsheet
    refine (hsheet.congr_domain ?_).congr ?_
    · have hc := continuousAt_rayPoint h a (θ₀ := θ₀) (w := x.1)
        (by rw [hx1]; exact mul_exp_mem_slitPlane hρ)
      filter_upwards [(Complex.continuous_im.continuousAt.comp hc).eventually
        (gt_mem_nhds (show (rayPoint r z a θ₀ x.1).im < 0 by rwa [← hx2]))] with w hw
      simpa using hw.le
    · filter_upwards [him.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
      exact ⟨Or.inr, fun hy' => hy'.resolve_left fun hyS =>
        absurd (hS.im_nonneg y hyS) (not_le.2 hy)⟩
  · obtain ⟨X, hXc, rfl⟩ : ∃ X ∈ carrier E, lift X = x := by
      refine ⟨drop x, ?_, lift_drop h0⟩
      rcases hx with hxS | hxR
      · exact hS.drop_mem hxS h0
      · rw [← back_of_im_eq_zero h0]
        exact hxR.2
    obtain ⟨e, he, hXe⟩ := mem_carrier.1 hXc
    have hXo : X ∈ openSegment ℝ e.1 e.2 := by
      have hv := hvert h0 e he
      rw [drop_lift] at hv
      exact mem_openSegment_of_ne_left_right hv.1.symm hv.2.symm hXe
    have hw0 : (lift X).1 ≠ 0 := hoff X hXc
    set θ₀ := (lift X).1.arg
    obtain ⟨a, hra, hza⟩ := (h.mem_iff θ₀ ‖(lift X).1‖ (X 2) (norm_pos_iff.2 hw0)).1 (by
      rw [cyl_eq_drop, Complex.norm_mul_exp_arg_mul_I]
      exact (drop_lift X).symm ▸ hXc)
    have hcyl : ClosedBraid.cyl (r a θ₀, z a θ₀) θ₀ = X := by
      rw [hra, hza, cyl_eq_drop, Complex.norm_mul_exp_arg_mul_I]
      exact drop_lift X
    have hw₀ : (r a θ₀ : ℂ) * Complex.exp (θ₀ * Complex.I) = (lift X).1 := by
      rw [hra, Complex.norm_mul_exp_arg_mul_I]
    have hr := h.radius_pos a θ₀
    have hF0 : rayPoint r z a θ₀ (lift X).1 = (lift X).2 := by
      have hang : angleNear θ₀ (lift X).1 = θ₀ := by
        rw [← hw₀, angleNear_of_polar θ₀ hr (by simp [Real.pi_pos, Real.pi_pos.le])]
      refine Complex.ext ?_ ?_
      · rw [rayPoint_re, hang, hza, lift_snd_re]
      · rw [rayPoint_im, hang, hra, sub_self, lift_snd_im]
    have hsheet := sheetAt_rays h a hr (θ₀ := θ₀)
    rw [hw₀, hF0] at hsheet
    have harea := eventually_area2_rayPoint h hS.finite hopen he (hcyl.symm ▸ hXo)
    rw [hw₀] at harea
    have hc0 := hpos e he
    have hcont : Continuous fun w : ℂ => area2 e.1 e.2 (drop (w, 0)) := by
      simp only [area2, drop_zero, drop_one]
      fun_prop
    have hR := hsheet.congr_domain (H' := {w | area2 e.1 e.2 (drop (w, 0)) ≤ 0}) <| by
      filter_upwards [harea] with w hw
      simp only [hw]
      constructor
      · intro hle
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (Real.one_le_exp (neg_nonneg.2 hle))) hc0.le
      · intro hle
        by_contra hgt
        exact absurd hle (not_le.2 (mul_pos
          (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (not_le.1 hgt)))) hc0))
    have hL := hS.edge e he X hXo
    refine hL.union hR (isClosed_le continuous_const hcont) (isClosed_le hcont continuous_const)
      (Eventually.of_forall fun w => le_total (0 : ℝ) (area2 e.1 e.2 (drop (w, 0)))) ?_
    obtain ⟨σ, U, hU, N, hN, -, -, hσ⟩ := hL
    obtain ⟨τ, U', hU', N', hN', -, -, hτ⟩ := hsheet
    have hFc : ContinuousAt (rayPoint r z a θ₀) (lift X).1 :=
      continuousAt_rayPoint h a (hw₀ ▸ mul_exp_mem_slitPlane hr)
    have hFN : ∀ᶠ w in 𝓝 (lift X).1, rayPoint r z a θ₀ w ∈ N ∩ N' :=
      hFc.preimage_mem_nhds (by rw [hF0]; exact inter_mem hN hN')
    have hw0' : ∀ᶠ w in 𝓝 (lift X).1, w ≠ 0 := isOpen_ne.mem_nhds hw0
    filter_upwards [prod_mem_nhds (inter_mem (inter_mem hU hU') (inter_mem harea
      (inter_mem hFN hw0'))) (inter_mem hN hN')] with y hy hyH
    obtain ⟨⟨⟨hyU, hyU'⟩, hya, hyF, hy0⟩, hyN, hyN'⟩ := hy
    have hF : (rayPoint r z a θ₀ y.1).im = 0 := by
      have he0 : area2 e.1 e.2 (drop (y.1, 0)) = 0 := le_antisymm hyH.2 hyH.1
      rw [hya] at he0
      have := Real.exp_eq_one_iff _ |>.1
        (sub_eq_zero.1 ((mul_eq_zero.1 he0).resolve_right hc0.ne')).symm
      linarith
    have hFR : (y.1, rayPoint r z a θ₀ y.1) ∈ rays (carrier E) :=
      (mem_rays_iff h θ₀ hy0 _).2 ⟨hF.le, a, rfl⟩
    have hFS : (y.1, rayPoint r z a θ₀ y.1) ∈ S := by
      have h1 : back (y.1, rayPoint r z a θ₀ y.1) ∈ carrier E := hFR.2
      rw [back_of_im_eq_zero (x := (y.1, rayPoint r z a θ₀ y.1)) hF] at h1
      have := hS.lift_mem h1
      rwa [lift_drop hF] at this
    have hσF := ((hσ y.1 hyU _ hyF.1).1 hFS).2
    have hτF := ((hτ y.1 hyU' _ hyF.2).1 hFR).2
    have hF' : y.1 ∈ {w | (rayPoint r z a θ₀ w).im ≤ 0} := hF.le
    rw [show y = (y.1, y.2) from rfl, hσ y.1 hyU _ hyN, hτ y.1 hyU' _ hyN', ← hσF, ← hτF]
    exact and_congr_left fun _ => iff_of_true hyH.1 hF'
  · have hxS : x ∈ S := hx.resolve_right fun hxR => absurd hxR.1 (not_le.2 hp)
    refine (hbr hxS hp).congr ?_
    filter_upwards [him.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact ⟨Or.inl, fun hy' => hy'.resolve_right fun hyR => absurd hyR.1 (not_le.2 hy)⟩

end Knot.Filling
