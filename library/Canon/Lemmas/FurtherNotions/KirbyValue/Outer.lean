/-
Curves outside the spheres of a cut of the front boundary.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Cut
import Canon.Lemmas.FurtherNotions.KirbyValue.Lifts
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.TransportMoves
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The outside of a cut

Cut the front boundary of a relative handlebody along spheres in the tubes of the 1-handles.
A core of a straight family of bands that meets a sphere of the cut crosses it.  On each side of
every parameter it is hidden by the balls that are bounded by the spheres, or it is drawn outside
these balls, in one way only.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsOuterLift`: a core is drawn outside the spheres on
  one side of a parameter.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.hidden`: the parameters at which a core is hidden.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.exists_radial_lift`: a core crosses the
  spheres radially.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.exists_isOuterLift_or`: on each side of
  every parameter a core is drawn outside the spheres, or it is hidden.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ}

/-- A point inside a ball of a foot lies outside the spheres of the cut exactly when it lies outside
the sphere of this foot. -/
theorem apply_mem_cut_iff (hρ : V.IsCut ρ) {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool}
    {v : Space} (hv : v ∈ shell) (h : φ e v ∈ V.region.carrier) : φ e v ∈ V.cut ρ ↔ ρ φ e < ‖v‖ :=
  ⟨fun h' => (mem_cut.1 h').2 φ hφ e v rfl, fun h' => apply_mem_cut hρ hφ hv.2.le h' h⟩

variable {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}

/-- Near a point in a ball of a foot a map to space is read in the coordinates of the ball. -/
theorem _root_.FurtherNotions.RelativeHandlebody.Region.exists_ball_lift {R : Region}
    {φ : AttachingMap} (hφ : φ ∈ R.feet) (e : Bool) {v : Space} (hv : v ∈ closedBall (0 : Space) 2)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : E → Space} {q : E}
    (hk : ContDiffAt ℝ ∞ k q) (hkv : k q = φ e v) :
    ∃ κ : E → Space, ContDiffAt ℝ ∞ κ q ∧ κ q = v ∧ ∀ᶠ z in 𝓝 q, φ e (κ z) = k z := by
  have hdet := R.det_ne_zero hφ e hv
  have hc : ContDiffAt ℝ ∞ (φ e) v := (R.isFeet.contDiff φ hφ e).contDiffAt
  have hd : HasFDerivAt (φ e) (((fderiv ℝ (φ e) v).toContinuousLinearEquivOfDetNeZero hdet :
      Space ≃L[ℝ] Space) : Space →L[ℝ] Space) v := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hl := hc.localInverse_apply_image hd (by simp)
  have hr := (hc.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  refine ⟨hc.localInverse hd (by simp) ∘ k, ?_, ?_, ?_⟩
  · refine ContDiffAt.comp q ?_ hk
    rw [hkv]
    exact hc.to_localInverse hd (by simp)
  · rw [comp_apply, hkv, hl]
  · have h := hk.continuousAt.tendsto
    rw [hkv] at h
    exact h.eventually hr

/-- A curve with radial velocity at `x` leaves the ball whose sphere it meets there on one side of
`x`. -/
theorem eventually_norm_lt_iff {κ : ℝ → Space} {x a : ℝ} (h0 : κ x ≠ 0) (ha : a ≠ 0)
    (h : HasDerivAt κ (a • κ x) x) : ∀ᶠ y in 𝓝 x, ‖κ x‖ < ‖κ y‖ ↔ 0 < a * (y - x) := by
  have h1 : HasDerivAt (fun y => a * (‖κ y‖ ^ 2 - ‖κ x‖ ^ 2)) (a * (2 * (a * ‖κ x‖ ^ 2))) x := by
    have h2 := h.norm_sq.sub_const (‖κ x‖ ^ 2)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
    exact h2.const_mul a
  have h2 : 0 < ‖κ x‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  have h3 : 0 < a ^ 2 := by positivity
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos (by rw [h1.deriv]; nlinarith)
    (by simp)] with y hy
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_pos, ← sign_eq_one_iff, ← sign_eq_one_iff,
    sign_mul, ← hy, sign_mul, ← mul_assoc]
  rcases lt_or_gt_of_ne ha with h | h <;> simp [h]

/-- A core of a straight family that meets a sphere of the cut crosses it radially, in the plane of
the picture and with its framing towards the viewer. -/
theorem IsStraight.exists_radial_lift (hg : V.IsStraight ρ g) {i : Fin n} {x : ℝ} {φ : AttachingMap}
    (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space} (hv : ‖v‖ = ρ φ e)
    {k : ℝ × ℝ → Space}
    (hk : ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ k z ∧ k z ∈ V.region.trace {g i z})
    (hkv : k (x, 0) = φ e v) :
    ∃ κ : ℝ × ℝ → Space, ContDiffAt ℝ ∞ κ (x, 0) ∧ κ (x, 0) = v ∧
      (∀ᶠ z in 𝓝 (x, 0), φ e (κ z) = k z) ∧ v 1 = 0 ∧ |v 0| < |v 2| ∧
      (∃ a : ℝ, a ≠ 0 ∧ fderiv ℝ κ (x, 0) (1, 0) = a • v ∧
        ∀ᶠ y in 𝓝 x, k (y, 0) ∈ V.cut ρ ↔ 0 < a * (y - x)) ∧
      ∃ b > (0 : ℝ), ∃ a : ℝ, fderiv ℝ κ (x, 0) (0, 1) = a • v - EuclideanSpace.single 1 b := by
  have hr := hg.isCut.mem φ hφ e
  have hvs : v ∈ shell := by
    rw [← hv] at hr
    exact hr
  have hk0 := hk.self_of_nhds.1
  have hkg := hk.mono fun _ h => h.2
  obtain ⟨κ, h1, h2, h3⟩ := Region.exists_ball_lift hφ e (v := v)
    (mem_closedBall_of_mem_shell hvs) hk0 hkv
  obtain ⟨δ, hδ, hs⟩ := hg.exists_radial
  obtain ⟨h4, h5, ⟨a, ha⟩, h6⟩ := hs φ hφ e v _ _ (by rw [hv, sub_self, abs_zero]; exact hδ)
    ⟨i, x, κ, h1, (h3.and hkg).mono fun z hz => by rw [hz.1]; exact hz.2, h2, rfl, rfl⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hinj := Region.injective_fderiv_of_lift (hg.isBandGerm.2.2.1 i x)
      (hk0.differentiableAt (by simp)) hkg
    have h7 : fderiv ℝ k (x, 0) (1, 0) = 0 := by
      have h8 : φ e ∘ κ =ᶠ[𝓝 (x, 0)] k := h3
      rw [← h8.fderiv_eq, fderiv_comp _
        ((V.region.isFeet.contDiff φ hφ e).contDiffAt.differentiableAt (by simp))
        (h1.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, ha, zero_smul, map_zero]
    simpa using congrArg Prod.fst (hinj (h7.trans (map_zero _).symm))
  refine ⟨κ, h1, h2, h3, h4, h5, ⟨a, ha0, ha, ?_⟩, h6⟩
  have hline : ContinuousAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) x := by fun_prop
  have hd : HasDerivAt (fun y => κ (y, 0)) (a • κ (x, 0)) x := by
    rw [h2, ← ha]
    exact HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) x
      (h1.differentiableAt (by simp)).hasFDerivAt ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0))
  filter_upwards [eventually_norm_lt_iff (κ := fun y => κ (y, 0))
    (by simpa only [h2] using ne_zero_of_mem_shell hvs) ha0 hd, hline.eventually h3,
    hline.eventually hkg, hline.eventually (h1.continuousAt.eventually_mem
      (isOpen_shell.mem_nhds (by rwa [h2])))] with y e1 e2 e3 e4
  rw [← e2, apply_mem_cut_iff hg.isCut hφ e4 (by rw [e2]; exact e3.1.1), ← e1, ← hv, h2]

/-- The parameters near `x` in an interval with the end `e` at `x`. -/
def side (e : Bool) (x : ℝ) : Filter ℝ :=
  if e then 𝓝[<] x else 𝓝[>] x

/-- The parameters near `x` on one side are near `x`. -/
theorem side_le (e : Bool) (x : ℝ) : side e x ≤ 𝓝 x := by
  cases e
  exacts [nhdsWithin_le_nhds, nhdsWithin_le_nhds]

instance (e : Bool) (x : ℝ) : (side e x).NeBot := by
  cases e
  exacts [inferInstanceAs (𝓝[>] x).NeBot, inferInstanceAs (𝓝[<] x).NeBot]

variable (V ρ g) in
/-- The map `k` draws the core `i` near the parameter `x`, outside the spheres of the cut on the
side of `x` on which an interval with the end `e` lies. -/
structure IsOuterLift (i : Fin n) (x : ℝ) (e : Bool) (k : ℝ × ℝ → Space) : Prop where
  eventually_lift : ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ k z ∧ k z ∈ V.region.trace {g i z}
  eventually_mem_cut : ∀ᶠ y in side e x, k (y, 0) ∈ V.cut ρ

/-- A core is drawn outside the spheres on one side of a parameter in one way only. -/
theorem IsOuterLift.eventuallyEq (hρ : V.IsCut ρ) {i : Fin n}
    {x : ℝ} {e : Bool} {k k' : ℝ × ℝ → Space} (h : V.IsOuterLift ρ g i x e k)
    (h' : V.IsOuterLift ρ g i x e k') : k =ᶠ[𝓝 (x, 0)] k' := by
  have hline : Tendsto (fun y : ℝ => ((y, 0) : ℝ × ℝ)) (side e x) (𝓝 (x, 0)) :=
    (show ContinuousAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) x by fun_prop).tendsto.mono_left
      (side_le e x)
  have h1 := h.eventually_lift.self_of_nhds.1.continuousAt.tendsto
  have h2 := h'.eventually_lift.self_of_nhds.1.continuousAt.tendsto
  have h3 : k (x, 0) = k' (x, 0) := by
    refine tendsto_nhds_unique_of_eventuallyEq (h1.comp hline) (h2.comp hline) ?_
    filter_upwards [h.eventually_mem_cut, h'.eventually_mem_cut, hline.eventually h.eventually_lift,
      hline.eventually h'.eventually_lift] with y e1 e2 e3 e4
    exact eq_of_rel_of_mem_cut hρ e1 e2 (Region.rel_of_mem_trace e3.2 e4.2)
  rw [h3] at h1
  exact Region.eventuallyEq_of_lift h1 h2 (h.eventually_lift.mono fun _ h => h.2)
    (h'.eventually_lift.mono fun _ h => h.2)

variable (V ρ) in
/-- The point `p` lies outside the spheres of the cut or on one of them. -/
def IsOuter (p : Space) : Prop :=
  p ∈ V.cut ρ ∨ ∃ φ ∈ V.region.feet, ∃ e v, ‖v‖ = ρ φ e ∧ p = φ e v

/-- A lift through a point outside the spheres is an outer lift on both sides. -/
theorem isOuterLift_of_mem_cut {i : Fin n} {x : ℝ} {k : ℝ × ℝ → Space}
    (hk : ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ k z ∧ k z ∈ V.region.trace {g i z})
    (h : k (x, 0) ∈ V.cut ρ) (e : Bool) : V.IsOuterLift ρ g i x e k :=
  ⟨hk, side_le _ _ (ContinuousAt.eventually_mem (f := fun y : ℝ => k (y, 0))
    (ContinuousAt.comp (x := x) hk.self_of_nhds.1.continuousAt (by fun_prop))
    ((V.cut ρ).isOpen.mem_nhds h))⟩

/-- On each side of a parameter a core that is drawn by a map `k` is either outside the spheres of
the cut or inside. -/
theorem IsStraight.isOuterLift_or (hg : V.IsStraight ρ g) {i : Fin n} {x : ℝ} {k : ℝ × ℝ → Space}
    (hk : ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ k z ∧ k z ∈ V.region.trace {g i z}) (e : Bool) :
    (V.IsOuterLift ρ g i x e k ∧ V.IsOuter ρ (k (x, 0))) ∨
      ∀ᶠ y in side e x, k (y, 0) ∉ V.cut ρ := by
  by_cases h : k (x, 0) ∈ V.cut ρ
  · exact Or.inl ⟨isOuterLift_of_mem_cut hk h e, Or.inl h⟩
  have h' : ∃ φ ∈ V.region.feet, ∃ b v, φ b v = k (x, 0) ∧ ‖v‖ ≤ ρ φ b := by
    by_contra! h'
    exact h (mem_cut.2 ⟨hk.self_of_nhds.2.1.1, h'⟩)
  obtain ⟨φ, hφ, b, v, hkv, hv⟩ := h'
  rcases hv.eq_or_lt with hv | hv
  · obtain ⟨-, -, -, -, -, -, ⟨a, ha, -, ha'⟩, -⟩ := hg.exists_radial_lift hφ hv hk hkv.symm
    have h1 : ∀ᶠ y in side e x, (0 < a * (y - x) ↔ a * outward e < 0) := by
      cases e
      · filter_upwards [(self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)] with y hy
        have hy : 0 < y - x := sub_pos.2 hy
        rw [mul_pos_iff_of_pos_right hy]
        simp [outward]
      · filter_upwards [(self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x)] with y hy
        have hy : y - x < 0 := sub_neg.2 hy
        rw [← neg_mul_neg, mul_pos_iff_of_pos_right (neg_pos.2 hy)]
        simp [outward]
    by_cases ha'' : a * outward e < 0
    · refine Or.inl ⟨⟨hk, ?_⟩, Or.inr ⟨φ, hφ, b, v, hv, hkv.symm⟩⟩
      filter_upwards [h1, side_le _ _ ha'] with y h2 h3
      exact h3.2 (h2.2 ha'')
    · refine Or.inr ?_
      filter_upwards [h1, side_le _ _ ha'] with y h2 h3 h4
      exact ha'' (h2.1 (h3.1 h4))
  · refine Or.inr (side_le _ _ ?_)
    obtain ⟨κ, h1, rfl, h3⟩ := Region.exists_ball_lift hφ b (v := v)
      (mem_closedBall_zero_iff.2 (hv.trans (hg.isCut.mem φ hφ b).2).le) hk.self_of_nhds.1 hkv.symm
    have hline : ContinuousAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) x := by fun_prop
    filter_upwards [hline.eventually h3, hline.eventually
      (h1.continuousAt.norm.eventually (gt_mem_nhds hv))] with y h4 h5 h6
    exact ((mem_cut.1 h6).2 φ hφ b _ h4).not_gt h5

/-- A core that is drawn at a point outside the open balls of the cut runs outside the spheres on
one side. -/
theorem IsStraight.exists_isOuterLift_of_isOuter (hg : V.IsStraight ρ g) {i : Fin n} {x : ℝ}
    {k : ℝ × ℝ → Space}
    (hk : ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ k z ∧ k z ∈ V.region.trace {g i z})
    (h : V.IsOuter ρ (k (x, 0))) : ∃ e, V.IsOuterLift ρ g i x e k := by
  obtain h | ⟨φ, hφ, e, v, hv, hkv⟩ := h
  · exact ⟨false, isOuterLift_of_mem_cut hk h _⟩
  · obtain ⟨-, -, -, -, -, -, ⟨a, ha, -, ha'⟩, -⟩ := hg.exists_radial_lift hφ hv hk hkv
    rcases lt_or_gt_of_ne ha with ha | ha
    · refine ⟨true, hk, ?_⟩
      filter_upwards [side_le _ _ ha', (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x)] with y e1 e2
      exact e1.2 (mul_pos_of_neg_of_neg ha (sub_neg.2 e2))
    · refine ⟨false, hk, ?_⟩
      filter_upwards [side_le _ _ ha', (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)] with y e1 e2
      exact e1.2 (mul_pos ha (sub_pos.2 e2))

variable (V ρ g) in
/-- The parameters at which the core `i` is hidden by the balls of the cut. -/
def hidden (i : Fin n) : Set ℝ :=
  {x | ∀ p ∈ V.region.trace {g i (x, 0)}, p ∉ V.cut ρ}

/-- A point of the front boundary is drawn by at most two points of space. -/
theorem _root_.FurtherNotions.RelativeHandlebody.Region.eq_of_rel_of_rel {R : Region} {p q q' : Space}
    (h : R.Rel p q) (h' : R.Rel p q') (hq : p ≠ q) (hq' : p ≠ q') : q = q' := by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · exact absurd rfl hq
  obtain rfl | ⟨ψ, hψ, d, w, hw, h, rfl⟩ := h'
  · exact absurd rfl hq'
  obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective φ hφ ψ hψ b d v (mem_closedBall_of_mem_shell hv) w
    (mem_closedBall_of_mem_shell hw) h
  rfl

/-- On each side of every parameter a core of a straight family is drawn outside the spheres of the
cut, or it is hidden. -/
theorem IsStraight.exists_isOuterLift_or (hg : V.IsStraight ρ g) (i : Fin n) (x : ℝ) (e : Bool) :
    (∃ k, V.IsOuterLift ρ g i x e k ∧ V.IsOuter ρ (k (x, 0))) ∨
      ∀ᶠ y in side e x, y ∈ V.hidden ρ g i := by
  have hline : Tendsto (fun y : ℝ => ((y, 0) : ℝ × ℝ)) (side e x) (𝓝 (x, 0)) :=
    (show ContinuousAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) x by fun_prop).tendsto.mono_left
      (side_le e x)
  obtain ⟨⟨p, hp⟩, hpx⟩ := V.region.surjective_toFront (g i (x, 0))
  obtain ⟨k, hkp, hk⟩ := Region.exists_lift (hg.isBandGerm.1 i) (q := (x, 0)) ⟨hp, hpx⟩
  obtain h | h := hg.isOuterLift_or hk e
  · exact Or.inl ⟨k, h⟩
  by_cases hpc : p ∈ V.cut ρ
  · refine Or.inl ⟨k, isOuterLift_of_mem_cut hk (by rwa [hkp]) e, Or.inl (by rwa [hkp])⟩
  have h' : ∃ φ ∈ V.region.feet, ∃ b v, φ b v = p ∧ ‖v‖ ≤ ρ φ b := by
    by_contra! h'
    exact hpc (mem_cut.2 ⟨hp.1, h'⟩)
  obtain ⟨φ, hφ, b, v, rfl, hv⟩ := h'
  have hvs : v ∈ shell := ⟨(mem_outside.1 hp).2 φ hφ b v rfl, hv.trans_lt (hg.isCut.mem φ hφ b).2⟩
  obtain ⟨k', hkq, hk'⟩ := Region.exists_lift (hg.isBandGerm.1 i) (q := (x, 0)) <|
    Region.mem_trace_of_rel ⟨hp, hpx⟩ (Region.apply_mem_outside hφ (invert_mem_shell hvs)
      (apply_invert_mem_carrier hφ b hvs hp.1)) (Or.inr ⟨φ, hφ, b, v, hvs, rfl, rfl⟩)
  obtain h' | h' := hg.isOuterLift_or hk' e
  · exact Or.inl ⟨k', h'⟩
  refine Or.inr ?_
  have hne : ∀ᶠ z in 𝓝 ((x, 0) : ℝ × ℝ), k' z ≠ k z := by
    refine (hk'.self_of_nhds.1.continuousAt.ne_iff_eventually_ne
      hk.self_of_nhds.1.continuousAt).1 ?_
    rw [hkq, hkp]
    intro h1
    have h2 := (V.region.isFeet.injective φ hφ φ hφ (!b) b _ (mem_closedBall_of_mem_shell
      (invert_mem_shell hvs)) v (mem_closedBall_of_mem_shell hvs) h1).2.1
    cases b <;> simp at h2
  filter_upwards [h, h', hline.eventually hk, hline.eventually hk', hline.eventually hne]
    with y h1 h2 h3 h4 h5 q hq hqc
  refine h2 ?_
  rw [Region.eq_of_rel_of_rel (Region.rel_of_mem_trace h3.2 h4.2)
    (Region.rel_of_mem_trace h3.2 hq) h5.symm fun h => h1 (by rwa [h])]
  exact hqc

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
