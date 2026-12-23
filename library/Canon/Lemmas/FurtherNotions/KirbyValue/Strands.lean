/-
The ribbons of the picture of a straight family of bands.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Ends
import Canon.Lemmas.FurtherNotions.KirbyValue.Cube

/-!
# The ribbons of a picture

The arcs of a straight family of bands, together with the places at which they end on the coupons,
become ribbons in the cube.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.ArcSystem`: the arcs with the places of their ends.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.ArcSystem.strand`: the core of a ribbon in the cube.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.ArcSystem.ncard_place`: the number of ribbons at a
  base of a coupon.
-/

open Set Function Metric Topology TopologicalSpace Skein RibbonGraphB CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front}

variable (V ρ g) in
/-- The arcs of a cut, with the places of their ends on the coupons. -/
structure ArcSystem where
  /-- The arcs. -/
  ι : Type
  finite : Finite ι
  /-- The core to which an arc belongs. -/
  core : ι → Fin n
  /-- The end `e` of the interval of an arc. -/
  stop : ι → Bool → ℝ
  /-- The curve of an arc. -/
  curve : ι → ℝ → Space
  /-- The framing of an arc. -/
  normal : ι → ℝ → Space
  isArc : ∀ r, V.IsArc ρ g (core r) (stop r false) (stop r true) (curve r) (normal r)
  exists_eq : ∀ j x e p τ ν, V.IsArcPoint ρ g j x e p τ ν →
    ∃ r, ∃ y ∈ Icc (stop r false) (stop r true),
      curve r y = p ∧ deriv (curve r) y = τ ∧ normal r y = ν
  eq_of_eq : ∀ r r', ∀ x ∈ Icc (stop r false) (stop r true),
    ∀ x' ∈ Icc (stop r' false) (stop r' true), curve r x = curve r' x' →
      r = r' ∧ (x = x' ∨ V.hidden ρ g (core r) = ∅ ∧ |x - x'| = 1)
  /-- The places of the ends: the foot, the base of its coupon and the position on it. -/
  place : ι × Bool → Option ((V.region.feet × Bool) × Bool × ℝ)
  place_eq_none_iff : ∀ b, place b = none ↔ V.hidden ρ g (core b.1) = ∅
  place_spec : ∀ b c top x, place b = some (c, top, x) → x ∈ Ioo (0 : ℝ) 1 ∧
    curve b.1 (stop b.1 b.2) =
      c.1.1 c.2 (couponSquare (ρ c.1 c.2) c.2 (x, level top)) ∧
    (∃ a > (0 : ℝ), -outward b.2 • deriv (curve b.1) (stop b.1 b.2) =
      a • couponSquare (ρ c.1 c.2) false (x, level top)) ∧ normal b.1 (stop b.1 b.2) 1 < 0

/-- When all 1-handles are upright, the arcs of a straight family of bands form such a system. -/
theorem IsStraight.nonempty_arcSystem (hg : V.IsStraight ρ g)
    (hup : ∀ φ ∈ V.region.feet, IsUpright φ) : Nonempty (V.ArcSystem ρ g) := by
  obtain ⟨ι, hι, i, a, b, F, N, h1, h2, h3⟩ := hg.exists_arcs
  have key : ∀ z : ι × Bool, ∃ o : Option ((V.region.feet × Bool) × Bool × ℝ),
      (o = none ↔ V.hidden ρ g (i z.1) = ∅) ∧ ∀ c top x, o = some (c, top, x) →
        x ∈ Ioo (0 : ℝ) 1 ∧ F z.1 (if z.2 then b z.1 else a z.1) =
          c.1.1 c.2 (couponSquare (ρ c.1 c.2) c.2 (x, level top)) ∧
        (∃ c' > (0 : ℝ), -outward z.2 • deriv (F z.1) (if z.2 then b z.1 else a z.1) =
          c' • couponSquare (ρ c.1 c.2) false (x, level top)) ∧
          N z.1 (if z.2 then b z.1 else a z.1) 1 < 0 := by
    intro z
    rcases (V.hidden ρ g (i z.1)).eq_empty_or_nonempty with h | h
    · exact ⟨none, by simp [h], by simp⟩
    · obtain ⟨φ, hφ, d, top, x, hx, h4⟩ := (h1 z.1).exists_base hg h hup z.2
      refine ⟨some ((⟨φ, hφ⟩, d), top, x), by simp [h.ne_empty], ?_⟩
      rintro c top' x' h5
      obtain ⟨rfl, rfl, rfl⟩ : (⟨φ, hφ⟩, d) = c ∧ top = top' ∧ x = x' := by simpa using h5
      exact ⟨hx, h4⟩
  choose place h4 h5 using key
  exact ⟨⟨ι, hι, i, fun r e => if e then b r else a r, F, N, h1, h2, h3, place, h4, h5⟩⟩

/-- A core that meets a sphere of the cut is hidden there. -/
theorem mem_hidden_of_norm_eq (hρ : V.IsCut ρ) {i : Fin n} {x : ℝ} {φ : AttachingMap}
    (hφ : φ ∈ V.region.feet) {d : Bool} {v : Space} (hv : ‖v‖ = ρ φ d)
    (h : φ d v ∈ V.region.trace {g i (x, 0)}) : x ∈ V.hidden ρ g i := by
  intro p hp hpc
  refine norm_ne_of_mem_image_cut (x₀ := g i (x, 0)) hρ (p := ⟨φ d v, h.1⟩) ?_ hφ rfl hv
  refine ⟨p, hpc, ?_⟩
  rw [Region.point_of_mem hp.1]
  exact hp.2.trans h.2.symm

namespace ArcSystem

variable (S : V.ArcSystem ρ g) {r r' : S.ι} {y y' : ℝ}

/-- The interval of an arc has its first end before its second one. -/
theorem lt (r : S.ι) : S.stop r false < S.stop r true :=
  (S.isArc r).lt

/-- The ends of the interval of an arc belong to it. -/
theorem stop_mem (r : S.ι) (e : Bool) : S.stop r e ∈ Icc (S.stop r false) (S.stop r true) := by
  cases e
  exacts [left_mem_Icc.2 (S.lt r).le, right_mem_Icc.2 (S.lt r).le]

/-- Every point of an arc is drawn by an outer lift. -/
theorem exists_isArcPoint (hy : y ∈ Icc (S.stop r false) (S.stop r true)) :
    ∃ e, V.IsArcPoint ρ g (S.core r) y e (S.curve r y) (deriv (S.curve r) y) (S.normal r y) := by
  rcases hy.2.lt_or_eq with h | h
  · exact ⟨false, (S.isArc r).isArcPoint y hy _ (fun _ => h) (by simp)⟩
  · exact ⟨true, (S.isArc r).isArcPoint y hy _ (by simp) fun _ => h ▸ S.lt r⟩

/-- The points of an arc represent the points of its core. -/
theorem mem_trace (hy : y ∈ Icc (S.stop r false) (S.stop r true)) :
    S.curve r y ∈ V.region.trace {g (S.core r) (y, 0)} := by
  obtain ⟨e, k, hk, h1, -⟩ := S.exists_isArcPoint hy
  rw [← h1]
  exact hk.eventually_lift.self_of_nhds.2

/-- The arcs of a straight family of bands do not enter the spheres of the cut. -/
theorem isOuter (hg : V.IsStraight ρ g) (hy : y ∈ Icc (S.stop r false) (S.stop r true)) :
    V.IsOuter ρ (S.curve r y) := by
  obtain ⟨e, k, hk, h1, -⟩ := S.exists_isArcPoint hy
  rw [← h1]
  exact hk.isOuter hg

/-- The ends of the arcs are at different points. -/
theorem eq_of_stop_eq {e e' : Bool} (h : (V.hidden ρ g (S.core r)).Nonempty)
    (h' : S.curve r (S.stop r e) = S.curve r' (S.stop r' e')) : r = r' ∧ e = e' := by
  obtain ⟨rfl, h1 | h1⟩ := S.eq_of_eq r r' _ (S.stop_mem r e) _ (S.stop_mem r' e') h'
  · refine ⟨rfl, ?_⟩
    have := S.lt r
    revert h1
    cases e <;> cases e' <;> simp <;> intro h1 <;> linarith
  · exact absurd h1.1 h.ne_empty

/-- An arc meets the coupons only at its ends. -/
theorem exists_place_eq (hg : V.IsStraight ρ g) (hy : y ∈ Icc (S.stop r false) (S.stop r true))
    (c : V.region.feet × Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : S.curve r y = c.1.1 c.2 (couponSquare (ρ c.1 c.2) c.2 q)) :
    ∃ e top x, S.place (r, e) = some (c, top, x) ∧ y = S.stop r e ∧ q = (x, level top) := by
  obtain ⟨⟨φ, hφ⟩, d⟩ := c
  have hr := hg.isCut.mem φ hφ d
  have hr0 : 0 < ρ φ d := by linarith [hr.1]
  have hw : ‖couponSquare (ρ φ d) d q‖ ≤ ρ φ d := norm_couponSquare_le hr0.le d hq
  have hw2 : couponSquare (ρ φ d) d q ∈ closedBall 0 2 :=
    mem_closedBall_zero_iff.2 (hw.trans hr.2.le)
  have h : S.curve r y = φ d (couponSquare (ρ φ d) d q) := h
  have hn : ‖couponSquare (ρ φ d) d q‖ = ρ φ d := by
    obtain h1 | ⟨ψ, hψ, b, v, hv, h1⟩ := S.isOuter hg hy
    · exact absurd ((mem_cut.1 h1).2 φ hφ d _ h.symm) hw.not_gt
    · obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective ψ hψ φ hφ b d v
        (mem_closedBall_zero_iff.2 (hv.le.trans (hg.isCut.mem ψ hψ b).2.le)) _ hw2 (h1.symm.trans h)
      exact hv
  have hyH : y ∈ V.hidden ρ g (S.core r) :=
    mem_hidden_of_norm_eq hg.isCut hφ hn (h ▸ S.mem_trace hy)
  obtain ⟨e, rfl⟩ : ∃ e, y = S.stop r e := by
    by_contra! h1
    exact (S.isArc r).notMem_hidden y ⟨lt_of_le_of_ne hy.1 (h1 false).symm,
      lt_of_le_of_ne hy.2 (h1 true)⟩ hyH
  obtain ⟨⟨⟨⟨ψ, hψ⟩, b⟩, top, x⟩, hc⟩ := Option.ne_none_iff_exists'.1
    (mt (S.place_eq_none_iff (r, e)).1 (nonempty_iff_ne_empty.1 ⟨_, hyH⟩))
  obtain ⟨h1, h2, -⟩ := S.place_spec _ _ _ _ hc
  have hr' := hg.isCut.mem ψ hψ b
  have hx : (x, level top) ∈ unitSquare := ⟨Ioo_subset_Icc_self h1, by cases top <;> simp [level]⟩
  have hw' : ‖couponSquare (ρ ψ b) b (x, level top)‖ ≤ ρ ψ b :=
    norm_couponSquare_le (by linarith [hr'.1]) b hx
  obtain ⟨rfl, rfl, h3⟩ := V.region.isFeet.injective ψ hψ φ hφ b d _
    (mem_closedBall_zero_iff.2 (hw'.trans hr'.2.le)) _ hw2 (h2.symm.trans h)
  exact ⟨e, top, x, hc, rfl, (injOn_couponSquare hr0 b hx hq h3).symm⟩

/-- The places of the ends are different. -/
theorem place_injective {b b' : S.ι × Bool} {z : (V.region.feet × Bool) × Bool × ℝ}
    (h : S.place b = some z) (h' : S.place b' = some z) : b = b' := by
  obtain ⟨c, top, x⟩ := z
  obtain ⟨-, h1, -⟩ := S.place_spec _ _ _ _ h
  obtain ⟨-, h2, -⟩ := S.place_spec _ _ _ _ h'
  obtain ⟨h3, h4⟩ := S.eq_of_stop_eq (nonempty_iff_ne_empty.2
    (mt (S.place_eq_none_iff b).2 (by simp [h]))) (h1.trans h2.symm)
  exact Prod.ext h3 h4

/-- A foot is crossed by as many arcs as it has legs. -/
theorem ncard_place (hg : V.IsStraight ρ g) (c : V.region.feet × Bool) (top : Bool) :
    {b | ∃ x, S.place b = some (c, top, x)}.ncard = (V.legs ρ g c.1 c.2 top).ncard := by
  obtain ⟨⟨φ, hφ⟩, d⟩ := c
  have hr := hg.isCut.mem φ hφ d
  have hr0 : 0 < ρ φ d := by linarith [hr.1]
  have hlevel : ∀ {x}, x ∈ Ioo (0 : ℝ) 1 → (x, level top) ∈ unitSquare := fun hx =>
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  let f : S.ι × Bool → Space := fun b =>
    couponSquare (ρ φ d) d (((S.place b).map fun z => z.2.2).getD 0, level top)
  have hf : ∀ {b x}, S.place b = some ((⟨φ, hφ⟩, d), top, x) →
      f b = couponSquare (ρ φ d) d (x, level top) := fun h => by simp [f, h]
  have hinj : InjOn f {b | ∃ x, S.place b = some ((⟨φ, hφ⟩, d), top, x)} := by
    rintro b ⟨x, hx⟩ b' ⟨x', hx'⟩ h
    rw [hf hx, hf hx'] at h
    obtain ⟨h1, -⟩ := Prod.ext_iff.1 (injOn_couponSquare hr0 d (hlevel (S.place_spec _ _ _ _ hx).1)
      (hlevel (S.place_spec _ _ _ _ hx').1) h)
    obtain rfl : x = x' := h1
    exact S.place_injective hx hx'
  rw [← hinj.ncard_image]
  congr 1
  ext v
  constructor
  · rintro ⟨b, ⟨x, hx⟩, rfl⟩
    rw [hf hx]
    obtain ⟨h1, h2, -⟩ := S.place_spec _ _ _ _ hx
    have hn := (norm_couponSquare_eq_iff hr0 d (hlevel h1)).2 ⟨top, rfl⟩
    refine ⟨hn, ?_, ?_⟩
    · have h3 := cos_angle_pos (Ioo_subset_Icc_self h1)
      have h4 := mul_pos hr0 h3
      cases top <;> simp [couponSquare, mirror, level, outward] <;> linarith
    · obtain ⟨e, k, hk, h3, -⟩ := S.exists_isArcPoint (S.stop_mem b.1 b.2)
      obtain ⟨κ, h4, h5, h6⟩ := Region.exists_ball_lift hφ d
        (mem_closedBall_zero_iff.2 (hn.trans_lt hr.2).le) hk.eventually_lift.self_of_nhds.1
        (h3.trans h2)
      refine ⟨_, _, S.core b.1, _, κ, h4, (h6.and hk.eventually_lift).mono fun z hz => ?_, h5, rfl,
        rfl⟩
      show φ d (κ z) ∈ _
      rw [hz.1]
      exact hz.2.2
  · rintro ⟨hv, hv2, τ, ν, hF⟩
    obtain ⟨δ, hδ, h1⟩ := hg.exists_radial
    obtain ⟨h2, h3, -⟩ := h1 φ hφ d v τ ν (by rw [hv, sub_self, abs_zero]; exact hδ) hF
    obtain ⟨x, hx, rfl⟩ := exists_couponSquare_eq hr0 d hv h2 h3 hv2
    obtain ⟨j, y, k, -, h4, h5, -⟩ := hF
    have h6 := h4.self_of_nhds
    rw [h5] at h6
    obtain ⟨k', h7, h8⟩ := Region.exists_lift (hg.isBandGerm.1 j) (q := (y, 0)) h6
    obtain ⟨e, h9⟩ := hg.exists_isOuterLift_of_isOuter h8 (Or.inr ⟨φ, hφ, d, _, hv, h7⟩)
    obtain ⟨r, y', hy', h10, -⟩ := S.exists_eq j y e _ _ _ ⟨k', h9, h7, rfl, rfl⟩
    obtain ⟨e', top', x', h11, -, h12⟩ := S.exists_place_eq hg hy' (⟨φ, hφ⟩, d) (hlevel hx) h10
    obtain ⟨rfl, h13⟩ := Prod.ext_iff.1 h12
    obtain rfl : top = top' := by
      revert h13
      cases top <;> cases top' <;> simp [level]
    exact ⟨(r, e'), ⟨_, h11⟩, hf h11⟩

/-! ### The ribbons of the arcs in the cube -/

/-- The interval of an arc, parametrised by `[0, 1]`. -/
def param (r : S.ι) (σ : ℝ) : ℝ :=
  S.stop r false + σ * (S.stop r true - S.stop r false)

/-- The parameters `0` and `1` belong to the ends of the interval of an arc. -/
theorem param_level (r : S.ι) (e : Bool) : S.param r (level e) = S.stop r e := by
  cases e <;> simp [param, level]

/-- The parameters in `[0, 1]` belong to points of the interval of an arc. -/
theorem param_mem {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    S.param r σ ∈ Icc (S.stop r false) (S.stop r true) := by
  have := S.lt r
  constructor <;> simp only [param] <;> nlinarith [hσ.1, hσ.2]

/-- Different parameters belong to different points of the interval of an arc. -/
theorem param_injective (r : S.ι) : Function.Injective (S.param r) := fun _ _ h =>
  mul_right_cancel₀ (sub_pos.2 (S.lt r)).ne' (add_left_cancel h)

/-- The core of the ribbon of an arc in the cube. -/
def strand (r : S.ι) (σ : ℝ) : ℝ × ℝ × ℝ :=
  toCube V.height (S.curve r (S.param r σ))

/-- The framing of the ribbon of an arc in the cube. -/
def strandNormal (r : S.ι) (σ : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (toCube V.height) (S.curve r (S.param r σ)) (S.normal r (S.param r σ))

/-- The parametrisation of the interval of an arc is smooth. -/
theorem contDiff_param (r : S.ι) : ContDiff ℝ ∞ (S.param r) := by
  unfold param
  fun_prop

/-- The core of the ribbon of an arc is smooth. -/
theorem contDiff_strand (r : S.ι) : ContDiff ℝ ∞ (S.strand r) :=
  (contDiff_toCube _).comp ((S.isArc r).contDiff_curve.comp (S.contDiff_param r))

/-- The framing of the ribbon of an arc is smooth. -/
theorem contDiff_strandNormal (r : S.ι) : ContDiff ℝ ∞ (S.strandNormal r) :=
  (((contDiff_toCube _).fderiv_right (m := ∞) le_rfl).comp
    ((S.isArc r).contDiff_curve.comp (S.contDiff_param r))).clm_apply
      ((S.isArc r).contDiff_framing.comp (S.contDiff_param r))

/-- The velocity of the core of the ribbon of an arc, in terms of the velocity of the arc in space.
-/
theorem deriv_strand (r : S.ι) (σ : ℝ) : deriv (S.strand r) σ =
    (S.stop r true - S.stop r false) • fderiv ℝ (toCube V.height) (S.curve r (S.param r σ))
      (deriv (S.curve r) (S.param r σ)) := by
  have h1 : HasDerivAt (S.param r) (S.stop r true - S.stop r false) σ := by
    have h2 := (hasDerivAt_id σ).mul_const (S.stop r true - S.stop r false)
    rw [one_mul] at h2
    exact h2.const_add (S.stop r false)
  have h2 := ((S.isArc r).contDiff_curve.differentiable (by simp) (S.param r σ)).hasDerivAt
  have h3 := ((contDiff_toCube V.height).differentiable (by simp)
    (S.curve r (S.param r σ))).hasFDerivAt
  have h4 := h3.comp_hasDerivAt (f := fun σ => S.curve r (S.param r σ)) σ (h2.scomp σ h1)
  rw [map_smul] at h4
  exact h4.deriv

/-- The framing is nowhere tangent to the core. -/
theorem linearIndependent_strand (hg : V.IsStraight ρ g) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (S.strand r) σ, S.strandNormal r σ] := by
  obtain ⟨e, k, hk, h1, h2, h3⟩ := S.exists_isArcPoint (S.param_mem (r := r) hσ)
  have hi := Region.injective_fderiv_of_lift (hg.isBandGerm.2.2.1 (S.core r) (S.param r σ))
    (hk.eventually_lift.self_of_nhds.1.differentiableAt (by simp))
    (hk.eventually_lift.mono fun _ h => h.2)
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hT : Function.Injective (fderiv ℝ (toCube V.height) (S.curve r (S.param r σ))) :=
    LeftInverse.injective fun v =>
      DFunLike.congr_fun (fderiv_fromCube_comp_fderiv_toCube V.height_pos _) v
  have h4 : fderiv ℝ k (S.param r σ, 0) (a * (S.stop r true - S.stop r false), b) = 0 := by
    have h5 : ((a * (S.stop r true - S.stop r false), b) : ℝ × ℝ) =
        a • (S.stop r true - S.stop r false) • (1, 0) + b • (0, 1) := by simp
    apply hT
    rw [h5, map_add, map_smul, map_smul, map_smul, h2, h3, map_add, map_smul, map_smul, map_smul,
      map_zero, ← deriv_strand]
    exact hab
  have h6 := hi (h4.trans (map_zero _).symm)
  have h7 : a * (S.stop r true - S.stop r false) = 0 := congrArg Prod.fst h6
  exact ⟨(mul_eq_zero.1 h7).resolve_right (sub_pos.2 (S.lt r)).ne', congrArg Prod.snd h6⟩

end ArcSystem

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
