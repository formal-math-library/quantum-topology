/-
The framed tangle of a framed link that follows the legs of the standard form.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Arcs
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.CutCurves
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FollowsLegs
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FrontDrawing

/-!
# The framed tangle between the legs

The cores of a framed link that follows the legs of the standard form are cut at the ends of the
legs.  What remains is a framed tangle in place.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.FollowsLegs.exists_isPlaced`
-/

open Set Function Metric Topology Skein Filter TangleB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Points on the legs -/

variable {s m t : ℕ} {k : ℕ → ℕ} {h w : ℝ} {p : Space}

/-- The points of the plane of the picture that lie on a leg do so for all widths. -/
theorem mem_legs_iff_of_apply_one {i n : ℕ} (h0 : p 1 = 0) {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') :
    p ∈ legs i n ε ↔ p ∈ legs i n ε' := by
  refine and_congr_right fun h1 => and_congr_left fun _ => ?_
  rw [h0, abs_zero]
  exact iff_of_true (mul_nonneg hε (spread_pos h1).le) (mul_nonneg hε' (spread_pos h1).le)

/-- The points of the plane of the picture that lie on a lower leg do so for all widths. -/
theorem mem_lowerLegs_iff_of_apply_one (h0 : p 1 = 0) {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') :
    p ∈ lowerLegs s m k ε ↔ p ∈ lowerLegs s m k ε' := by
  have h1 : raise (-1 / 2) p 1 = 0 := by simpa [raise] using h0
  refine and_congr_right fun _ => or_congr ?_ ?_
  · exact exists_congr fun i => and_congr_right fun _ => mem_legs_iff_of_apply_one h0 hε hε'
  · exact exists_congr fun i => and_congr_right fun _ => mem_legs_iff_of_apply_one h1 hε hε'

/-- The points of the plane of the picture that lie on an upper leg do so for all widths. -/
theorem mem_upperLegs_iff_of_apply_one (h0 : p 1 = 0) {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') :
    p ∈ upperLegs t h ε ↔ p ∈ upperLegs t h ε' := by
  refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ => ?_
  exact mem_legs_iff_of_apply_one (by simpa using h0) hε hε'

/-- The middle lines of the legs lie in the plane of the picture over an interval. -/
theorem bounds_of_mem_legs (hp : p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0) :
    p 1 = 0 ∧ 0 < p 0 ∧ p 0 < 2 * (s + m + t) + 1 := by
  obtain ⟨σ, b, h1, h2, h3, h4⟩ := mem_legs_union_iff.1 hp
  rw [zero_mul, abs_nonpos_iff] at h3
  have h5 : |(if b then -1 else 1) * (σ.shift * spread (σ.1.rise h p))| < 3 / 16 := by
    have h6 := spread_pos h1
    have h7 := mul_le_of_le_one_right (abs_nonneg σ.shift) (spread_le_one (σ.1.rise h p))
    have h8 := σ.abs_shift_lt
    rw [abs_mul, abs_mul, abs_of_pos h6]
    cases b <;> simp <;> linarith
  have h6 : ((2 * σ.1.number + b.toNat : ℕ) : ℝ) ≤ 2 * (s + m + t) - 1 := by
    have h7 : σ.1.number + 1 ≤ s + m + t := by
      obtain ⟨i | i | i, j⟩ := σ <;> simp only [Stand.number] <;> omega
    have h8 : ((σ.1.number : ℝ)) + 1 ≤ s + m + t := by exact_mod_cast h7
    cases b <;> simp <;> linarith
  have h7 : (0 : ℝ) ≤ ((2 * σ.1.number + b.toNat : ℕ) : ℝ) := Nat.cast_nonneg _
  have h8 := abs_lt.1 h5
  exact ⟨h3, by linarith, by linarith⟩

/-- The ends of the legs are vertical, at finitely many places. -/
theorem exists_place_eq (hp : p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0) (h1 : 7 / 8 ≤ p 2)
    (h2 : p 2 ≤ h - 7 / 8) : ∃ e : Strand s m t k × Bool, e.1.place e.2 = p 0 := by
  obtain ⟨σ, b, -, -, -, h3⟩ := mem_legs_union_iff.1 hp
  refine ⟨(σ, b), ?_⟩
  rw [h3, Strand.place_eq, spread_of_ge, mul_one]
  obtain ⟨i | i | i, j⟩ := σ <;> simp only [Stand.rise, Stand.side, Stand.level] <;> linarith

/-! ### The cores between the levels -/

/-- The coordinates of a vector of space, as a triple. -/
def triple : Space →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

/-- A vector of space is determined by its coordinates. -/
theorem triple_injective : Injective triple := fun p q e => by
  ext i
  fin_cases i
  exacts [congrArg Prod.fst e, congrArg (fun p => p.2.1) e, congrArg (fun p => p.2.2) e]

/-- The point of the box with the coordinates of a point of space, moved down by one, is this point.
-/
theorem boxPoint_triple_sub (p : Space) : boxPoint (triple p - (0, 0, 1)) = p := by
  ext i
  fin_cases i <;> simp [boxPoint, triple]

variable {hh : 2 < h} {n : ℕ} (b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front)

/-- The height of a core over the floor of the box of the tangle. -/
def coreHeight (i : Fin n) (u : ℝ) : ℝ :=
  frontHeight hh (b i (u, 0)) - 1

/-- The drawing of a core in the box of the tangle. -/
def coreCurve (i : Fin n) (u : ℝ) : ℝ × ℝ × ℝ :=
  triple ((standingBase s m t hh).region.draw (b i (u, 0))) - (0, 0, 1)

/-- The framing along a core in the box of the tangle, changed to `(0, -1, 0)` near the faces. -/
def coreField (i : Fin n) (u : ℝ) : ℝ × ℝ × ℝ :=
  (0, -1, 0) + (endCut (1 / 10) (coreCurve b i u).2.2 *
    endCut (1 / 10) (h - 2 - (coreCurve b i u).2.2)) •
      (triple (fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (0, 1)) -
        (0, -1, 0))

variable {b} (hb : IsBandFamily (𝓡 3) b)

include hb

/-- Near a core between the levels the band is drawn by a smooth map. -/
theorem eventually_contDiffAt_drawn {i : Fin n} {u : ℝ}
    (hu : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4)) : ∀ᶠ z in 𝓝 (u, 0),
      ContDiffAt ℝ ∞ (fun q => (standingBase s m t hh).region.draw (b i q)) z :=
  eventually_contDiffAt_draw (hb.1 i) ⟨by linarith [hu.1, coreHeight.eq_1 b i u],
    by linarith [hu.2, coreHeight.eq_1 b i u]⟩

/-- The derivatives of the drawing of a band are a frame of the band along its core. -/
theorem isFrame_draw {i : Fin n} {u : ℝ} (hu : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4)) :
    (standingBase s m t hh).region.IsFrame id b
      ((standingBase s m t hh).region.draw (b i (u, 0)))
      (fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (1, 0))
      (fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (0, 1)) :=
  ⟨i, u, _, (eventually_contDiffAt_drawn hb hu).self_of_nhds,
    Eventually.of_forall fun _ => Region.draw_mem_trace _, rfl, rfl, rfl⟩

/-- The drawing of a band is an immersion along the core, between the levels. -/
theorem injective_fderiv_draw {i : Fin n} {u : ℝ}
    (hu : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4)) :
    Injective (fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0)) :=
  Region.injective_fderiv_of_lift (hb.2.2.1 i u 0 (by norm_num))
    ((eventually_contDiffAt_drawn hb hu).self_of_nhds.differentiableAt (by simp))
    (Eventually.of_forall fun _ => Region.draw_mem_trace _)

omit hb in
/-- The height of a core is continuous. -/
theorem continuous_coreHeight (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i)) (i : Fin n) :
    Continuous (coreHeight b i) :=
  ((continuous_frontHeight hh).comp ((hb i).continuous.comp (by fun_prop))).sub continuous_const

omit hb in
/-- Between the levels the height of a core is that of its drawing. -/
theorem coreCurve_height {i : Fin n} {u : ℝ} (hu : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4)) :
    (standingBase s m t hh).region.draw (b i (u, 0)) 2 = coreHeight b i u + 1 ∧
      (coreCurve b i u).2.2 = coreHeight b i u := by
  have h1 := draw_apply_two (x := b i (u, 0)) ⟨by linarith [hu.1, coreHeight.eq_1 b i u],
    by linarith [hu.2, coreHeight.eq_1 b i u]⟩
  constructor
  · rw [h1, coreHeight, sub_add_cancel]
  · rw [coreHeight, ← h1]
    rfl

/-- Between the levels the curve and its field are smooth. -/
theorem eventually_contDiffAt_coreCurve {i : Fin n} {u : ℝ}
    (hu : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4)) :
    ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ (coreCurve b i) v ∧ ContDiffAt ℝ ∞ (coreField b i) v := by
  obtain ⟨U, hU, h1⟩ := OneHandlebody.exists_contDiffOn_lift (eventually_contDiffAt_drawn hb hu)
  filter_upwards [eventually_mem_nhds_iff.2 hU] with v hv
  have h2 := h1.contDiffAt hv
  have h3 : ContDiffAt ℝ ∞ (coreCurve b i) v :=
    (triple.contDiff.contDiffAt.comp v h2.fst).sub contDiffAt_const
  have h4 : ContDiffAt ℝ ∞ (fun v => (coreCurve b i v).2.2) v := h3.snd.snd
  have h5 : ContDiffAt ℝ ∞ (fun v => endCut (1 / 10) (coreCurve b i v).2.2 *
      endCut (1 / 10) (h - 2 - (coreCurve b i v).2.2)) v :=
    ((contDiff_endCut _).contDiffAt.comp v h4).mul
      ((contDiff_endCut _).contDiffAt.comp v (contDiffAt_const.sub h4))
  have h6 : ContDiffAt ℝ ∞ (fun v => triple (fderiv ℝ (fun q =>
      (standingBase s m t hh).region.draw (b i q)) (v, 0) (0, 1)) - (0, -1, 0)) v :=
    (triple.contDiff.contDiffAt.comp v h2.snd).sub contDiffAt_const
  exact ⟨h3, contDiffAt_const.add (h5.smul h6)⟩

/-- The velocity of the curve. -/
theorem deriv_coreCurve {i : Fin n} {u : ℝ}
    (hu : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4)) : deriv (coreCurve b i) u =
      triple (fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (1, 0)) := by
  have h1 := OneHandlebody.hasDerivAt_lift
    ((eventually_contDiffAt_drawn hb hu).self_of_nhds.differentiableAt (by simp))
  exact ((triple.hasFDerivAt.comp_hasDerivAt u h1).sub_const _).deriv

variable (hL : (standingBase s m t hh).region.FollowsLegs s m t k h w b)

include hL

/-- The field is the framing up to a positive factor and tangent vectors. -/
theorem exists_coreField_eq {i : Fin n} {u : ℝ} (hu : coreHeight b i u ∈ Icc 0 (h - 2)) :
    ∃ x y : ℝ, 0 < y ∧ coreField b i u = triple (x •
      fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (1, 0) + y •
      fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (0, 1)) := by
  have hu' : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4) :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨h1, h2⟩ := coreCurve_height hu'
  have h3 := hL.of_isFrame _ _ _ (isFrame_draw hb hu')
  rw [coreField]
  set τ := fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (1, 0)
  set ν := fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (0, 1)
  have key : (∃ x y : ℝ, 0 < y ∧ ν = x • τ - EuclideanSpace.single 1 y) → ∀ μ ∈ Icc (0 : ℝ) 1,
      ∃ x y : ℝ, 0 < y ∧ (0, -1, 0) + μ • (triple ν - (0, -1, 0)) = triple (x • τ + y • ν) := by
    rintro ⟨x, y, hy, hν⟩ μ ⟨hμ, hμ'⟩
    have e : ((0, -1, 0) : ℝ × ℝ × ℝ) = y⁻¹ • triple (ν - x • τ) := by
      rw [hν, sub_sub_cancel_left, map_neg]
      simp [triple, hy.ne']
    refine ⟨-((1 - μ) * y⁻¹ * x), (1 - μ) * y⁻¹ + μ, ?_, ?_⟩
    · rcases hμ.eq_or_lt with rfl | h0
      · simpa using hy
      · have := mul_nonneg (sub_nonneg.2 hμ') (inv_pos.2 hy).le
        linarith
    · rw [e, map_sub, map_add, map_smul, map_smul, map_smul]
      module
  have h01 : ∀ δ z, endCut δ z ∈ Icc (0 : ℝ) 1 := fun δ z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rcases h3 with ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨-, -, -, h3, h4⟩
  · exact key h3 _ (unitInterval.mul_mem (h01 _ _) (h01 _ _))
  · exact key h3 _ (unitInterval.mul_mem (h01 _ _) (h01 _ _))
  · refine ⟨0, 1, one_pos, ?_⟩
    rw [endCut_of_ge (by norm_num) (by linarith), endCut_of_ge (by norm_num) (by linarith)]
    simp

/-- Near the levels the cores run on the legs. -/
theorem mem_place_of_near (h4 : 4 ≤ h) {i : Fin n} {u : ℝ}
    (hu : |coreHeight b i u| < 1 / 20 ∨ |coreHeight b i u - (h - 2)| < 1 / 20) :
    (∃ e : Strand s m t k × Bool, e.1.place e.2 = (coreCurve b i u).1) ∧
      (coreCurve b i u).2.1 = 0 ∧ coreField b i u = (0, -1, 0) := by
  rw [abs_lt, abs_lt] at hu
  have hu' : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4) := by
    rcases hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2]
  obtain ⟨h1, h2⟩ := coreCurve_height hu'
  have e0 : (coreCurve b i u).1 = (standingBase s m t hh).region.draw (b i (u, 0)) 0 := sub_zero _
  have e1 : (coreCurve b i u).2.1 = (standingBase s m t hh).region.draw (b i (u, 0)) 1 := sub_zero _
  have h3 : (∃ e : Strand s m t k × Bool, e.1.place e.2 = (coreCurve b i u).1) ∧
      (coreCurve b i u).2.1 = 0 := by
    rw [e0, e1]
    rcases hL.of_isFrame _ _ _ (isFrame_draw hb hu') with
      ⟨h5, h6, -⟩ | ⟨h5, h6, -⟩ | ⟨-, -, -, h5, h6⟩
    · have h7 : coreHeight b i u < 1 / 20 := by
        rcases hu with hu | hu
        · exact hu.2
        · linarith [hu.1]
      have h8 : -(1 / 20) < coreHeight b i u := by
        rcases hu with hu | hu
        · exact hu.1
        · linarith [hu.1]
      have h9 := mem_union_left (upperLegs t h 0) h6
      have h10 : 7 / 8 ≤ min ((standingBase s m t hh).region.draw (b i (u, 0)) 2) 1 :=
        le_min (by linarith) (by norm_num)
      have h11 : min ((standingBase s m t hh).region.draw (b i (u, 0)) 2) 1 ≤ h - 7 / 8 :=
        (min_le_right _ _).trans (by linarith)
      have h12 := exists_place_eq h9 h10 h11
      exact ⟨h12, (bounds_of_mem_legs h9).1⟩
    · have h7 : coreHeight b i u < h - 2 + 1 / 20 := by
        rcases hu with hu | hu
        · linarith [hu.2]
        · linarith [hu.2]
      have h9 := mem_union_right (lowerLegs s m k 0) h6
      have h10 : 7 / 8 ≤ max ((standingBase s m t hh).region.draw (b i (u, 0)) 2) (h - 1) :=
        le_max_of_le_right (by linarith)
      have h11 : max ((standingBase s m t hh).region.draw (b i (u, 0)) 2) (h - 1) ≤ h - 7 / 8 :=
        max_le (by linarith) (by linarith)
      have h12 := exists_place_eq h9 h10 h11
      exact ⟨h12, (bounds_of_mem_legs h9).1⟩
    · rcases hu with hu | hu <;> linarith [hu.1, hu.2]
  refine ⟨h3.1, h3.2, ?_⟩
  rw [coreField, h2]
  rcases hu with hu | hu
  · rw [endCut_of_le (by norm_num) (by linarith [hu.2]), zero_mul, zero_smul, add_zero]
  · rw [endCut_of_le (t := h - 2 - _) (by norm_num) (by linarith [hu.1]), mul_zero, zero_smul,
      add_zero]

/-- Near the levels the cores are vertical. -/
theorem deriv_coreCurve_eq_zero (h4 : 4 ≤ h) {i : Fin n} {u : ℝ}
    (hu : |coreHeight b i u| < 1 / 20 ∨ |coreHeight b i u - (h - 2)| < 1 / 20) :
    (deriv (coreCurve b i) u).1 = 0 ∧ (deriv (coreCurve b i) u).2.1 = 0 := by
  have hc := continuous_coreHeight hb.1 i
  have hu' : coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4) := by
    rw [abs_lt, abs_lt] at hu
    rcases hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2]
  have hd := (eventually_contDiffAt_coreCurve hb hu').self_of_nhds.1
  have hnear : ∀ᶠ v in 𝓝 u,
      |coreHeight b i v| < 1 / 20 ∨ |coreHeight b i v - (h - 2)| < 1 / 20 :=
    ((isOpen_lt hc.abs continuous_const).union
      (isOpen_lt (hc.sub continuous_const).abs continuous_const)).mem_nhds hu
  obtain ⟨h1, h2⟩ := (hasDerivAt_coords (hd.differentiableAt (by simp)).hasDerivAt)
  have hfin : (range fun e : Strand s m t k × Bool => e.1.place e.2).Finite := finite_range _
  have h3 : ∀ᶠ v in 𝓝 u, (coreCurve b i v).1 = (coreCurve b i u).1 := by
    have h4' := (hfin.subset
      (sdiff_subset (t := {(coreCurve b i u).1}))).isClosed.isOpen_compl.mem_nhds
        (x := (coreCurve b i u).1) fun h5 => h5.2 rfl
    filter_upwards [h1.continuousAt.eventually_mem h4', hnear] with v h5 h6
    by_contra h7
    exact h5 ⟨(mem_place_of_near hb hL h4 h6).1, h7⟩
  have h5 : ∀ᶠ v in 𝓝 u, (coreCurve b i v).2.1 = 0 := hnear.mono fun v hv =>
    (mem_place_of_near hb hL h4 hv).2.1
  exact ⟨h1.unique ((hasDerivAt_const u _).congr_of_eventuallyEq h3),
    h2.1.unique ((hasDerivAt_const u _).congr_of_eventuallyEq h5)⟩

/-- **The cores can be cut at the ends of the legs.** -/
theorem isCuttable (h4 : 4 ≤ h) : IsCuttable (max w (2 * (s + m + t) + 1)) (h - 2)
    (coreHeight b) (coreCurve b) (coreField b) := by
  have hper : ∀ i u, b i (u + 1, 0) = b i (u, 0) := fun i u => hb.2.1 i u 0
  have hmem : ∀ i u, coreHeight b i u ∈ Icc 0 (h - 2) →
      coreHeight b i u ∈ Ioo (-(1 / 4)) (h - 5 / 4) := fun i u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hlev : ∀ i u, coreHeight b i u = 0 ∨ coreHeight b i u = h - 2 →
      |coreHeight b i u| < 1 / 20 ∨ |coreHeight b i u - (h - 2)| < 1 / 20 := fun i u hu =>
    hu.imp (fun e => by rw [e]; norm_num) fun e => by rw [e]; norm_num
  have hind : ∀ i u, coreHeight b i u ∈ Icc 0 (h - 2) → ∀ x y : ℝ,
      x • fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (1, 0) + y •
      fderiv ℝ (fun q => (standingBase s m t hh).region.draw (b i q)) (u, 0) (0, 1) = 0 →
        x = 0 ∧ y = 0 := fun i u hu x y e => by
    rw [← map_smul, ← map_smul, ← map_add] at e
    have h1 := (map_eq_zero_iff _ (injective_fderiv_draw hb (hmem i u hu))).1 e
    exact ⟨by simpa using congrArg Prod.fst h1, by simpa using congrArg Prod.snd h1⟩
  refine ⟨lt_max_of_lt_right (by positivity), by linarith, continuous_coreHeight hb.1,
    fun i u => ?_, fun i u => ?_, fun i u => ?_, fun i u hu => ?_, fun i u hu => ?_,
    fun i u hu x => ?_, fun i u hu => ?_, fun i u hu => ?_, fun i j u v hu hv e => ?_⟩
  · simp only [coreHeight, hper]
  · simp only [coreCurve, hper]
  · have h1 : (fun q => (standingBase s m t hh).region.draw (b i (q + (1, 0)))) =
        fun q => (standingBase s m t hh).region.draw (b i q) := funext fun q => by
      rw [show q + (1, 0) = (q.1 + 1, q.2) by ext <;> simp, hb.2.1 i]
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (x := ((u, 0) : ℝ × ℝ))
      (f := fun q => (standingBase s m t hh).region.draw (b i q)) (1, 0)
    rw [h1, Prod.mk_add_mk, add_zero] at h2
    simp only [coreField, coreCurve, hper, ← h2]
  · have hu' := (continuous_coreHeight hb.1 i).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (hmem i u hu))
    filter_upwards [eventually_contDiffAt_coreCurve hb (hmem i u hu), hu'] with v h1 h2
    exact ⟨h1.1, h1.2, (coreCurve_height h2).2⟩
  · rw [deriv_coreCurve hb (hmem i u hu)]
    intro h1
    have h2 := hind i u hu 1 0
    rw [(map_eq_zero_iff _ triple_injective).1 h1] at h2
    exact one_ne_zero (h2 (by simp)).1
  · obtain ⟨x', y, hy, h1⟩ := exists_coreField_eq hb hL hu
    rw [deriv_coreCurve hb (hmem i u hu), h1]
    intro h2
    have h3 := triple_injective (h2.trans (triple.map_smul x _).symm)
    refine hy.ne' (hind i u hu (x' - x) y ?_).2
    rw [sub_smul, sub_add_eq_add_sub, h3, sub_self]
  · have h1 := (coreCurve_height (hmem i u hu)).1
    have e0 : (coreCurve b i u).1 = (standingBase s m t hh).region.draw (b i (u, 0)) 0 := sub_zero _
    have e1 : (coreCurve b i u).2.1 = (standingBase s m t hh).region.draw (b i (u, 0)) 1 :=
      sub_zero _
    rw [e0, e1]
    rcases hL.of_isFrame _ _ _ (isFrame_draw hb (hmem i u hu)) with
      ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨h2, h3, h5, -, -⟩
    · obtain ⟨h3, h5, h6⟩ := bounds_of_mem_legs (mem_union_left (upperLegs t h 0) h2)
      refine ⟨h5, lt_max_of_lt_right h6, ?_⟩
      have h7 : (standingBase s m t hh).region.draw (b i (u, 0)) 1 = 0 := h3
      rw [h7]
      norm_num
    · obtain ⟨h3, h5, h6⟩ := bounds_of_mem_legs (mem_union_right (lowerLegs s m k 0) h2)
      refine ⟨h5, lt_max_of_lt_right h6, ?_⟩
      have h7 : (standingBase s m t hh).region.draw (b i (u, 0)) 1 = 0 := h3
      rw [h7]
      norm_num
    · exact ⟨h2, lt_max_of_lt_left h3, h5⟩
  · have hc := continuous_coreHeight hb.1 i
    refine ⟨(mem_place_of_near hb hL h4 (hlev i u hu)).2.1, ?_⟩
    filter_upwards [((isOpen_lt hc.abs continuous_const).union
      (isOpen_lt (hc.sub continuous_const).abs continuous_const)).mem_nhds (hlev i u hu)] with v hv
    obtain ⟨h1, h2⟩ := deriv_coreCurve_eq_zero hb hL h4 hv
    exact ⟨h1, h2, (mem_place_of_near hb hL h4 hv).2.2⟩
  · have h1 := triple_injective (sub_left_injective e)
    have h2 := Region.draw_mem_trace (b i (u, 0))
    have h3 := Region.draw_mem_trace (b j (v, 0))
    rw [h1] at h2
    obtain ⟨rfl, -, l, hl⟩ := hb.2.2.2.1 i j u 0 v 0 (by norm_num) (by norm_num)
      (h2.2.symm.trans h3.2)
    exact ⟨rfl, -l, by push_cast; linarith⟩

omit hb hL in
/-- A point between the feet is drawn by itself. -/
theorem coreCurve_eq {i : Fin n} {u : ℝ} {P : ℝ × ℝ × ℝ} (h1 : -(1 / 4) < P.2.2)
    (h2 : P.2.2 < h - 5 / 4)
    (hP : boxPoint P ∈ (standingBase s m t hh).region.trace {b i (u, 0)}) :
    coreCurve b i u = P ∧ coreHeight b i u = P.2.2 := by
  have h3 : boxPoint P 2 = P.2.2 + 1 := rfl
  constructor
  · rw [coreCurve, draw_eq hP (by linarith) (by linarith)]
    exact boxPoint_injective (boxPoint_triple_sub _)
  · rw [coreHeight, frontHeight_eq hP, h3, min_eq_left (by linarith), max_eq_right (by linarith),
      add_sub_cancel_right]

/-- The points of the cores at the ends of the legs. -/
theorem exists_coreCurve_eq_iff (h4 : 4 ≤ h) {x z : ℝ} (hz : z = 0 ∨ z = h - 2) :
    (∃ i u, coreHeight b i u ∈ Icc 0 (h - 2) ∧ coreCurve b i u = (x, 0, z)) ↔
      boxPoint (x, 0, z) ∈ lowerLegs s m k 0 ∪ upperLegs t h 0 := by
  have hz2 : boxPoint (x, 0, z) 2 = z + 1 := rfl
  constructor
  · rintro ⟨i, u, hu, e⟩
    have h1 := boxPoint_triple_sub ((standingBase s m t hh).region.draw (b i (u, 0)))
    rw [← coreCurve.eq_1, e] at h1
    have h2 := hL.of_isFrame _ _ _
      (isFrame_draw hb (i := i) (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [← h1, hz2] at h2
    rcases h2 with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩ | ⟨-, -, -, h2, h3⟩
    · obtain rfl : z = 0 := hz.resolve_right fun e => by linarith
      rw [min_eq_right (by norm_num)] at h3
      refine Or.inl ?_
      convert h3 using 1
      simp [boxPoint]
    · obtain rfl : z = h - 2 := hz.resolve_left fun e => by linarith
      rw [max_eq_right (by linarith)] at h3
      refine Or.inr ?_
      convert h3 using 1
      simp only [boxPoint]
      congr 3
      ring_nf
    · rcases hz with rfl | rfl <;> linarith
  · intro hx
    have h1 : -(1 / 4) < z ∧ z < h - 5 / 4 := by
      rcases hz with rfl | rfl <;> constructor <;> linarith
    obtain ⟨i, u, hu⟩ := hL.exists_core _
      (mem_outside_of_between hh (by rw [hz2]; linarith) (by rw [hz2]; linarith)) hx
    obtain ⟨h2, h3⟩ := coreCurve_eq h1.1 h1.2 hu
    refine ⟨i, u, ?_, h2⟩
    rw [h3]
    rcases hz with rfl | rfl
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩

/-- **The framed tangle between the legs.** -/
theorem Region.FollowsLegs.exists_isPlaced (h4 : 4 ≤ h) : ∃ (a c : ℕ) (S : FramedTangleB a c),
    IsPlaced s t m k S ∧ S.height + 2 = h ∧ S.framing = {q | ∃ i u,
      coreHeight b i u ∈ Icc 0 (h - 2) ∧ q = (coreCurve b i u, coreField b i u)} := by
  obtain ⟨a, c, S, -, hh', hv, hbb, hS⟩ := (isCuttable hb hL h4).exists_framedTangle
  have hcar : ∀ p, p ∈ S.carrier ↔
      ∃ i u, coreHeight b i u ∈ Icc 0 (h - 2) ∧ coreCurve b i u = p := by
    intro p
    rw [mem_carrier_iff_exists_framing, hS]
    constructor
    · rintro ⟨ν, i, u, hu, e⟩
      exact ⟨i, u, hu, (congrArg Prod.fst e).symm⟩
    · rintro ⟨i, u, hu, rfl⟩
      exact ⟨_, i, u, hu, rfl⟩
  have hup : S.height + 2 = h := by rw [hh', sub_add_cancel]
  refine ⟨a, c, S, ⟨hv, hbb, fun x => ?_, fun x => ?_⟩, hup, hS⟩
  · rw [hcar, exists_coreCurve_eq_iff hb hL h4 (Or.inl rfl),
      mem_lowerLegs_iff_of_apply_one rfl zero_le_one le_rfl]
    have h1 : boxPoint (x, 0, 0) = !₂[x, 0, 1] := by simp [boxPoint]
    rw [h1]
    refine or_iff_left fun h2 => ?_
    have h3 : h - 1 ≤ 1 := h2.1
    linarith
  · rw [hcar, hh', exists_coreCurve_eq_iff hb hL h4 (Or.inr rfl), sub_add_cancel,
      mem_upperLegs_iff_of_apply_one rfl zero_le_one le_rfl]
    refine or_iff_right fun h2 => ?_
    have h3 : h - 2 + 1 ≤ 1 := h2.1
    linarith

end FurtherNotions.RelativeHandlebody

end
