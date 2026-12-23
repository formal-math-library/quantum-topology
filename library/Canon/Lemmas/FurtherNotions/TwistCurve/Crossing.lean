/-
The arcs and the regions of a drawing near a crossing.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.InnerFace
import Canon.Lemmas.FurtherProofs.HaydenSundberg.SectorRegions

/-!
# A drawing near a crossing

Near a crossing a drawing consists of the beginnings of the arcs of its four darts.  A curve that
leaves the crossing between two of them runs at first in the region between them.

## Main results

* `FurtherNotions.TwistCurve.eventually_exists_arcPoint`: the points of the drawing near a crossing.
* `FurtherNotions.TwistCurve.eventually_mem_of_hasDerivAt`: curves that leave a crossing.
-/

open Set Filter Topology ComplexCurve Diagram Diagram.RawPD.ComplexDrawing
open FurtherProofs.HaydenSundberg

noncomputable section

namespace FurtherNotions.TwistCurve

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

/-- **The points of a drawing near a crossing** are on the beginnings of the arcs of its darts. -/
theorem eventually_exists_arcPoint (c : P.Crossing) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in 𝓝 (A.point (c, 0)), z ∈ A.support → z ≠ A.point (c, 0) →
      ∃ s, ∃ t ∈ Ioo 0 η, A.arcPoint (c, s) t = z := by
  obtain ⟨r, hr, h⟩ := A.exists_branch_of_dist_lt (c, 0) hη
  have key : ∀ (e : P.Dart), e.1 = c → ∀ τ : ℝ, |τ| < η →
      A.curve (A.comp e) (A.par e + o.sgn e * τ) ≠ A.point (c, 0) →
        ∃ s, ∃ t ∈ Ioo 0 η, A.arcPoint (c, s) t = A.curve (A.comp e) (A.par e + o.sgn e * τ) := by
    rintro ⟨_, i⟩ rfl τ hτ hne
    rcases lt_trichotomy τ 0 with h0 | rfl | h0
    · refine ⟨i + 2, -τ, ⟨neg_pos.2 h0, (neg_le_abs τ).trans_lt hτ⟩, ?_⟩
      change A.curve (A.comp (P.opp _)) (A.par (P.opp _) + o.sgn (P.opp _) * -τ) = _
      rw [A.comp_opp, A.par_opp, o.sgn_opp, neg_mul_neg]
    · refine absurd ?_ hne
      rw [mul_zero, add_zero]
      exact A.point_eq _ i
    · exact ⟨i, τ, ⟨h0, (le_abs_self τ).trans_lt hτ⟩, rfl⟩
  filter_upwards [Metric.ball_mem_nhds _ hr] with z hz hzs hne
  rcases h z hzs hz with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · exact key _ rfl τ hτ hne
  · exact key _ rfl τ hτ hne

/-- **A curve that leaves a crossing between two darts** runs at first in the region between
them. -/
theorem eventually_mem_of_hasDerivAt {e : P.Dart} {q : ℂ}
    (h : A.IsRightOf (connectedComponentIn A.supportᶜ q) (P.rot e)) {β : ℝ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h0 : β 0 = A.point e)
    (hβ : HasDerivAt β (a * A.dir e + b * A.dir (P.rot e)) 0) :
    ∀ᶠ τ in 𝓝[>] 0, β τ ∈ connectedComponentIn A.supportᶜ q := by
  set u := A.dir e
  set v := A.dir (P.rot e)
  have hΔ : 0 < cross u v := A.cross_dir_pos e
  set l := a / b
  have hl : 0 < l := div_pos ha hb
  obtain ⟨r, hr, hoff⟩ := exists_notMem_support (A := A) e (R := max (2 * l) (2 / l))
    (le_max_of_le_left (by positivity))
  set K := 2 * l * ‖u‖ + ‖v‖ + 1
  have hK : 0 < K := by positivity
  -- the truncated cone
  set T : Set ℂ := (fun s : ℝ × ℝ => A.point e + s.1 * (s.2 * u + v)) ''
    Ioo 0 (r / K) ×ˢ Ioo (l / 2) (2 * l)
  have hT : IsPreconnected T :=
    (((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected).image _ (by fun_prop)
  have hTs : T ⊆ A.supportᶜ := by
    rintro _ ⟨⟨s, m⟩, ⟨⟨hs, hsr⟩, hm, hm'⟩, rfl⟩
    have hm0 : 0 < m := (half_pos hl).trans hm
    have h1 : (s : ℂ) * (m * u + v) = (s * m : ℝ) * u + s * v := by
      push_cast
      ring
    change A.point e + s * (m * u + v) ∉ A.support
    rw [h1]
    refine hoff (s * m) s ?_ ?_ ?_ (mul_pos hs hm0).ne' hs.ne'
    · rw [← h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      have h2 : ‖(m : ℂ) * u + v‖ ≤ K := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0.le]
        have := mul_le_mul_of_nonneg_right hm'.le (norm_nonneg u)
        simp only [K]
        linarith
      exact (mul_le_mul_of_nonneg_left h2 hs.le).trans_lt ((lt_div_iff₀ hK).1 hsr)
    · rw [abs_mul, abs_of_pos hm0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hm'.le.trans (le_max_left _ _)) (abs_nonneg s)
    · rw [abs_mul, abs_of_pos hm0]
      have h2 : 1 ≤ max (2 * l) (2 / l) * m := by
        calc 1 = 2 / l * (l / 2) := by field_simp
          _ ≤ max (2 * l) (2 / l) * m := mul_le_mul (le_max_right _ _) hm.le (half_pos hl).le
            (le_max_of_le_left (by positivity))
      nlinarith [abs_nonneg s]
  have hTC : T ⊆ connectedComponentIn A.supportᶜ q := by
    obtain ⟨ε, h1, h2, h3⟩ := ((eventually_mem_sector h ha hb).and
      (Ioo_mem_nhdsGT (by positivity : 0 < r / K / b))).exists
    refine A.subset_component_of_mem hT hTs ⟨(ε * b, l), ⟨⟨mul_pos h2 hb, (lt_div_iff₀ hb).1 h3⟩,
      half_lt_self hl, by linarith⟩, ?_⟩ h1
    have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    simp only [l]
    push_cast
    field_simp
    rfl
  -- the curve in the coordinates with respect to the two directions
  have hlim := hβ.tendsto_slope_zero_right
  simp only [zero_add, h0] at hlim
  set D : ℝ → ℂ := fun τ => τ⁻¹ • (β τ - A.point e)
  have hx : Tendsto (fun τ => cross (D τ) v / cross u v) (𝓝[>] 0) (𝓝 a) := by
    have h1 : Continuous fun z => cross z v := by
      unfold cross
      fun_prop
    simpa [cross_add_left, cross_real_mul_left, cross_self, hΔ.ne'] using
      ((h1.tendsto _).comp hlim).div_const (cross u v)
  have hy : Tendsto (fun τ => cross u (D τ) / cross u v) (𝓝[>] 0) (𝓝 b) := by
    have h1 : Continuous fun z => cross u z := by
      unfold cross
      fun_prop
    simpa [cross_add_right, cross_real_mul_right, cross_self, hΔ.ne'] using
      ((h1.tendsto _).comp hlim).div_const (cross u v)
  have hy0 : Tendsto (fun τ => τ * (cross u (D τ) / cross u v)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hy
  filter_upwards [hy.eventually (lt_mem_nhds hb), (hx.div hy hb.ne').eventually
    (Ioo_mem_nhds (half_lt_self hl) (by linarith : l < 2 * l)),
    hy0.eventually (gt_mem_nhds (div_pos hr hK)), self_mem_nhdsWithin] with τ h1 h2 h3 hτ
  refine hTC ⟨(_, _), ⟨⟨mul_pos hτ h1, h3⟩, h2⟩, ?_⟩
  have h4 : (cross u (D τ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 fun h => by simp only [h, zero_div, lt_self_iff_false] at h1
  have h5 : (cross u v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΔ.ne'
  have h6 : β τ = A.point e + τ * D τ := by
    have h7 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hτ)
    simp only [D, Complex.real_smul, Complex.ofReal_inv]
    rw [mul_inv_cancel_left₀ h7, add_sub_cancel]
  have h7 := cross_smul_eq u v (D τ)
  rw [h6]
  simp only [Pi.div_apply, Complex.ofReal_mul, Complex.ofReal_div]
  field_simp
  linear_combination -(τ : ℂ) * h7

/-- The points of the arcs of a class. -/
def classSet (A : P.ComplexDrawing o k) (ε : P.Dart → Prop) : Set ℂ := ⋃ d ∈ {d | ε d}, A.edgeSet d

theorem isCompact_classSet (ε : P.Dart → Prop) : IsCompact (classSet A ε) :=
  (toFinite _).isCompact_biUnion fun d _ => isCompact_Icc.image (A.continuous_arcPoint d)

/-- Near a crossing the points of a class are on the arcs of the darts of the class there. -/
theorem eventually_exists_of_mem_classSet {ε : P.Dart → Prop} (hε : ∀ d, ε (P.edge d) ↔ ε d)
    (c : P.Crossing) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in 𝓝 (A.point (c, 0)), z ∈ classSet A ε → z ≠ A.point (c, 0) →
      ∃ s, ε (c, s) ∧ ∃ t ∈ Ioo 0 η, A.arcPoint (c, s) t = z := by
  obtain ⟨s₀, hs₀⟩ := Finite.exists_min fun s : ZMod 4 => A.len (c, s)
  filter_upwards [eventually_exists_arcPoint (A := A) c (lt_min hη (A.len_pos (c, s₀)))]
    with z hz hzε hne
  obtain ⟨d, hd, θ, hθ, rfl⟩ := mem_iUnion₂.1 hzε
  obtain ⟨s, t, ht, h⟩ := hz (A.curve_mem_support _ _) hne
  refine ⟨s, ?_, t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, h⟩
  rcases eq_or_eq_edge ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (hs₀ s))⟩ hθ h.symm with
    ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [hd, (hε _).1 hd]

/-- Near a crossing the points of a class lie on one side of a line when the darts of the class do
so. -/
theorem eventually_side_of_mem_classSet {ε : P.Dart → Prop} (hε : ∀ d, ε (P.edge d) ↔ ε d)
    (c : P.Crossing) {L : ℂ →L[ℝ] ℝ} (hL : ∀ s, ε (c, s) → L (A.dir (c, s)) < 0) :
    ∀ᶠ z in 𝓝 (A.point (c, 0)), z ∈ classSet A ε → z ≠ A.point (c, 0) →
      L (z - A.point (c, 0)) < 0 := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s, ε (c, s) → L (A.arcPoint (c, s) t - A.point (c, 0)) < 0 := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : ε (c, s)
    · have h2 := (L.hasFDerivAt.comp_hasDerivAt 0 (A.hasDerivAt_branch (c, s)))
      have h3 := h2.tendsto_slope_zero_right
      filter_upwards [h3.eventually (gt_mem_nhds (hL s hs)), self_mem_nhdsWithin] with t h4 ht _
      have h5 : A.curve (A.comp (c, s)) (A.par (c, s)) = A.point (c, 0) := A.point_eq c s
      simp only [Function.comp_apply, zero_add, mul_zero, add_zero, h5, smul_eq_mul] at h4
      rw [map_sub]
      exact (pos_iff_neg_of_mul_neg h4).1 (inv_pos.2 ht)
    · exact .of_forall fun t h => absurd h hs
  obtain ⟨η, hη, h2⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h1
  filter_upwards [eventually_exists_of_mem_classSet (A := A) hε c hη] with z hz h3 h4
  obtain ⟨s, hs, t, ht, rfl⟩ := hz h3 h4
  exact h2 ht s hs

end FurtherNotions.TwistCurve
