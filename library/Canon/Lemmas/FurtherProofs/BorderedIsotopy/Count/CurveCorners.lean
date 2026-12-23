/-
The corners of the class of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Juxtaposition
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.DomainWinding
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CircleJump

/-!
# The corners of the class of a twisted curve

Over the left edge of the strip the tautological map of a twisted curve runs on the torus of the
β-circles, over the right one in the α-curves.  So its windings jump across a β-circle by the
passages of one path, and at a crossing their alternating sum is the number of points of the first
generator there less that of the second.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.exists_isBoundaryLift_beta`: the path on the β-circles.
* `BorderedFloer.Isotopy.IsSimpleCurve.hasCornerJumps`: the corners.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The β-circles are a family of curves. -/
theorem isCurveFamily_beta (H : AnalyticBorderedDiagram Z) : CurveFamily.IsCurveFamily H.beta where
  injective j := (H.circle_spec.1 j).1.isEmbedding.injective
  disjoint := H.circle_spec.2.2.1
  contMDiff j := ((H.circle_spec.1 j).1.contMDiff.of_le (by simp)).comp
    (contMDiff_circleExp.of_le le_top)
  velocity_ne_zero j s := DomainFiniteness.velocity_ne_zero (H.circle_spec.1 j).1 s

/-- An unordered tuple with a point on each of as many disjoint sets as it has points is on their
torus. -/
theorem mem_torus_of_forall_exists {S : Type*} [TopologicalSpace S] {d : ℕ} {b : Fin d → Set S}
    (hb : Pairwise (Function.onFun Disjoint b)) {s : SymmetricProductSpace S d}
    (hs : ∀ j, ∃ a ∈ points s, a ∈ b j) : s ∈ torus b := by
  choose a ha hab using hs
  have hinj : Function.Injective a := fun i j e => by
    by_contra hne
    exact Set.disjoint_left.1 (hb hne) (hab i) (e ▸ hab j)
  refine ⟨a, hab, SymmetricProductSpace.ext ?_⟩
  rw [points_mk, ← Fin.univ_val_map]
  refine Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset (Finset.univ.nodup.map hinj)).2 fun c hc => ?_) (by simp [card_points])
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hc
  exact ha j

variable {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- Over the left arc the tautological map runs on the torus of the β-circles. -/
theorem IsSimpleCurve.mem_torus_beta (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    diskExtension w z ∈ torus (range ∘ H.beta) := by
  refine mem_torus_of_forall_exists (isCurveFamily_beta H.1).disjoint fun j => ?_
  rcases hre.eq_or_lt with hre | hre
  · have him : z.im = 1 ∨ z.im = -1 := by
      have : ‖z‖ * ‖z‖ = z.re * z.re + z.im * z.im := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; ring
      rw [hz, hre] at this
      exact mul_self_eq_one_iff.1 (by linarith)
    rcases him with hi | hi
    · obtain ⟨a, ha, hj⟩ := (y.2.2.1 j).exists
      rw [show z = Complex.I from Complex.ext (by simpa using hre) (by simpa using hi)]
      exact ⟨a, ((h.points_end hw).2.2 a).2 ha, hj⟩
    · obtain ⟨a, ha, hj⟩ := (x.2.2.1 j).exists
      rw [show z = -Complex.I from Complex.ext (by simpa using hre) (by simpa using hi)]
      exact ⟨a, ((h.points_end hw).1.2 a).2 ha, hj⟩
  · obtain ⟨c, s, hside, -, hs, hsw⟩ := h.exists_fibre hw hz hre.ne
    obtain ⟨q, ⟨hq, hv, hj⟩, -⟩ := (h.monotone c.im).1 j
    have hc : c.re = 0 := (hside.resolve_left fun hh => hh.1.not_gt hre).2
    refine ⟨u q, ?_, hj⟩
    rw [hsw]
    exact Multiset.mem_map.2 ⟨q, (hs q).2 ⟨hq, hv.trans (Complex.ext (by simp [hc]) (by simp))⟩, rfl⟩

/-- **The path on the β-circles.** -/
theorem IsSimpleCurve.exists_isBoundaryLift_beta (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) :
    ∃ vb, IsBoundaryLift H.beta w (π / 2) (3 * π / 2) vb :=
  exists_isBoundaryLift (isCurveFamily_beta H.1) fun t ht =>
    h.mem_torus_beta hw (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))

/-- **The jumps.** Across a β-circle at a point off the α-curves the multiplicities jump by the
passages of the path. -/
theorem IsSimpleCurve.hasJump_beta (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) {vb : Fin H.genus → ℝ → ℝ}
    (hvb : IsBoundaryLift H.beta w (π / 2) (3 * π / 2) vb) {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, HasWindingAt a w (n a)) {j : Fin H.genus} {θ : ℝ}
    (hθ : H.beta j (Circle.exp θ) ∉ H.alphaSet) :
    HasJump n (H.beta j) θ (crossCount θ (vb j (π / 2)) (vb j (3 * π / 2))) :=
  hasJump_circle (isCurveFamily_beta H.1) (DomainFiniteness.isClosed_alphaSet H.1) hvb
    (fun t ht P hP i => (h.points_mem hw (Complex.norm_exp_ofReal_mul_I t)).1 (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht) _ (hP ▸ mem_points_mk.2 ⟨i, rfl⟩)) hn hθ

/-- Next to a crossing the jump across the curve along the real axis of a chart is the difference
of the values in the two quarters at it. -/
theorem eventually_hasJump_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {A B : Set S} {f : S → ℤ}
    (hf : ∀ a ∉ A ∪ B, ∀ b ∈ connectedComponentIn (A ∪ B)ᶜ a, f b = f a) {c : Circle → S} {θ : ℝ}
    (hc : IndexAdditivity.IsBranch A c θ) {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening 1 p Ψ) {r : ℝ} (hr : 0 < r)
    (hpar : ∀ u : ℝ, |u| < 1 → Ψ.symm u = c (Circle.exp (θ + r * u)))
    (hax : ∀ a ∈ Ψ.source, (a ∈ A ↔ (Ψ a).im = 0) ∧ (a ∈ B ↔ (Ψ a).re = 0)) :
    (∀ᶠ t in 𝓝[>] θ, ∀ m, HasJump f c t m → m = f (quadrantPoint (CornerChart.onUniv Ψ) 0) -
      f (quadrantPoint (CornerChart.onUniv Ψ) 3)) ∧
    ∀ᶠ t in 𝓝[<] θ, ∀ m, HasJump f c t m → m = f (quadrantPoint (CornerChart.onUniv Ψ) 1) -
      f (quadrantPoint (CornerChart.onUniv Ψ) 2) := by
  set Q := quadrantPoint (CornerChart.onUniv Ψ)
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  have hv3 : (3 : ZMod 4).val = 3 := rfl
  have hone : ∀ a ∉ A ∪ B, ∀ b ∈ connectedComponentIn (A ∪ B)ᶜ a, (1 : S → ℤ) b = 1 :=
    fun _ _ _ _ => rfl
  have hform : ∀ {t : ℝ} {m : ℤ}, HasJump f c t m → IndexAdditivity.sideForm f 1 c t = -m :=
    fun {t m} hm => Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq (by
      filter_upwards [hm] with ε hε
      simp only [IndexAdditivity.crossPair, Pi.one_apply, mul_one]
      omega))
  have hquarter : ∀ᶠ t in 𝓝 θ,
      (θ < t → IndexAdditivity.sideForm f 1 c t = IndexAdditivity.crossPair f 1 (Q 3) (Q 0)) ∧
      (t < θ → IndexAdditivity.sideForm f 1 c t = IndexAdditivity.crossPair f 1 (Q 2) (Q 1)) := by
    filter_upwards [hc.smooth, Ioo_mem_nhds (show θ - r < θ by linarith)
      (show θ < θ + r by linarith)] with t ht hI
    set u := (t - θ) / r with hu
    have hut : θ + r * u = t := by rw [hu, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
    have hu1 : |u| < 1 := by
      rw [hu, abs_div, abs_of_pos hr, div_lt_one hr, abs_lt]
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
    have hub : (u : ℂ) ∈ ball (0 : ℂ) 1 := by simpa using hu1
    have hl : ∀ᶠ e : ℝ in 𝓝 0, Ψ.symm ((u : ℂ) + e * 1) = c (Circle.exp (t + r * e)) := by
      have hcu : ContinuousAt (fun e : ℝ => |u + e|) 0 := by fun_prop
      filter_upwards [hcu.preimage_mem_nhds (Iio_mem_nhds (by simpa using hu1))] with e he
      have := hpar (u + e) he
      rw [show (u : ℂ) + e * 1 = ((u + e : ℝ) : ℂ) by push_cast; ring, this, ← hut]
      congr 2
      ring
    have hre : ∀ p : ℝ → Prop, (∀ᶠ x in 𝓝 u, p x) → ∀ᶠ z in 𝓝 (u : ℂ), p z.re := fun p hp =>
      (Complex.continuous_re.tendsto' (u : ℂ) u (by simp)).eventually hp
    constructor <;> intro hsign
    · have hu0 : 0 < u := div_pos (by linarith) hr
      refine IndexAdditivity.sideForm_eq_of_quarters hf hone hΨ hax ht hr one_ne_zero hub hl ?_ ?_
      all_goals
        filter_upwards [hre _ (eventually_gt_nhds hu0), isOpen_ball.mem_nhds hub] with z hz hzb hzi
        rw [Manifold3.mem_sector_iff]
        exact ⟨mem_ball_zero_iff.1 hzb, by simpa [hv3] using hz, by simpa [hv3] using hzi⟩
    · have hu0 : u < 0 := div_neg_of_neg_of_pos (by linarith) hr
      refine IndexAdditivity.sideForm_eq_of_quarters hf hone hΨ hax ht hr one_ne_zero hub hl ?_ ?_
      all_goals
        filter_upwards [hre _ (eventually_lt_nhds hu0), isOpen_ball.mem_nhds hub] with z hz hzb hzi
        rw [Manifold3.mem_sector_iff]
        exact ⟨mem_ball_zero_iff.1 hzb, by simpa [hv1, hv2] using hz,
          by simpa [hv1, hv2] using hzi⟩
  constructor
  · filter_upwards [nhdsWithin_le_nhds hquarter, self_mem_nhdsWithin] with t ht ht' m hm
    have := (hform hm).symm.trans (ht.1 ht')
    simp only [IndexAdditivity.crossPair, Pi.one_apply, mul_one] at this
    omega
  · filter_upwards [nhdsWithin_le_nhds hquarter, self_mem_nhdsWithin] with t ht ht' m hm
    have := (hform hm).symm.trans (ht.2 ht')
    simp only [IndexAdditivity.crossPair, Pi.one_apply, mul_one] at this
    omega

/-- **The corners.** At each crossing the alternating sum of the multiplicities is the number of
points of the first generator there less that of the second. -/
theorem IsSimpleCurve.hasCornerJumps (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {n : H.Surface → ℤ} (hn : H.IsDomain Pm Pp u v n) : IndexAdditivity.HasCornerJumps n x y := by
  classical
  obtain ⟨w, hw, hn⟩ := hn
  have hfam := isCurveFamily_beta H.1
  obtain ⟨vb, hvb⟩ := h.exists_isBoundaryLift_beta hw
  have hreg : ∀ a ∉ H.betaSet ∪ H.alphaSet,
      ∀ b ∈ connectedComponentIn (H.betaSet ∪ H.alphaSet)ᶜ a, n b = n a := by
    rw [union_comm]
    exact fun a ha b hb => Adjunction.domain_eq_of_mem h ⟨w, hw, hn⟩ ha hb
  have hends := h.points_end hw
  have hcount : ∀ {z : ℂ} {g : H.Generator}, (points (diskExtension w z)).Nodup ∧
      (∀ a, a ∈ points (diskExtension w z) ↔ a ∈ g.1) → ∀ a,
      ((points (diskExtension w z)).count a : ℤ) = g.1.indicator 1 a := fun {z g} hz a => by
    by_cases ha : a ∈ g.1
    · rw [indicator_of_mem ha, Multiset.count_eq_one_of_mem hz.1 ((hz.2 a).2 ha)]
      rfl
    · rw [indicator_of_notMem ha, Multiset.count_eq_zero_of_notMem fun hh => ha ((hz.2 a).1 hh)]
      rfl
  have key : DomainBoundary.HasCorners H.betaSet H.alphaSet n (diskExtension w Complex.I)
      (diskExtension w (-Complex.I)) := by
    intro p hp
    obtain ⟨j, σ, rfl⟩ := mem_iUnion.1 hp.1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective σ
    have hne : H.beta j (Circle.exp θ) ≠ H.puncture := fun e =>
      Set.disjoint_left.1 (H.circle_spec.1 j).2 ⟨_, rfl⟩ (e ▸ H.endChart_spec.1)
    obtain ⟨i, τ, hi⟩ := DomainFiniteness.exists_alphaCurve H.1 hp.2 hne
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective τ
    obtain ⟨r, -, Ψ, hr, -, hΨ, hpar, -, hax⟩ := IndexAdditivity.exists_chart_of_crossing
      (IndexAdditivity.isBranch_beta H.1 j θ)
      (IndexAdditivity.isBranch_alphaCurve H.1 i (hi ▸ hne)) hi.symm fun e =>
        IndexAdditivity.transverse_alphaCurve H.1 i j hi (by
          rw [← neg_eq_zero, ← Complex.conj_im, map_mul, Complex.conj_conj, mul_comm]
          exact e)
    refine ⟨Ψ, hΨ, hax, ?_⟩
    obtain ⟨hjr, hjl⟩ := eventually_hasJump_eq hreg (IndexAdditivity.isBranch_beta H.1 j θ) hΨ hr
      hpar hax
    -- next to the crossing the circle leaves the α-curves
    have hoff : ∀ᶠ t in 𝓝[≠] θ, H.beta j (Circle.exp t) ∉ H.alphaSet := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioo_mem_nhds (show θ - r < θ by linarith) (show θ < θ + r by linarith)]
        with t ht hne hmem
      have hu : |(t - θ) / r| < 1 := by
        rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hz : (((t - θ) / r : ℝ) : ℂ) ∈ Ψ.target := by
        rw [hΨ.target_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact hu
      have h := (hax _ (Ψ.map_target hz)).2.1 (by
        rw [hpar _ hu, mul_div_cancel₀ _ hr.ne', add_sub_cancel]
        exact hmem)
      rw [Ψ.right_inv hz, Complex.ofReal_re, div_eq_zero_iff] at h
      exact hne (sub_eq_zero.1 (h.resolve_right hr.ne'))
    set s := fun k => vb k (π / 2)
    set t := fun k => vb k (3 * π / 2)
    obtain ⟨Ns, δs, hδs, hsl, hsr⟩ := DomainBoundary.exists_floor_eventually (s j) θ
    obtain ⟨Nt, δt, hδt, htl, htr⟩ := DomainBoundary.exists_floor_eventually (t j) θ
    have hl := ((hjl.and hsl).and htl).and
      (hoff.filter_mono (nhdsWithin_mono _ fun _ => ne_of_lt))
    have hr' := ((hjr.and hsr).and htr).and
      (hoff.filter_mono (nhdsWithin_mono _ fun _ => ne_of_gt))
    obtain ⟨t₁, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl.exists
    obtain ⟨t₂, ⟨⟨k1, k2⟩, k3⟩, k4⟩ := hr'.exists
    have el := h1 _ (h.hasJump_beta hw hvb hn h4)
    have er := k1 _ (h.hasJump_beta hw hvb hn k4)
    simp only [crossCount] at el er
    rw [show vb j (π / 2) = s j from rfl, show vb j (3 * π / 2) = t j from rfl] at el er
    rw [h2, h3] at el
    rw [k2, k3] at er
    have hs := hvb.2 (π / 2) (left_mem_Icc.2 pi_div_two_le_three_pi_div_two)
    have ht := hvb.2 (3 * π / 2) (right_mem_Icc.2 pi_div_two_le_three_pi_div_two)
    rw [exp_pi_div_two_mul_I'] at hs
    rw [ModelDisk.exp_three_pi_div_two_mul_I] at ht
    rw [← hs, ← ht, count_points_mk_curves hfam, count_points_mk_curves hfam]
    have e1 : (if Circle.exp (s j) = Circle.exp θ then (1 : ℤ) else 0) = δs := by
      split_ifs with h
      · exact (hδs.1 h).symm
      · exact (hδs.2 h).symm
    have e2 : (if Circle.exp (t j) = Circle.exp θ then (1 : ℤ) else 0) = δt := by
      split_ifs with h
      · exact (hδt.1 h).symm
      · exact (hδt.2 h).symm
    rw [e1, e2]
    simp only [CornerChart.alternatingSum]
    omega
  intro p hp
  obtain ⟨Ψ, hΨ, hax, hΨs⟩ := key.swap p hp
  exact ⟨Ψ, hΨ, hax, hΨs.trans (by rw [hcount hends.1, hcount hends.2])⟩

end BorderedFloer.Isotopy
