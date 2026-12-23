/-
The oriented bifold atlas, with a metric, of the three-sphere along a web and the Hopf link.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Canon.Lemmas.GaugeAnalysis.WebAtlas.HopfWeb
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SpaceAtlas
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The atlas of the pair of the sphere and a web with the Hopf link

For a ball at infinity disjoint from the web, charts of space along the web inside a large ball
and charts along the link inside the small ball at infinity together cover the sphere.  They meet
only off the singular set.  Bump functions at finitely many points, constant near the vertices,
give a metric.

## Main results

* `GaugeAnalysis.WebAtlas.exists_sharpAtlas`: the atlas and its metric, for every ball radius.
* `GaugeAnalysis.WebAtlas.exists_isBallRadius`: ball radii exist.
-/

open scoped ContDiff Topology Manifold
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

attribute [local instance] fact_four

/-- Every web is disjoint from a ball at infinity. -/
theorem exists_isBallRadius (K : Web) : ∃ r, IsBallRadius K r := by
  obtain ⟨R, hR⟩ := K.isCompact_carrier.isBounded.exists_pos_norm_le
  refine ⟨1 / (2 * R), by have := hR.1; positivity, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have h1 := norm_mul_norm_eq_one he.symm
  have h2 : ‖y‖ ≤ 1 / (2 * R) := mem_closedBall_zero_iff.1 hy
  have := mul_le_mul (hR.2 x hx) h2 (norm_nonneg _) hR.1.le
  rw [h1] at this
  have hR1 := hR.1.ne'
  field_simp at this
  norm_num at this

variable {K : Web} {r : ℝ}

/-- A web disjoint from the ball at infinity lies in the ball of the inverse radius. -/
theorem norm_mul_lt_one (h : IsBallRadius K r) {x : E3} (hx : x ∈ K.carrier) :
    ‖x‖ * r < 1 := by
  by_contra hge
  have hx0 : x ≠ 0 := fun e => hge (by rw [e, norm_zero, zero_mul]; exact one_pos)
  rcases exists_coordinates (toSphere x) with ⟨-, y, -, hy⟩ | ⟨z, hz, hzx⟩ | ⟨y, hy0, hy⟩
  · refine Set.disjoint_left.1 h.2 (mem_image_of_mem _ hx) ⟨y, mem_closedBall_zero_iff.2 ?_, hy⟩
    have h1 := norm_mul_norm_eq_one hy.symm
    nlinarith [norm_pos_iff.2 hx0, norm_nonneg y]
  · rw [← signedPoint_true] at hzx
    exact hx0 (signedPoint_injective _ hzx ▸ norm_eq_zero.1 hz)
  · exact Set.disjoint_left.1 h.2 (mem_image_of_mem _ hx)
      ⟨y, mem_closedBall_zero_iff.2 (hy0.le.trans h.1.le), hy⟩

/-- The web and the link, each in its own coordinates. -/
def part (K : Web) (hr : 0 < r) : Bool → Web
  | true => K
  | false => hopfWeb hr

/-- The regions of space covered in the two coordinate systems. -/
def region (r : ℝ) : Bool → Set E3
  | true => ball 0 (2 / r)
  | false => ball 0 r

theorem isOpen_region (r : ℝ) : ∀ b, IsOpen (region r b)
  | true => isOpen_ball
  | false => isOpen_ball

/-- The two coordinate systems. -/
def coordMap (b : Bool) : E3 → ThreeSphere := signedPoint (standardSigns b)

/-- In each region the singular set is the part seen there. -/
theorem coordMap_mem_iff (h : IsBallRadius K r) {b : Bool} {x : E3} (hx : x ∈ region r b) :
    coordMap b x ∈ sharpSet K r ↔ x ∈ (part K h.1 b).carrier := by
  cases b <;> simp only [coordMap, signedPoint_true, signedPoint_false, sharpSet, part,
    carrier_hopfWeb, region, mem_ball_zero_iff] at hx ⊢
  · refine ⟨?_, fun hh => Or.inr ⟨x, hh, rfl⟩⟩
    rintro (⟨z, hz, he⟩ | ⟨z, hz, he⟩)
    · have h1 := norm_mul_norm_eq_one he
      nlinarith [norm_mul_lt_one h hz, norm_nonneg z]
    · rw [← signedPoint_false] at he
      rwa [← signedPoint_injective _ he]
  · refine ⟨?_, fun hh => Or.inl ⟨x, hh, rfl⟩⟩
    rintro (⟨z, hz, he⟩ | ⟨z, hz, he⟩)
    · rw [← signedPoint_true] at he
      rwa [← signedPoint_injective _ he]
    · have h1 := norm_mul_norm_eq_one he.symm
      have h2 := norm_le_of_mem_hopfWeb h.1 hz
      have h3 := mul_le_mul hx.le h2 (norm_nonneg _) (by have := h.1; positivity)
      rw [h1] at h3
      have hne := h.1.ne'
      field_simp at h3
      norm_num at h3

/-- The two coordinate systems meet only off the singular set. -/
theorem notMem_part_of_eq (h : IsBallRadius K r) {b b' : Bool} (hb : b ≠ b') {x y : E3}
    (hx : x ∈ region r b) (hy : y ∈ region r b') (he : coordMap b x = coordMap b' y) :
    x ∉ (part K h.1 b).carrier := by
  intro hxK
  have hyK : y ∈ (part K h.1 b').carrier :=
    (coordMap_mem_iff h hy).1 (he ▸ (coordMap_mem_iff h hx).2 hxK)
  have key : ∀ z w : E3, z ∈ K.carrier → w ∈ hopfLink r → toSphere z = fromInfinity w → False := by
    intro z w hz hw e
    have h1 := norm_mul_norm_eq_one e
    nlinarith [norm_mul_lt_one h hz, norm_le_of_mem_hopfWeb h.1 hw, norm_nonneg z, h.1]
  cases b <;> cases b' <;>
    simp only [coordMap, signedPoint_true, signedPoint_false, part, carrier_hopfWeb,
      ne_eq, not_true_eq_false] at hb he hxK hyK
  · exact key y x hyK hxK he.symm
  · exact key x y hxK hyK he

/-- The two regions cover the sphere. -/
theorem exists_region (h : IsBallRadius K r) (p : ThreeSphere) :
    ∃ b, ∃ x ∈ region r b, coordMap b x = p := by
  have hr := h.1
  rcases exists_coordinates p with ⟨⟨x, hx⟩, y, -, hy⟩ | ⟨x, hx0, hx⟩ | ⟨y, hy0, hy⟩
  · by_cases hlt : ‖y‖ < r
    · exact ⟨false, y, mem_ball_zero_iff.2 hlt, by rw [coordMap, signedPoint_false, hy]⟩
    · refine ⟨true, x, mem_ball_zero_iff.2 ?_, by rw [coordMap, signedPoint_true, hx]⟩
      have h1 := norm_mul_norm_eq_one (hx.trans hy.symm)
      rw [lt_div_iff₀ hr]
      nlinarith [norm_nonneg x, not_lt.1 hlt]
  · exact ⟨true, x, mem_ball_zero_iff.2 (by rw [hx0]; positivity),
      by rw [coordMap, signedPoint_true, hx]⟩
  · exact ⟨false, y, mem_ball_zero_iff.2 (by rw [hy0]; exact hr),
      by rw [coordMap, signedPoint_false, hy]⟩

/-- The chart of a space atlas is a local diffeomorphism at free points. -/
theorem isDiffeoAt_chart {L : Web} (A : BifoldAtlas 3 𝓘(ℝ, E3) E3 L.carrier) {i : A.Index}
    {x : E3} (hx : x ∈ A.domain i) (hf : IsFree (A.axes i) x) : IsDiffeoAt (A.chart i) x := by
  refine ⟨?_, ?_⟩
  · filter_upwards [(A.isOpen_domain i).mem_nhds hx, (isOpen_setOf_isFree _).mem_nhds hf]
      with y hy hyf
    exact contMDiffAt_iff_contDiffAt.1 (A.contMDiffAt_chart i y hy hyf)
  · have := A.bijective_mfderiv i x hx hf
    rwa [mfderiv_eq_fderiv] at this

/-- The coordinates of the sphere are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_coordMap (b : Bool) (x : E3) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡 3) ∞ (coordMap b) x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint) (.of_forall fun y => contMDiff_signedPoint _ y) ?_
  have inj := injective_mfderiv_signedPoint (standardSigns b) x
  let L : E3 →L[ℝ] E3 := mfderiv 𝓘(ℝ, E3) (𝓡 3) (signedPoint (standardSigns b)) x
  exact ⟨inj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 inj⟩

/-- Charts of space along the two parts, put on the sphere, form a positive atlas of the singular
pair whose charts are smooth away from the vertices and in normal coordinates. -/
theorem exists_atlas (h : IsBallRadius K r) :
    ∃ A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r), IsPositiveAtlas A ∧
      (∀ i, Convex ℝ (A.domain i)) ∧
      (∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ toSphere '' K.vertices →
        SmoothNear (fun y => (A.chart i y : Four)) x) ∧
      ∀ p ∈ sharpSet K r, A.IsConicalAt p := by
  choose A hpos hsm hconv hcov using fun b => exists_spaceAtlas (part K h.1 b) (isOpen_region r b)
  let ι : Type := Σ b, {i : (A b).Index // MapsTo ((A b).chart i) ((A b).domain i) (region r b)}
  have hcone : ∀ p ∈ sharpSet K r, ∃ (i : ι) (φ : E3 → E3) (ψ : E3 → ThreeSphere) (q : E3 → E3),
      φ 0 ∈ (A i.1).domain i.2.1 ∧ coordMap i.1 ((A i.1).chart i.2.1 (φ 0)) = p ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ φ 0 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡 3) ∞ ψ 0 ∧
      IsSquareAcross {k ∈ (A i.1).axes i.2.1 | φ 0 k = 0} q ∧
      ∀ᶠ v in 𝓝 0, coordMap i.1 ((A i.1).chart i.2.1 (φ v)) = ψ (q v) := by
    intro p hp
    obtain ⟨b, x, hx, rfl⟩ := exists_region h p
    obtain ⟨j, -, hj, hc⟩ := hcov b x hx
    obtain ⟨φ, ψ, q, h0, hφx, hφ, hψ, hq, he⟩ := hc ((coordMap_mem_iff h hx).1 hp)
    exact ⟨⟨b, j, hj⟩, φ, coordMap b ∘ ψ, q, h0, congrArg (coordMap b) hφx,
      hφ.isLocalDiffeomorphAt, hψ.comp _ _ (isLocalDiffeomorphAt_coordMap b (ψ 0)), hq,
      he.mono fun v hv => congrArg (coordMap b) hv⟩
  refine ⟨
    { Index := ι
      axes := fun i => (A i.1).axes i.2.1
      card_axes := fun i => (A i.1).card_axes i.2.1
      domain := fun i => (A i.1).domain i.2.1
      isOpen_domain := fun i => (A i.1).isOpen_domain i.2.1
      stable_domain := fun i => (A i.1).stable_domain i.2.1
      chart := fun i x => coordMap i.1 ((A i.1).chart i.2.1 x)
      continuousOn_chart := fun i =>
        (continuous_signedPoint _).comp_continuousOn ((A i.1).continuousOn_chart i.2.1)
      isOpen_image := fun i U hU hUD => by
        rw [← image_image (coordMap i.1) ((A i.1).chart i.2.1), coordMap, image_signedPoint]
        exact ((contDiffOn_coords _).continuousOn.isOpen_inter_preimage (isOpen_half _)
          ((A i.1).isOpen_image i.2.1 U hU hUD)).preimage continuous_subtype_val
      chart_eq_iff := fun i x hx y hy =>
        (signedPoint_injective _).eq_iff.trans ((A i.1).chart_eq_iff i.2.1 x hx y hy)
      chart_mem_iff := fun i x hx =>
        (coordMap_mem_iff h (i.2.2 hx)).trans ((A i.1).chart_mem_iff i.2.1 x hx)
      exists_chart := fun p => by
        obtain ⟨b, x, hx, hxp⟩ := exists_region h p
        obtain ⟨j, ⟨y, hy, hyx⟩, hj, -⟩ := hcov b x hx
        exact ⟨⟨b, j, hj⟩, y, hy, by simp only [hyx, hxp]⟩
      contMDiffAt_chart := fun i x hx hf =>
        (contMDiff_signedPoint _ _).comp x ((A i.1).contMDiffAt_chart i.2.1 x hx hf)
      bijective_mfderiv := fun i x hx hf => by
        have hc := (A i.1).contMDiffAt_chart i.2.1 x hx hf
        have e := mfderiv_comp (I := 𝓘(ℝ, E3)) x
          ((contMDiff_signedPoint (standardSigns i.1) _).mdifferentiableAt (by simp))
          (hc.mdifferentiableAt (by simp))
        have inj : Function.Injective
            (mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun y => coordMap i.1 ((A i.1).chart i.2.1 y)) x) := by
          rw [show (fun y => coordMap i.1 ((A i.1).chart i.2.1 y)) =
            signedPoint (standardSigns i.1) ∘ (A i.1).chart i.2.1 from rfl, e]
          exact (injective_mfderiv_signedPoint _ _).comp
            ((A i.1).bijective_mfderiv i.2.1 x hx hf).1
        refine ⟨inj, ?_⟩
        let L : E3 →L[ℝ] E3 :=
          mfderiv 𝓘(ℝ, E3) (𝓡 3) (fun y => coordMap i.1 ((A i.1).chart i.2.1 y)) x
        exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 inj
      exists_lift := ?_ }, ?_, fun i => hconv i.1 i.2.1, ?_, fun p hp => ?_⟩
  · -- lifts
    rintro ⟨b, i⟩ ⟨b', j⟩ x hx y hy he
    by_cases hb : b = b'
    · subst hb
      obtain ⟨U, ψ, hU, hxU, hUi, hψx, hm, hψ, hc⟩ :=
        (A b).exists_lift i.1 j.1 x hx y hy (signedPoint_injective _ he)
      exact ⟨U, ψ, hU, hxU, hUi, hψx, hm, hψ, fun q hq => congrArg (coordMap b) (hc q hq)⟩
    · have hxK := notMem_part_of_eq h hb (i.2 hx) (j.2 hy) he
      have hyK := notMem_part_of_eq h (Ne.symm hb) (j.2 hy) (i.2 hx) he.symm
      have hfx : IsFree ((A b).axes i.1) x :=
        not_not.1 fun hn => hxK (((A b).chart_mem_iff i.1 x hx).2 hn)
      have hfy : IsFree ((A b').axes j.1) y :=
        not_not.1 fun hn => hyK (((A b').chart_mem_iff j.1 y hy).2 hn)
      obtain ⟨e, hee, hye, -, hes⟩ := (isDiffeoAt_chart (A b') hy hfy).exists_chart
      have hhalf : (coordMap b ((A b).chart i.1 x) : Four) ∈ half (standardSigns b') := by
        rw [he]
        exact signedPoint_mem_half _ _
      have hT : ∀ᶠ q in 𝓝 ((A b).chart i.1 x),
          (coordMap b q : Four) ∈ half (standardSigns b') :=
        (contDiff_signedPoint _).continuous.continuousAt.preimage_mem_nhds
          ((isOpen_half _).mem_nhds hhalf)
      have hTs : SmoothNear (fun q => coords (standardSigns b') (coordMap b q : Four))
          ((A b).chart i.1 x) := by
        filter_upwards [hT] with q hq
        exact ContDiffAt.comp (g := coords (standardSigns b'))
          (f := fun z => (coordMap b z : Four)) q
          ((contDiffOn_coords _).contDiffAt ((isOpen_half _).mem_nhds hq))
          (contDiff_signedPoint _).contDiffAt
      have hcs := (isDiffeoAt_chart (A b) hx hfx).smooth
      have hval : coords (standardSigns b') (coordMap b ((A b).chart i.1 x) : Four) = e y := by
        rw [he, coordMap, coords_signedPoint, hee]
      have hψ : SmoothNear
          (fun q => e.symm (coords (standardSigns b') (coordMap b ((A b).chart i.1 q) : Four))) x :=
        SmoothNear.comp (f := e.symm)
          (g := fun q => coords (standardSigns b') (coordMap b ((A b).chart i.1 q) : Four))
          (hval ▸ (hes _ (e.map_source hye)).smooth) (SmoothNear.comp hTs hcs)
      refine exists_lift_of_eventually (f := fun q => coordMap b ((A b).chart i.1 q))
        (g := fun q => coordMap b' ((A b').chart j.1 q)) ((A b).isOpen_domain i.1)
        ((A b').isOpen_domain j.1) hx hy hψ (by rw [hval, e.left_inv hye]) ?_
      filter_upwards [hcs.contDiffAt.continuousAt.eventually hT,
        (SmoothNear.comp hTs hcs).contDiffAt.continuousAt.preimage_mem_nhds
          (e.open_target.mem_nhds (hval ▸ e.map_source hye))] with q hq hqt
      rw [← hee, e.right_inv hqt]
      exact signedPoint_coords _ hq
  · -- positivity
    intro i x hx hf
    change 0 < (frame (fun y => (coordMap i.1 ((A i.1).chart i.2.1 y) : Four)) x).det
    rw [det_frame_comp (g := fun z => (coordMap i.1 z : Four))
      ((contDiff_signedPoint _).differentiable (by simp) _)
      (isDiffeoAt_chart (A i.1) hx hf).differentiableAt]
    exact mul_pos (hpos i.1 i.2.1 x hx hf) (det_frame_standard_pos _ _)
  · -- smoothness off the vertices
    rintro ⟨b, i⟩ x hx hv
    refine SmoothNear.map (φ := fun z => (coordMap b z : Four)) (contDiff_signedPoint _)
      (hsm b i.1 x hx fun hV => hv ?_)
    cases b
    · exact hV.elim
    · exact ⟨_, hV, by simp [coordMap, signedPoint_true]⟩
  · -- normal coordinates
    obtain ⟨i, φ, ψ, q, h0, hφp, hφ, hψ, hq, he⟩ := hcone p hp
    exact ⟨i, φ, ψ, q, h0, hφp, hφ, hψ, hq, he⟩

/-- An atlas of the sphere whose charts are smooth off the preimages of finitely many points has
a metric. -/
theorem nonempty_metric_sphere {S F : Set ThreeSphere}
    (A : BifoldAtlas 3 (𝓡 3) ThreeSphere S) (hF : F.Finite)
    (hsm : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ F →
      SmoothNear (fun y => (A.chart i y : Four)) x) :
    Nonempty (BifoldMetric A) := by
  classical
  have hloc : ∀ p : ThreeSphere, ∃ (i : A.Index) (ρ : ℝ), 0 < ρ ∧
      Subtype.val ⁻¹' ball (p : Four) ρ ⊆ A.chart i '' A.domain i ∧
      ∀ q ∈ F, q ≠ p → ρ ≤ dist (q : Four) p := by
    intro p
    obtain ⟨i, x, hx, hxp⟩ := A.exists_chart p
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1
      ((A.isOpen_image i _ (A.isOpen_domain i) subset_rfl).inter
        (hF.sdiff (t := {p})).isClosed.isOpen_compl) p ⟨⟨x, hx, hxp⟩, fun hn => hn.2 rfl⟩
    refine ⟨i, ε, hε, fun q hq => (hsub (mem_ball.2 hq)).1, fun q hq hqp => ?_⟩
    by_contra hlt
    exact (hsub (mem_ball.2 (not_le.1 hlt))).2 ⟨hq, hqp⟩
  choose idx ρ hρ himg hfar using hloc
  let f : ∀ p : ThreeSphere, ContDiffBump (p : Four) := fun p =>
    ⟨ρ p / 4, ρ p / 2, by have := hρ p; positivity, by linarith [hρ p]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : ThreeSphere => Subtype.val ⁻¹' ball (p : Four) (ρ p / 2))
    (fun p => isOpen_ball.preimage continuous_subtype_val)
    fun p _ => mem_iUnion.2 ⟨p, mem_ball_self (half_pos (hρ p))⟩
  refine nonempty_metric A (ι := t) (fun a => idx a) (fun a q => f a (q : Four))
    (fun a q => (f a).nonneg) (fun q => ?_) (fun a => ?_) fun a i x hx => ?_
  · obtain ⟨p, hp, hq⟩ := mem_iUnion₂.1 (ht (mem_univ q))
    exact ⟨⟨p, hp⟩, (f p).pos_of_mem_ball hq⟩
  · refine (tsupport_comp_subset_preimage (f a) continuous_subtype_val).trans ?_
    rw [(f a).tsupport_eq]
    exact (preimage_mono (closedBall_subset_ball (half_lt_self (hρ a)))).trans (himg a)
  · refine ContDiffAt.contDiffWithinAt ?_
    by_cases hq : A.chart i x ∈ F
    · obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ z in 𝓝 (A.chart i x : Four), f a z = c := by
        by_cases hqa : A.chart i x = a
        · refine ⟨1, ?_⟩
          filter_upwards [ball_mem_nhds _ (f a).rIn_pos] with z hz
          rw [hqa] at hz
          exact (f a).one_of_mem_closedBall (ball_subset_closedBall hz)
        · refine ⟨0, ?_⟩
          filter_upwards [ball_mem_nhds _ (half_pos (hρ a))] with z hz
          refine (f a).zero_of_le_dist ?_
          have h1 := dist_triangle (A.chart i x : Four) z (a : ThreeSphere)
          have h2 := hfar a _ hq hqa
          rw [mem_ball, dist_comm] at hz
          change ρ a / 2 ≤ dist z _
          linarith
      have hcx : ContinuousAt (fun y => (A.chart i y : Four)) x :=
        continuous_subtype_val.continuousAt.comp
          ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx))
      exact contDiffAt_const.congr_of_eventuallyEq (hcx.eventually hc)
    · exact (f a).contDiff.contDiffAt.comp x (hsm i x hx hq).contDiffAt

/-- For every ball radius the pair of the three-sphere and the web with the Hopf link has an
oriented, positive bifold atlas in normal coordinates, with convex domains and a bifold metric. -/
theorem exists_sharpAtlas (h : IsBallRadius K r) :
    ∃ A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r), A.IsOriented ∧ IsPositiveAtlas A ∧
      (∀ i, Convex ℝ (A.domain i)) ∧ (∀ p ∈ sharpSet K r, A.IsConicalAt p) ∧
      Nonempty (BifoldMetric A) := by
  obtain ⟨A, hpos, hconv, hsm, hcone⟩ := exists_atlas h
  exact ⟨A, isOriented_of_isPositiveAtlas hpos, hpos, hconv, hcone,
    nonempty_metric_sphere A (K.finite_vertices.image _) hsm⟩

end GaugeAnalysis.WebAtlas

end
