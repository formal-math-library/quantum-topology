/-
Paths of tuples deform to moving points that cross a curve transversally.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.PathClass
import Canon.Lemmas.FloerAnalysis.CLS.LoopLift
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.IND.Field
import Canon.Lemmas.FurtherNotions.TriangleChern.DualSpider

/-!
# Crossing numbers exist

A path of tuples of points of a surface whose ends are off an embedded closed curve deforms, with
fixed ends, to points that move along paths transverse to the curve.  In a small disc such a path
is a segment of a chart, moved to a regular value of the height of the curve over it.

## Main results

* `FurtherNotions.TriangleChern.exists_homotopic_transverse`: paths of points.
* `FurtherNotions.TriangleChern.exists_hasCrossingNumber`: paths of tuples have crossing numbers.
-/

noncomputable section

open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.TransverseField FloerTheory.AbsoluteGrading SymmetricProductSpace
open scoped Topology ComplexConjugate Manifold ContDiff

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {γ : Circle → S} {a b c : S}

/-- A crossing has a sign when the two velocities are independent. -/
theorem passSign_ne_zero_iff {p : ℝ → S} {m : ℝ × Circle} : passSign p γ m ≠ 0 ↔
    (conj (velocity γ m.2) * deriv (fun x => chartAt ℂ (γ m.2) (p x)) m.1).im ≠ 0 := by
  have key : ∀ x : ℝ, (SignType.sign x : ℤ) ≠ 0 ↔ x ≠ 0 := fun x => by
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [sign_neg h, h.ne]
    · simp
    · simp [sign_pos h, h.ne']
  exact key _

/-- The path crosses the curve transversally, and not at its ends. -/
def IsTransverse (p : Path a b) (γ : Circle → S) : Prop :=
  ∀ m ∈ meetings p.extend γ, m.1 ∈ Ioo 0 1 ∧ passSign p.extend γ m ≠ 0

/-- A path off the curve is transverse to it. -/
theorem isTransverse_of_disjoint {p : Path a b} (h : Disjoint (range p) (range γ)) :
    IsTransverse p γ := fun m hm =>
  (disjoint_left.1 h (p.extend_range ▸ mem_range_self m.1) ⟨m.2, hm.2.symm⟩).elim

/-- The sign of a crossing depends on the path near it alone, and not on its speed. -/
theorem passSign_ne_zero_of_eventuallyEq {p q : ℝ → S} {m : ℝ × Circle} {r : ℝ}
    (h : p =ᶠ[𝓝 m.1] fun x => q (2 * x - r)) (hq : passSign q γ (2 * m.1 - r, m.2) ≠ 0) :
    passSign p γ m ≠ 0 := by
  have h' : (fun x => chartAt ℂ (γ m.2) (p x)) =ᶠ[𝓝 m.1]
      fun x => chartAt ℂ (γ m.2) (q (2 * x - r)) := h.mono fun x hx =>
    congrArg (chartAt ℂ (γ m.2)) hx
  have e := deriv_comp_mul_left (2 : ℝ) (fun y => chartAt ℂ (γ m.2) (q (y - r))) m.1
  rw [deriv_comp_sub_const (f := fun x => chartAt ℂ (γ m.2) (q x)), Complex.real_smul] at e
  rw [passSign_ne_zero_iff] at hq ⊢
  rw [h'.deriv_eq, e, mul_left_comm, Complex.im_ofReal_mul]
  exact mul_ne_zero two_ne_zero hq

/-- Transverse paths compose. -/
theorem IsTransverse.trans {p : Path a b} {q : Path b c} (hp : IsTransverse p γ)
    (hq : IsTransverse q γ) : IsTransverse (p.trans q) γ := by
  rintro ⟨x, u⟩ ⟨⟨h0, h1⟩, hx⟩
  simp only at h0 h1 hx
  rcases lt_trichotomy x (1 / 2) with h | h | h
  · have hev : (p.trans q).extend =ᶠ[𝓝 x] fun y => p.extend (2 * y - 0) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [Path.extend_trans_of_le_half _ _ (le_of_lt hy), sub_zero]
    obtain ⟨h₁, h₂⟩ := hp (2 * x - 0, u) ⟨⟨by simpa using h0, by simp; linarith⟩,
      hev.self_of_nhds.symm.trans hx⟩
    simp only [sub_zero, mem_Ioo] at h₁
    exact ⟨⟨by linarith, by linarith⟩, passSign_ne_zero_of_eventuallyEq hev h₂⟩
  · rw [h, Path.extend_trans_of_le_half _ _ le_rfl] at hx
    have := (hp (1, u) ⟨by simp, by simpa using hx⟩).1.2
    exact (lt_irrefl _ this).elim
  · have hev : (p.trans q).extend =ᶠ[𝓝 x] fun y => q.extend (2 * y - 1) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      rw [Path.extend_trans_of_half_le _ _ (le_of_lt hy)]
    obtain ⟨h₁, h₂⟩ := hq (2 * x - 1, u) ⟨⟨by simp; linarith, by simp; linarith⟩,
      hev.self_of_nhds.symm.trans hx⟩
    simp only [mem_Ioo] at h₁
    exact ⟨⟨by linarith, by linarith⟩, passSign_ne_zero_of_eventuallyEq hev h₂⟩

/-- A function that is differentiable on an open set of times has small positive regular values. -/
theorem exists_small_regular {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : DifferentiableOn ℝ f U)
    {ε : ℝ} (hε : 0 < ε) : ∃ t ∈ Ioo 0 ε, ∀ θ ∈ U, f θ = t → deriv f θ ≠ 0 := by
  have h0 : volume (f '' {θ | θ ∈ U ∧ deriv f θ = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
      (fun θ hθ => ?_) fun _ _ => by simp [ContinuousLinearMap.det]
    have h := (hf.differentiableAt (hU.mem_nhds hθ.1)).hasDerivAt
    rw [hθ.2] at h
    simpa using h.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨t, ht, ht'⟩ : (Ioo 0 ε \ f '' {θ | θ ∈ U ∧ deriv f θ = 0}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_sdiff_null h0, Real.volume_Ioo]
    simpa using hε
  exact ⟨t, ht, fun θ hθ e h => ht' ⟨θ, ⟨hθ, h⟩, e⟩⟩

section Disc

variable (D : Disc S) {A B : ℂ} (hA : A ∈ ball D.centre D.radius) (hB : B ∈ ball D.centre D.radius)

/-- The segment of the chart between two points of a disc, as a path on the surface. -/
def discSegment : Path ((chartAt ℂ D.base).symm A) ((chartAt ℂ D.base).symm B) :=
  (Path.segment A B).map' ((chartAt ℂ D.base).continuousOn_symm.mono (by
    rw [Path.range_segment]
    exact ((convex_ball _ _).segment_subset hA hB).trans
      (ball_subset_closedBall.trans D.closedBall_subset)))

/-- Its points are in the disc. -/
theorem range_discSegment : range (discSegment D hA hB) =
    (chartAt ℂ D.base).symm '' segment ℝ A B := by
  rw [← Path.range_segment, ← range_comp]
  rfl

/-- Its points at the times from `0` to `1`. -/
theorem discSegment_extend {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (discSegment D hA hB).extend x =
    (chartAt ℂ D.base).symm (A + x * (B - A)) := by
  rw [Path.extend_apply _ hx]
  refine congrArg (chartAt ℂ D.base).symm ?_
  simp [Path.segment, AffineMap.lineMap_apply]
  ring

end Disc

variable [RiemannSurface S]

/-- The sign of a crossing can be read in every chart. -/
theorem passSign_ne_zero_of_chart
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ)) {p : ℝ → S} {q : S}
    {m : ℝ × Circle} (hm : p m.1 = γ m.2) (hq : γ m.2 ∈ (chartAt ℂ q).source)
    (hp : ContinuousAt p m.1) {w : ℂ} (hw : HasDerivAt (fun x => chartAt ℂ q (p x)) w m.1)
    (h : (conj (coordVelocity γ q m.2) * w).im ≠ 0) : passSign p γ m ≠ 0 := by
  rw [passSign_ne_zero_iff]
  set φ := chartAt ℂ q
  set ψ := chartAt ℂ (γ m.2)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas q
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas (γ m.2)
  have hs := mem_chart_source ℂ (γ m.2)
  have h1 : HasDerivAt (fun x => ψ (p x)) (deriv (ψ ∘ φ.symm) (φ (γ m.2)) * w) m.1 := by
    refine ((ChartChange.hasStrictDerivAt hφ hψ hq hs).hasDerivAt.comp_of_eq m.1 hw
      (by rw [hm])).congr_of_eventuallyEq ?_
    filter_upwards [hp.preimage_mem_nhds (φ.open_source.mem_nhds (hm ▸ hq))] with x hx
    simp [φ.left_inv hx]
  rw [h1.deriv]
  intro h0
  refine h ?_
  have e : component (fun _ => deriv (ψ ∘ φ.symm) (φ (γ m.2)) * w) φ (γ m.2) = w := by
    rw [component, ← mul_assoc, ChartChange.deriv_mul_deriv hφ hψ hφ hq hs hq,
      ChartChange.deriv_self hq, one_mul]
  have := im_component hγ hq fun _ => deriv (ψ ∘ φ.symm) (φ (γ m.2)) * w
  rwa [h0, mul_zero, e] at this

/-- **Transverse segments.**  Two points of a disc off the curve are joined in it by a path that is
transverse to the curve. -/
theorem exists_isTransverse_in_disc (D : Disc S)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ)) (hcl : IsClosed (range γ))
    (ha : a ∈ D.set) (hb : b ∈ D.set) (haγ : a ∉ range γ) (hbγ : b ∉ range γ) :
    ∃ p : Path a b, range p ⊆ D.set ∧ IsTransverse p γ := by
  set φ := chartAt ℂ D.base with hφ
  obtain ⟨A, hA, rfl⟩ := ha
  obtain ⟨B, hB, rfl⟩ := hb
  rcases eq_or_ne A B with rfl | hAB
  · exact ⟨Path.refl _, by simpa [Path.refl_range] using ⟨A, hA, rfl⟩,
      isTransverse_of_disjoint (by simpa [Path.refl_range] using haγ)⟩
  have htar : ball D.centre D.radius ⊆ φ.target :=
    ball_subset_closedBall.trans D.closedBall_subset
  -- small balls about the two ends, off the curve
  have hsmall : ∀ C ∈ ball D.centre D.radius, φ.symm C ∉ range γ → ∃ ε > 0, ball C ε ⊆
      ball D.centre D.radius ∩ φ.symm ⁻¹' (range γ)ᶜ := fun C hC hCγ =>
    nhds_basis_ball.mem_iff.1 (inter_mem (isOpen_ball.mem_nhds hC)
      ((φ.continuousAt_symm (htar hC)).preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hCγ)))
  obtain ⟨εA, hεA, hballA⟩ := hsmall A hA haγ
  obtain ⟨εB, hεB, hballB⟩ := hsmall B hB hbγ
  set v := B - A
  have hv : v ≠ 0 := sub_ne_zero.2 hAB.symm
  -- the height of the curve over the segment
  set U : Set ℝ := {θ | γ (Circle.exp θ) ∈ φ.source}
  have hU : IsOpen U := φ.open_source.preimage hγ.continuous
  set f : ℝ → ℝ := fun θ => (conj v * (φ (γ (Circle.exp θ)) - A)).im / Complex.normSq v
  have hder : ∀ θ ∈ U, HasDerivAt f
      ((conj v * coordVelocity γ D.base (Circle.exp θ)).im / Complex.normSq v) θ := fun θ hθ => by
    have h := ((hasDerivAt_coordVelocity hγ hθ).sub_const A).const_mul (conj v)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h).div_const _
  obtain ⟨t, ht, hreg⟩ := exists_small_regular hU
    (fun θ hθ => (hder θ hθ).differentiableAt.differentiableWithinAt)
    (div_pos (lt_min hεA hεB) (norm_pos_iff.2 hv))
  have hreg' : ∀ (x : ℝ) (u : Circle), γ u ∈ φ.source → φ (γ u) = A + t * Complex.I * v + x * v →
      (conj (coordVelocity γ D.base u) * v).im ≠ 0 := fun x u hu e => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h := hreg θ hu (by
      simp only [f, e]
      rw [show conj v * (A + t * Complex.I * v + x * v - A) =
        (Complex.normSq v : ℂ) * (t * Complex.I + x) by rw [Complex.normSq_eq_conj_mul_self]; ring,
        Complex.im_ofReal_mul, mul_div_cancel_left₀ _ (Complex.normSq_pos.2 hv).ne']
      simp)
    rw [(hder θ hu).deriv] at h
    intro h0
    refine h (div_eq_zero_iff.2 (Or.inl ?_))
    rw [← neg_eq_zero, ← Complex.conj_im, map_mul, Complex.conj_conj, mul_comm]
    exact h0
  set w : ℂ := t * Complex.I * v
  have hw : ‖w‖ < min εA εB := by
    have h := (lt_div_iff₀ (norm_pos_iff.2 hv)).1 ht.2
    simpa [w, abs_of_pos ht.1] using h
  have hA' : A + w ∈ ball A εA := by simpa using hw.trans_le (min_le_left _ _)
  have hB' : B + w ∈ ball B εB := by simpa using hw.trans_le (min_le_right _ _)
  have mA := (hballA hA').1
  have mB := (hballB hB').1
  have hoff : ∀ {C C' : ℂ} (hC : C ∈ ball D.centre D.radius)
      (hC' : C' ∈ ball D.centre D.radius), segment ℝ C C' ⊆ φ.symm ⁻¹' (range γ)ᶜ →
      IsTransverse (discSegment D hC hC') γ := fun hC hC' h =>
    isTransverse_of_disjoint (disjoint_left.2 fun x hx => by
      rw [range_discSegment] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact h hy)
  have hmem : ∀ {C C' : ℂ} (hC : C ∈ ball D.centre D.radius) (hC' : C' ∈ ball D.centre D.radius),
      range (discSegment D hC hC') ⊆ D.set := fun hC hC' => by
    rw [range_discSegment]
    exact image_mono ((convex_ball _ _).segment_subset hC hC')
  refine ⟨(discSegment D hA mA).trans ((discSegment D mA mB).trans (discSegment D mB hB)),
    range_trans_subset (hmem _ _) (range_trans_subset (hmem _ _) (hmem _ _)),
    (hoff _ _ ?_).trans (IsTransverse.trans ?_ (hoff _ _ ?_))⟩
  · exact fun y hy => (hballA ((convex_ball _ _).segment_subset (mem_ball_self hεA) hA' hy)).2
  · rintro ⟨x, u⟩ ⟨hx, hxu⟩
    simp only at hx hxu
    have hpt : ∀ y ∈ Icc (0 : ℝ) 1, A + w + y * v ∈ φ.target ∧
        (discSegment D mA mB).extend y = φ.symm (A + w + y * v) := fun y hy => by
      have e : A + w + y * v = A + w + y * (B + w - (A + w)) := by ring
      rw [discSegment_extend D mA mB hy, e]
      refine ⟨htar ?_, rfl⟩
      simpa using (convex_ball _ _).add_smul_sub_mem mA mB hy
    have hu : γ u ∈ φ.source ∧ φ (γ u) = A + w + x * v := by
      rw [← hxu, (hpt x hx).2]
      exact ⟨φ.map_target (hpt x hx).1, φ.right_inv (hpt x hx).1⟩
    have hx' : x ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hx.1.lt_of_ne fun h => (hballA hA').2 ⟨u, ?_⟩,
        hx.2.lt_of_ne fun h => (hballB hB').2 ⟨u, ?_⟩⟩
      · rw [← hxu, ← h, Path.extend_zero]
      · rw [← hxu, h, Path.extend_one]
    refine ⟨hx', passSign_ne_zero_of_chart hγ hxu hu.1 (Path.continuous_extend _).continuousAt
      (w := v) ?_ (hreg' x u hu.1 hu.2)⟩
    refine HasDerivAt.congr_of_eventuallyEq (f := fun y : ℝ => A + w + y * v) ?_ ?_
    · simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const v).const_add (A + w)
    · filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
      have := hpt y (Ioo_subset_Icc_self hy)
      rw [this.2]
      exact φ.right_inv this.1
  · exact fun y hy => (hballB ((convex_ball _ _).segment_subset hB' (mem_ball_self hεB) hy)).2

section Family

variable {n : ℕ} {e : Fin n → Circle → S}

/-- **Transverse deformations.**  A path with ends off a circle of a family is homotopic, with fixed
ends, to one that is transverse to the circle. -/
theorem exists_homotopic_transverse (he : IsCurveFamily e) (k : Fin n) (p : Path a b)
    (ha : a ∉ range (e k)) (hb : b ∉ range (e k)) :
    ∃ q : Path a b, p.Homotopic q ∧ IsTransverse q (e k) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hcl : IsClosed (range (e k)) := (isCompact_range (he.continuous k)).isClosed
  refine forall_path_of_cover (V := (range (e k))ᶜ)
    ((dense_compl_iUnion_range he).mono (compl_subset_compl.2 (subset_iUnion (range ∘ e) k)))
    (fun a b p => ∃ q : Path a b, p.Homotopic q ∧ IsTransverse q (e k))
    (fun a b p p' h ⟨q, hq, ht⟩ => ⟨q, h.symm.trans hq, ht⟩)
    (fun a b c p p' _ _ _ ⟨q, hq, ht⟩ ⟨q', hq', ht'⟩ => ⟨q.trans q', hq.hcomp hq', ht.trans ht'⟩)
    (fun x => ?_) p ha hb
  obtain ⟨D, hx, -⟩ := exists_disc (univ_mem : univ ∈ 𝓝 x)
  refine ⟨D.set, D.isOpen_set, hx, fun a b p hp haV hbV => ?_⟩
  obtain ⟨q, hq, ht⟩ := exists_isTransverse_in_disc D (he.contMDiff k) hcl (hp ⟨0, p.source⟩)
    (hp ⟨1, p.target⟩) haV hbV
  exact ⟨q, homotopic_of_forall_mem_disc D hp hq, ht⟩

/-- **Crossing numbers exist**: a path of tuples whose ends are off a circle of a family crosses it
a number of times. -/
theorem exists_hasCrossingNumber [Nonempty S] {d : ℕ} (he : IsCurveFamily e) (k : Fin n)
    {A B : SymmetricProductSpace S d} (T : Path A B) (hA : ∀ x ∈ points A, x ∉ range (e k))
    (hB : ∀ x ∈ points B, x ∉ range (e k)) : ∃ m, HasCrossingNumber T (e k) m := by
  obtain ⟨p₀, rfl⟩ := mk_surjective A
  obtain ⟨p₁, L, e₀, rfl, hL⟩ := LoopLift.exists_lift T p₀ rfl
  choose q hq ht using fun i => exists_homotopic_transverse he k (L.map (continuous_apply i))
    (hA _ (mem_points_mk.2 ⟨i, rfl⟩)) (hB _ (mem_points_mk.2 ⟨i, rfl⟩))
  refine ⟨_, (Path.pi q).map mk.continuous, fun i => (q i).extend, ?_,
    fun i => (q i).continuous_extend, fun x => ?_, ht, rfl⟩
  · rw [Path.cast_rfl_rfl] at hL
    exact hL.trans (Path.Homotopic.map (q := Path.pi q)
      ⟨Path.Homotopic.piHomotopy (fun i => L.map (continuous_apply i)) q fun i => (hq i).some⟩ mk)
  · exact congrArg mk (funext fun i => ((q i).extend_extends' x).symm)

end Family

end FurtherNotions.TriangleChern
