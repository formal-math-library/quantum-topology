/-
Turning the framing of an edge upwards near an end on a wall.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.SpaceFrame
import Canon.Lemmas.FurtherTheory.CornerGeneration.WallEnd
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Upward framing near an end on a wall

The framing of an edge at an end on a wall points upwards.  By an isotopy it does so near the end.

## Main definitions

* `FurtherTheory.CornerGeneration.endCutoff`: a smooth cutoff near an end of an edge.
* `FurtherTheory.CornerGeneration.edgeCoord`: an edge in the coordinates of a strip.

## Main results

* `FurtherTheory.CornerGeneration.exists_slope`: the direction in which an edge leaves the wall.
* `FurtherTheory.CornerGeneration.exists_vertical_end`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

/-- The direction in time in which an edge leaves an end. -/
def endSign : Bool → ℝ
  | false => 1
  | true => -1

/-- The direction in time is a sign. -/
theorem endSign_mul_self (b : Bool) : endSign b * endSign b = 1 := by
  cases b <;> simp [endSign]

/-- The distance in time from an end. -/
theorem endSign_mul_sub (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    endSign b * (t - endTime b) = |t - endTime b| := by
  cases b
  · simp [endSign, endTime, abs_of_nonneg ht.1]
  · simp [endSign, endTime, abs_of_nonpos (sub_nonpos.2 ht.2)]

/-- A time of an end close to an end is the time of this end. -/
theorem eq_endTime_of_lt {b : Bool} {t : ℝ} (ht : t = 0 ∨ t = 1) (h : |t - endTime b| < 1) :
    t = endTime b := by
  rcases ht with rfl | rfl <;> cases b <;> simp [endTime] at h ⊢

/-- A smooth function of the time that is `1` within `η / 2` of an end and `0` from `η` on. -/
def endCutoff (b : Bool) (η t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 / η * (endSign b * (t - endTime b)))

/-- The cutoff is smooth. -/
theorem contDiff_endCutoff (b : Bool) (η : ℝ) : ContDiff ℝ ∞ (endCutoff b η) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The cutoff is `1` near the end. -/
theorem endCutoff_eq_one {b : Bool} {η t : ℝ} (hη : 0 < η) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : |t - endTime b| ≤ η / 2) : endCutoff b η t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [endSign_mul_sub b ht]
  have h1 : 2 / η * |t - endTime b| ≤ 2 / η * (η / 2) := by gcongr
  have h2 : 2 / η * (η / 2) = 1 := by field_simp
  linarith

/-- The cutoff is `0` away from the end. -/
theorem endCutoff_eq_zero {b : Bool} {η t : ℝ} (hη : 0 < η) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : η ≤ |t - endTime b|) : endCutoff b η t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [endSign_mul_sub b ht]
  have h1 : 2 / η * η ≤ 2 / η * |t - endTime b| := by gcongr
  have h2 : 2 / η * η = 2 := by field_simp
  linarith

/-- The cutoff has values in `[0, 1]`. -/
theorem endCutoff_mem (b : Bool) (η t : ℝ) : endCutoff b η t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cutoff decreases away from the end. -/
theorem endSign_mul_deriv_endCutoff_nonpos (b : Bool) {η : ℝ} (hη : 0 < η) (t : ℝ) :
    endSign b * deriv (endCutoff b η) t ≤ 0 := by
  have h1 : HasDerivAt (fun t => 2 - 2 / η * (endSign b * (t - endTime b)))
      (-(2 / η * endSign b)) t := by
    have := (((hasDerivAt_id t).sub_const (endTime b)).const_mul (endSign b)).const_mul (2 / η)
    simpa using this.const_sub 2
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 - 2 / η * (endSign b * (t - endTime b)))).hasDerivAt.comp t h1
  have h3 : 0 ≤ deriv Real.smoothTransition (2 - 2 / η * (endSign b * (t - endTime b))) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h4 : deriv (endCutoff b η) t = _ := h2.deriv
  rw [h4]
  have h5 := endSign_mul_self b
  have h6 : 0 < 2 / η := by positivity
  nlinarith [mul_nonneg h3 h6.le]

/-- A determinant shows that two vectors are independent. -/
theorem linearIndependent_of_det {a b : ℝ} {v w : ℝ × ℝ × ℝ}
    (h : (a * v.1 + b * v.2.1) * w.2.2 - (a * w.1 + b * w.2.1) * v.2.2 ≠ 0) :
    LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h1 : x * v.1 + y * w.1 = 0 := congrArg Prod.fst hxy
  have h2 : x * v.2.1 + y * w.2.1 = 0 := congrArg (fun q => q.2.1) hxy
  have h3 : x * v.2.2 + y * w.2.2 = 0 := congrArg (fun q => q.2.2) hxy
  constructor
  · refine (mul_eq_zero.1 (?_ : x * _ = 0)).resolve_right h
    linear_combination (a * w.2.2) * h1 + b * w.2.2 * h2 - (a * w.1 + b * w.2.1) * h3
  · refine (mul_eq_zero.1 (?_ : y * _ = 0)).resolve_right h
    linear_combination -(a * v.2.2) * h1 - b * v.2.2 * h2 + (a * v.1 + b * v.2.1) * h3

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- An end on a wall is no other end. -/
theorem eq_of_endFrame_proj_eq (hp : IsWebParam n c e) {x y : Fin nE × Bool}
    (hx : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S)
    (h : (endFrame e y).proj = (endFrame e x).proj) : y = x :=
  hp.2.2.2.2.2.2.1 y x (by rw [h]; exact hx) hx (by rw [h]) (by rw [h])

/-- The coordinates of an edge. -/
def edgeCoord (X Y : S → ℝ) (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  coord X Y (F t).proj

/-- The coordinates of an edge are smooth. -/
theorem IsStrip.contDiffOn_edgeCoord (h : IsStrip M X Y P)
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hF : IsFramedCurve F (Icc 0 1)) :
    ContDiffOn ℝ ∞ (edgeCoord X Y F) (Icc 0 1) :=
  contMDiffOn_iff_contDiffOn.1 (h.contMDiff_coord.comp_contMDiffOn hF.1)

/-- The coordinates of the framing are continuous. -/
theorem IsStrip.continuousOn_coordVector (h : IsStrip M X Y P)
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hF : IsFramedCurve F (Icc 0 1)) :
    ContinuousOn (fun t => coordVector X Y (F t)) (Icc 0 1) :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).continuous
    ).comp_continuousOn
      ((h.contMDiff_coord.continuous_tangentMap (by simp)).comp_continuousOn hF.2.1)

/-- The velocity and the framing are independent in coordinates. -/
theorem IsStrip.linearIndependent_edgeCoord (h : IsStrip M X Y P)
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hF : IsFramedCurve F (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![derivWithin (edgeCoord X Y F) (Icc 0 1) t, coordVector X Y (F t)] := by
  have h1 := h.linearIndependent_iff.1 (hF.2.2 t ht)
  rw [h.coordVector_curveVelocity (uniqueDiffOn_Icc zero_lt_one t ht) ht
    ((hF.1 t ht).mdifferentiableWithinAt (by simp))] at h1
  exact h1

/-- The framing at an end on a wall in coordinates. -/
theorem exists_coordVector_end (h : IsStrip M X Y P) (hp : IsWebParam n c e) {x : Fin nE × Bool}
    (hx : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S) :
    ∃ r : ℝ, 0 < r ∧ coordVector X Y (endFrame e x) = (0, 0, r) := by
  obtain ⟨r, hr, hfr⟩ := hp.2.2.2.2.2.1 _ hx
  refine ⟨r, hr, Eq.trans ?_ (h.coordVector_vertical (endFrame e x).proj r)⟩
  exact congrArg (fun w => coordVector X Y ⟨(endFrame e x).proj, w⟩) hfr

/-- An edge leaves the wall in a direction that is not vertical and does not point outwards. -/
theorem exists_slope (h : IsStrip M X Y P) (hp : IsWebParam n c e) (j₀ : Fin nE) (bb : Bool)
    (hx : (endFrame e (j₀, bb)).proj.1 ∈ (𝓡∂ 2).boundary S) :
    0 ≤ endSign bb * (1 - 2 * X (endFrame e (j₀, bb)).proj.1) *
        (derivWithin (edgeCoord X Y (e j₀)) (Icc 0 1) (endTime bb)).1 ∧
      ((derivWithin (edgeCoord X Y (e j₀)) (Icc 0 1) (endTime bb)).1 ≠ 0 ∨
        (derivWithin (edgeCoord X Y (e j₀)) (Icc 0 1) (endTime bb)).2.1 ≠ 0) := by
  have hb := endTime_mem_Icc bb
  set v := derivWithin (edgeCoord X Y (e j₀)) (Icc 0 1) (endTime bb) with hv
  have hd : HasDerivWithinAt (edgeCoord X Y (e j₀)) v (Icc 0 1) (endTime bb) :=
    ((h.contDiffOn_edgeCoord (hp.2.1 j₀).1).differentiableOn (by simp) _ hb).hasDerivWithinAt
  constructor
  · set x₀ := X (endFrame e (j₀, bb)).proj.1 with hx₀
    have h0 : x₀ = 0 ∨ x₀ = 1 := (h.boundary_iff _).1 hx
    have h1 : HasDerivWithinAt (fun t => (1 - 2 * x₀) * ((edgeCoord X Y (e j₀) t).1 - x₀))
        ((1 - 2 * x₀) * v.1) (Icc 0 1) (endTime bb) := by
      have h2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt _ hd
      exact (h2.sub_const x₀).const_mul _
    have h3 : IsLocalMinOn (fun t => (1 - 2 * x₀) * ((edgeCoord X Y (e j₀) t).1 - x₀))
        (Icc 0 1) (endTime bb) := by
      refine IsMinOn.localize fun t ht => ?_
      have h4 : (edgeCoord X Y (e j₀) (endTime bb)).1 = x₀ := rfl
      obtain ⟨h5, h6⟩ := (h.mem_region (e j₀ t).proj.1).1
      change 0 ≤ (edgeCoord X Y (e j₀) t).1 at h5
      change (edgeCoord X Y (e j₀) t).1 ≤ 1 at h6
      show (1 - 2 * x₀) * ((edgeCoord X Y (e j₀) (endTime bb)).1 - x₀) ≤
        (1 - 2 * x₀) * ((edgeCoord X Y (e j₀) t).1 - x₀)
      rw [h4]
      rcases h0 with h0 | h0 <;> rw [h0] <;> linarith
    have h4 : endSign bb ∈ posTangentConeAt (Icc (0 : ℝ) 1) (endTime bb) := by
      refine mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 1).segment_subset hb ?_)
      cases bb <;> simp [endSign, endTime]
    have h5 := h3.hasFDerivWithinAt_nonneg h1.hasFDerivWithinAt h4
    simpa [mul_assoc] using h5
  · obtain ⟨r, hr, h2⟩ := exists_coordVector_end h hp hx
    have h1 := h.linearIndependent_edgeCoord (hp.2.1 j₀).1 hb
    change coordVector X Y (e j₀ (endTime bb)) = (0, 0, r) at h2
    rw [h2] at h1
    by_contra hcon
    push Not at hcon
    have h3 := (LinearIndependent.pair_iff.1 h1 r (-v.2.2) ?_).1
    · exact hr.ne' h3
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [← hv, hcon.1]
      · simp [← hv, hcon.2]
      · simp [← hv, mul_comm]

/-- **Upward framing near an end on a wall.**  The framing of an edge is turned upwards near an end
on a wall, where a combination of the first two coordinates has positive derivative. -/
theorem exists_vertical_end (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n} (hW : IsDrawing W c e s) (j₀ : Fin nE)
    (bb : Bool) (hx : (endFrame e (j₀, bb)).proj.1 ∈ (𝓡∂ 2).boundary S) :
    ∃ (g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (W' : FramedWeb (𝓡∂ 2) S n)
      (β η : ℝ), IsDrawing W' c (update e j₀ g) s ∧ W.Isotopic W' ∧
        0 < η ∧ η ≤ 1 / 2 ∧ (∀ t ∈ Icc (0 : ℝ) 1, (g t).proj = (e j₀ t).proj) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ |t - endTime bb| → g t = e j₀ t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime bb| ≤ η →
          g t = frameAt M P (edgeCoord X Y g t) (0, 0, 1) ∧
          0 < endSign bb * (1 - 2 * X (endFrame e (j₀, bb)).proj.1) *
              (derivWithin (edgeCoord X Y g) (Icc 0 1) t).1 +
            β * (derivWithin (edgeCoord X Y g) (Icc 0 1) t).2.1 := by
  have hp := hW.1
  have hb := endTime_mem_Icc bb
  have hF := (hp.2.1 j₀).1
  have hdis : ∀ {z : S}, z ∈ (𝓡∂ 2).interior S → z ∉ (𝓡∂ 2).boundary S :=
    fun hz => Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) hz
  obtain ⟨hs1, hs2⟩ := exists_slope h hp j₀ bb hx
  set γ := edgeCoord X Y (e j₀) with hγ
  set φ : ℝ → ℝ × ℝ × ℝ := fun t => coordVector X Y (e j₀ t) with hφ
  set a := endSign bb * (1 - 2 * X (endFrame e (j₀, bb)).proj.1) with ha
  set v := derivWithin γ (Icc 0 1) with hv
  set β := (v (endTime bb)).2.1 with hβ
  set D := a * (v (endTime bb)).1 + β * (v (endTime bb)).2.1 with hD
  have hx₀ : X (endFrame e (j₀, bb)).proj.1 = 0 ∨ X (endFrame e (j₀, bb)).proj.1 = 1 :=
    (h.boundary_iff _).1 hx
  have haa : a * a = 1 := by
    rw [ha]
    have h1 := endSign_mul_self bb
    rcases hx₀ with h2 | h2 <;> rw [h2] <;> linear_combination h1
  have hD0 : 0 < D := by
    rcases hs2 with h2 | h2
    · have h3 : 0 < a * (v (endTime bb)).1 :=
        lt_of_le_of_ne hs1 (mul_ne_zero (fun h0 => by simp [h0] at haa) h2).symm
      nlinarith [mul_self_nonneg β]
    · have h3 : 0 < β * (v (endTime bb)).2.1 := mul_self_pos.2 h2
      linarith
  have hvc : ContinuousOn v (Icc 0 1) :=
    (h.contDiffOn_edgeCoord hF).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  have hφc : ContinuousOn φ (Icc 0 1) := h.continuousOn_coordVector hF
  obtain ⟨r, hr, hφb⟩ := exists_coordVector_end h hp hx
  change φ (endTime bb) = (0, 0, r) at hφb
  obtain ⟨ε, hε, hεD⟩ : ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime bb| < ε →
      0 < a * (v t).1 + β * (v t).2.1 ∧
      0 < (a * (v t).1 + β * (v t).2.1) * (φ t).2.2 -
        (a * (φ t).1 + β * (φ t).2.1) * (v t).2.2 := by
    have h1 : ContinuousOn (fun t => a * (v t).1 + β * (v t).2.1) (Icc 0 1) := by fun_prop
    have h2 : ContinuousOn (fun t => (a * (v t).1 + β * (v t).2.1) * (φ t).2.2 -
        (a * (φ t).1 + β * (φ t).2.1) * (v t).2.2) (Icc 0 1) := by fun_prop
    have h3 := (h1 _ hb).eventually (lt_mem_nhds hD0)
    have h4 := (h2 _ hb).eventually (lt_mem_nhds (a := 0) (by
      beta_reduce
      rw [hφb]
      simpa using mul_pos hD0 hr))
    obtain ⟨ε, hε, hb'⟩ := Metric.mem_nhdsWithin_iff.1 (h3.and h4)
    exact ⟨ε, hε, fun t ht htε => hb' ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht⟩⟩
  set η := min ε (1 / 2) with hηdef
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  set l := endCutoff bb η with hl
  have hlc : Continuous l := (contDiff_endCutoff bb η).continuous
  set Φ : ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    (1 - q.1 * l q.2) • φ q.2 + (q.1 * l q.2) • ((0, 0, 1) : ℝ × ℝ × ℝ) with hΦ
  set G : ℝ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u t =>
    frameAt M P (γ t) (Φ (u, t)) with hG
  have hm : MapsTo γ (Icc 0 1) (spaceRegion M) := fun t _ => h.coord_mem _
  have hGp : ∀ u t, (G u t).proj = (e j₀ t).proj := fun u t => h.spacePoint_coord _
  have hG0 : ∀ u t, u * l t = 0 → G u t = e j₀ t := fun u t hut => by
    have h1 : Φ (u, t) = φ t := by simp only [hΦ, hut, sub_zero, one_smul, zero_smul, add_zero]
    show frameAt M P (γ t) (Φ (u, t)) = e j₀ t
    rw [h1]
    exact h.frameAt_coordVector _
  have hG1 : ∀ t, l t = 1 → G 1 t = frameAt M P (γ t) (0, 0, 1) := fun t ht => by
    have h1 : Φ (1, t) = (0, 0, 1) := by simp only [hΦ, ht, mul_one, sub_self, zero_smul, zero_add,
      one_smul]
    show frameAt M P (γ t) (Φ (1, t)) = _
    rw [h1]
  have hΦc : ContinuousOn Φ (univ ×ˢ Icc 0 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => φ q.2) (univ ×ˢ Icc 0 1) :=
      hφc.comp continuous_snd.continuousOn fun q hq => hq.2
    have h2 : ContinuousOn (fun q : ℝ × ℝ => q.1 * l q.2) (univ ×ˢ Icc 0 1) :=
      (continuous_fst.mul (hlc.comp continuous_snd)).continuousOn
    exact ((continuousOn_const.sub h2).smul h1).add (h2.smul continuousOn_const)
  have hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n c (update e j₀ (G u)) := fun u hu => by
    have hul : ∀ t, 0 ≤ u * l t ∧ u * l t ≤ 1 := fun t => by
      obtain ⟨h1, h2⟩ := endCutoff_mem bb η t
      exact ⟨mul_nonneg hu.1 h1, mul_le_one₀ hu.2 h1 h2⟩
    refine isWebParam_update_wall hp j₀ bb (η := η) (by linarith) hx
      (h.isFramedCurve_frameAt hM (uniqueDiffOn_Icc zero_lt_one) (h.contDiffOn_edgeCoord hF)
        (hΦc.comp (by fun_prop) fun t ht => ⟨trivial, ht⟩) hm fun t ht => ?_)
      (fun t ht h1 => hG0 u t (by rw [hl, endCutoff_eq_zero hη ht h1, mul_zero])) ?_ ?_
      (fun t ht _ => ?_) (fun i t t' ht' _ => ?_) (fun t ht htη j hj t' ht' heq => ?_)
      (fun t ht htη t' ht' heq => ?_) fun y hy hyb hc hh => ?_
    · rcases le_or_gt η |t - endTime bb| with h1 | h1
      · have h2 : Φ (u, t) = φ t := by
          simp only [hΦ, hl, endCutoff_eq_zero hη ht h1, mul_zero, sub_zero, one_smul, zero_smul,
            add_zero]
        show LinearIndependent ℝ ![derivWithin γ (Icc 0 1) t, Φ (u, t)]
        rw [h2]
        exact h.linearIndependent_edgeCoord hF ht
      · obtain ⟨h2, h3⟩ := hεD t ht (h1.trans_le (min_le_left _ _))
        refine linearIndependent_of_det (a := a) (b := β) (ne_of_gt ?_)
        obtain ⟨h4, h5⟩ := hul t
        simp only [hΦ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          mul_zero, add_zero, mul_one]
        rcases eq_or_lt_of_le h4 with h7 | h7
        · rw [← h7]
          simpa using h3
        · have h8 := mul_pos h7 h2
          have h9 := mul_nonneg (sub_nonneg.2 h5) h3.le
          linear_combination h8 + h9
    · show (G u (endTime bb)).proj.1 ∈ _
      rw [hGp]
      exact hx
    · have h1 : Φ (u, endTime bb) = (0, 0, (1 - u) * r + u) := by
        have h2 : l (endTime bb) = 1 := endCutoff_eq_one hη hb (by simp; positivity)
        simp only [hΦ, h2, hφb]
        simp
      refine ⟨(1 - u) * r + u, ?_, ?_⟩
      · rcases eq_or_lt_of_le hu.1 with h2 | h2
        · rw [← h2]; simpa using hr
        · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hr.le]
      · show @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
          (frameAt M P (γ (endTime bb)) (Φ (u, endTime bb))).2 _
        rw [h1, h.frameAt_vertical (hm hb)]
    · show (G u t).proj.1 ∈ _
      rw [hGp]
      exact (hp.2.1 j₀).2 t ht
    · show _ ≠ (G u t').proj
      rw [hGp]
      exact hp.2.2.2.1 i j₀ t t' ht'
    · change (G u t).proj = _ at heq
      rw [hGp] at heq
      rcases hp.2.2.2.2.1 j₀ j t ht t' ht' heq with ⟨h1, -⟩ | ⟨h1, -, h2⟩
      · exact hj h1.symm
      · rw [eq_endTime_of_lt h1 (htη.trans_le (hη2.trans (by norm_num)))] at h2
        exact hdis h2 hx
    · change (G u t).proj = (G u t').proj at heq
      rw [hGp, hGp] at heq
      rcases hp.2.2.2.2.1 j₀ j₀ t ht t' ht' heq with ⟨-, h1⟩ | ⟨h1, -, h2⟩
      · exact h1
      · rw [eq_endTime_of_lt h1 (htη.trans_le (hη2.trans (by norm_num)))] at h2
        exact absurd hx (hdis h2)
    · rw [hGp] at hc hh
      exact hy (hp.2.2.2.2.2.2.1 y (j₀, bb) hyb hx hc hh)
  obtain ⟨W', hW', hiso⟩ := exists_isotopic_update hW j₀ (G := G)
    ((hF.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2).congr fun q _ => hGp q.1 q.2)
    (h.continuousOn_frameAt hM ((h.contDiffOn_edgeCoord hF).continuousOn.comp
      continuous_snd.continuousOn fun q hq => hq.2) hΦc fun q hq => hm hq.2)
    (fun t _ => hG0 0 t (zero_mul _)) hpar
  have hcoord : ∀ t, edgeCoord X Y (G 1) t = γ t := fun t => congrArg (coord X Y) (hGp 1 t)
  refine ⟨G 1, W', β, η / 2, hW', hiso, by positivity, by linarith, fun t _ => hGp 1 t,
    fun t ht h1 => hG0 1 t (by rw [hl, endCutoff_eq_zero hη ht (hη2.trans h1), mul_zero]),
    fun t ht h1 => ?_⟩
  rw [funext hcoord]
  refine ⟨hG1 t (endCutoff_eq_one hη ht h1), ?_⟩
  exact (hεD t ht ((h1.trans_lt (half_lt_self hη)).trans_le (min_le_left _ _))).1

end FurtherTheory.CornerGeneration
