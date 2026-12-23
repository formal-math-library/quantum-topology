/-
Small crossing charts in the balls in which a link is the picture of a crossing.
-/
import Canon.Lemmas.Analysis.BoundedIdentity
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Smoothing
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Squeeze
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.VerticalChart

/-!
# Crossing charts in crossing balls

## Main results

* `FurtherProofs.SingularCube.IsCrossingBall.eventually_eq`: near the centre of a crossing ball
  the points of the arcs lie over different points of the plane.
* `FurtherProofs.SingularCube.IsCrossingBall.exists_isCrossingChart`: a small crossing chart in a
  crossing ball.
-/

open Diagram Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
variable {n : ℕ} {D : PlaneDiagram n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- No three points of a projected link lie above each other. -/
theorem eq_or_eq_or_eq_of_vertProj_eq (hL : D.IsProjectionOf L) {x y z : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) (hxy : vertProj x = vertProj y)
    (hyz : vertProj y = vertProj z) : x = y ∨ y = z ∨ x = z := by
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hz
  rw [← hL.1, ← hL.1] at hxy hyz
  exact (D.no_triple' i j k s t u hxy hyz).imp (PlaneDiagram.link_apply_eq_of_sameParam L)
    (.imp (PlaneDiagram.link_apply_eq_of_sameParam L) (PlaneDiagram.link_apply_eq_of_sameParam L))

/-- Near the centre of a crossing ball the points of the arcs lie over different points of the
plane. -/
theorem IsCrossingBall.eventually_eq (hL : D.IsProjectionOf L) (h : IsCrossingBall L φ) :
    ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ∀ q ∈ longArcs ∩ closedBall 0 1,
      vertProj (φ c) = vertProj (φ q) → c 1 = q 1 ∧ c 2 = q 2 := by
  refine ((isCompact_closedBall _ _).inter_left
    isClosed_longArcs).eventually_forall_of_forall_eventually fun q hq => ?_
  have hc : Continuous φ := h.isOrientedBall.1.continuous
  have hp : Continuous vertProj := vertProjL.continuous
  by_cases h1 : vertProj (φ 0) = vertProj (φ q)
  · have hq1 : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.1 hq.2
    let t (e : ℝ) : ℝ := e * pictureHeight 0
    have hP (e : ℝ) : pictureArc e 0 = t e • EuclideanSpace.single 0 1 := by
      ext k
      fin_cases k <;> simp [pictureArc, t]
    have hPA {e : ℝ} (he : e ^ 2 = 1) : ‖pictureArc e 0‖ ≤ 1 ∧ φ (pictureArc e 0) ∈ L.carrier := by
      have h2 := (pictureArc_mem he 0).1
      have h3 := (norm_le_one_iff_of_mem_longArcs h2).2 (by simp [pictureArc])
      exact ⟨h3, (h.mem_iff _ h3).2 h2⟩
    have hPv (e : ℝ) : vertProj (φ (pictureArc e 0)) = vertProj (φ 0) := by
      rw [hP, ← vertProj_apply_add h.isVerticalChart 0 (t e), zero_add]
    have hinj {p p' : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) (hp' : ‖p'‖ ≤ 1) (h2 : φ p = φ p') :
        p = p' := h.isOrientedBall.2.2 (fun k => (PiLp.norm_apply_le p k).trans (by linarith))
      (fun k => (PiLp.norm_apply_le p' k).trans (by linarith)) h2
    obtain ⟨e, he, hqe⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ q = pictureArc e 0 := by
      rcases eq_or_eq_or_eq_of_vertProj_eq hL ((h.mem_iff q hq1).2 hq.1) (hPA (one_pow 2)).2
        (hPA (e := -1) (by norm_num)).2 (h1.symm.trans (hPv 1).symm) ((hPv 1).trans (hPv (-1)).symm)
        with h2 | h2 | h2
      · exact ⟨1, one_pow 2, hinj hq1 (hPA (one_pow 2)).1 h2⟩
      · have h3 := congrArg (· 0) (hinj (hPA (one_pow 2)).1 (hPA (e := -1) (by norm_num)).1 h2)
        have h4 := pictureHeight_pos 0
        simp only [pictureArc] at h3
        simp at h3
        linarith
      · exact ⟨-1, by norm_num, hinj hq1 (hPA (by norm_num)).1 h2⟩
    rw [hqe, hP]
    refine eventually_eq_of_vertProj_eq h.isOrientedBall h.isVerticalChart ?_
    rw [hqe, hP, norm_smul] at hq1
    simpa using hq1
  · filter_upwards [IsOpen.mem_nhds (isOpen_ne_fun (hp.comp (hc.comp continuous_fst))
      (hp.comp (hc.comp continuous_snd))) (x := (0, q)) h1] with z hz hz'
    exact (hz hz').elim

/-- The contraction carries the arcs into themselves. -/
theorem squeeze_pictureArc (δ : ℝ) {e : ℝ} (he : e ^ 2 = 1) (u : ℝ) :
    squeeze δ (pictureArc e u) = pictureArc e (δ * u) := by
  rcases sq_eq_one_iff.1 he with rfl | rfl <;> ext k <;> fin_cases k <;> simp [squeeze, pictureArc]
  ring

/-- The point over which the chart of a crossing ball carries the point `q`. -/
private def pinch (k : ℝ → ℝ) (δ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, δ * k ((q 1 + q 2) / 2) - δ * k ((q 2 - q 1) / 2),
    δ * k ((q 1 + q 2) / 2) + δ * k ((q 2 - q 1) / 2)]

/-- The chart of a crossing ball. -/
private def pinchChart (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (k : ℝ → ℝ)
    (δ m : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  φ (pinch k δ q) + (m * (q 0 - pictureHeight ((q 1 + q 2) / 2) + pictureHeight ((q 2 - q 1) / 2)) +
    φ (pictureArc 1 (δ * k ((q 1 + q 2) / 2))) 2 + φ (pictureArc (-1) (δ * k ((q 2 - q 1) / 2))) 2 -
      (φ (pictureArc 1 0) 2 + φ (pictureArc (-1) 0) 2) / 2 - φ (pinch k δ q) 2) •
        EuclideanSpace.single 2 1

variable {k : ℝ → ℝ} {δ m : ℝ}

private theorem vertProj_pinchChart (q : EuclideanSpace ℝ (Fin 3)) :
    vertProj (pinchChart φ k δ m q) = vertProj (φ (pinch k δ q)) := by
  rw [pinchChart, ← vertProjL_apply, map_add, vertProjL_apply, map_smul]
  ext i
  fin_cases i <;> simp [vertProjL_apply, vertProj]

private theorem contDiff_pinch (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (pinch k δ) := by
  have hi (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    contDiff_euclidean.1 contDiff_id i
  have h1 := contDiff_const (c := δ) |>.mul (hk.comp (((hi 1).add (hi 2)).div_const 2))
  have h2 := contDiff_const (c := δ) |>.mul (hk.comp (((hi 2).sub (hi 1)).div_const 2))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_const, h1.sub h2, h1.add h2]

private theorem contDiff_pinchChart (hφ : ContDiff ℝ ∞ φ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (pinchChart φ k δ m) := by
  have hi (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    contDiff_euclidean.1 contDiff_id i
  have h1 := ((hi 1).add (hi 2)).div_const 2
  have h2 := ((hi 2).sub (hi 1)).div_const 2
  have h3 := hφ.comp (contDiff_pinch (δ := δ) hk)
  have h4 (e : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) :=
    (hi 2).comp (hφ.comp ((contDiff_pictureArc e).comp
      (contDiff_const (c := δ) |>.mul (hk.comp hf))))
  exact h3.add ((((((contDiff_const.mul (((hi 0).sub (contDiff_pictureHeight.comp h1)).add
    (contDiff_pictureHeight.comp h2))).add (h4 1 h1)).add (h4 (-1) h2)).sub contDiff_const).sub
      ((hi 2).comp h3)).smul contDiff_const)

private theorem hasDerivAt_pinch (hk : ContDiff ℝ ∞ k) (q v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => pinch k δ (q + t • v))
      ((δ * (deriv k ((q 1 + q 2) / 2) * ((v 1 + v 2) / 2)) -
          δ * (deriv k ((q 2 - q 1) / 2) * ((v 2 - v 1) / 2))) • EuclideanSpace.single 1 1 +
        (δ * (deriv k ((q 1 + q 2) / 2) * ((v 1 + v 2) / 2)) +
          δ * (deriv k ((q 2 - q 1) / 2) * ((v 2 - v 1) / 2))) • EuclideanSpace.single 2 1) 0 := by
  have hd (a b : ℝ) : HasDerivAt (fun t : ℝ => δ * k (a + t * b)) (δ * (deriv k a * b)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    exact (((hk.differentiable (by simp) a).hasDerivAt.comp_of_eq 0 h1 (by simp))).const_mul δ
  have h1 := hd ((q 1 + q 2) / 2) ((v 1 + v 2) / 2)
  have h2 := hd ((q 2 - q 1) / 2) ((v 2 - v 1) / 2)
  refine (((h1.sub h2).smul_const (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))).add
    ((h1.add h2).smul_const (EuclideanSpace.single 2 1 : EuclideanSpace ℝ
      (Fin 3)))).congr_of_eventuallyEq (.of_forall fun t => ?_)
  have h3 : ((q + t • v) 1 + (q + t • v) 2) / 2 = (q 1 + q 2) / 2 + t * ((v 1 + v 2) / 2) := by
    simp
    ring
  have h4 : ((q + t • v) 2 - (q + t • v) 1) / 2 = (q 2 - q 1) / 2 + t * ((v 2 - v 1) / 2) := by
    simp
    ring
  simp only [pinch, h3, h4]
  ext i
  fin_cases i <;> simp

private theorem isColumnChart_pinchChart
    (hφ : Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ) (hv : IsVerticalChart φ)
    (hk : ContDiff ℝ ∞ k) (hk' : ∀ t, 0 < deriv k t) (hδ : 0 < δ) (hm : 0 < m)
    (hi : ∀ p q, vertProj (φ (pinch k δ p)) = vertProj (φ (pinch k δ q)) →
      pinch k δ p 1 = pinch k δ q 1 ∧ pinch k δ p 2 = pinch k δ q 2) :
    IsColumnChart (pinchChart φ k δ m) := by
  refine isColumnChart_of_hasDerivAt (contDiff_pinchChart hφ.1.contDiff hk) hm (fun q h => ?_)
    (fun q => ?_) fun p q h => ?_
  · simp only [pinchChart, pinch]
    simp
    module
  · obtain ⟨-, -, -, hdet⟩ := exists_fderiv_single hφ hv (pinch k δ q)
    have hp (v : EuclideanSpace ℝ (Fin 3)) :=
      (vertProjL.hasFDerivAt.comp_hasDerivAt 0 (HasFDerivAt.comp_hasDerivAt_of_eq 0
        (hφ.1.contDiff.differentiable (by simp) (pinch k δ q)).hasFDerivAt
          (hasDerivAt_pinch (δ := δ) hk q v) (by simp))).congr_of_eventuallyEq
            (.of_forall fun t => vertProj_pinchChart (m := m) (q + t • v))
    refine ⟨_, _, hp _, hp _, ?_⟩
    have hx := mul_pos hδ (hk' ((q 1 + q 2) / 2))
    have hy := mul_pos hδ (hk' ((q 2 - q 1) / 2))
    refine (mul_pos (mul_pos hx hy) hdet).trans_eq ?_
    simp [planeDet, vertProjL_apply, vertProj]
    ring
  · rw [vertProj_pinchChart, vertProj_pinchChart] at h
    obtain ⟨h1, h2⟩ := hi p q h
    have hinj := (strictMono_of_deriv_pos hk').injective
    have h3 (p : EuclideanSpace ℝ (Fin 3)) : pinch k δ p 1 = δ * k ((p 1 + p 2) / 2) -
      δ * k ((p 2 - p 1) / 2) := rfl
    have h4 (p : EuclideanSpace ℝ (Fin 3)) : pinch k δ p 2 = δ * k ((p 1 + p 2) / 2) +
      δ * k ((p 2 - p 1) / 2) := rfl
    rw [h3, h3] at h1
    rw [h4, h4] at h2
    have h5 := hinj (mul_left_cancel₀ hδ.ne' (by linarith :
      δ * k ((p 1 + p 2) / 2) = δ * k ((q 1 + q 2) / 2)))
    have h6 := hinj (mul_left_cancel₀ hδ.ne' (by linarith :
      δ * k ((p 2 - p 1) / 2) = δ * k ((q 2 - q 1) / 2)))
    constructor <;> linarith

private theorem pinchChart_pictureArc (hv : IsVerticalChart φ) (hk : k 0 = 0)
    (hm : 2 * pictureHeight 0 * m = φ (pictureArc 1 0) 2 - φ (pictureArc (-1) 0) 2) {e : ℝ}
    (he : e ^ 2 = 1) (u : ℝ) :
    pinchChart φ k δ m (pictureArc e u) = φ (pictureArc e (δ * k u)) := by
  refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
  · have h1 : pictureArc e (δ * k u) = pinch k δ (pictureArc e u) +
        (e * pictureHeight (δ * k u)) • EuclideanSpace.single 0 1 := by
      rcases sq_eq_one_iff.1 he with rfl | rfl <;> ext i <;> fin_cases i <;>
        simp [pinch, pictureArc, hk]
    rw [vertProj_pinchChart, h1, vertProj_apply_add hv]
  · rcases sq_eq_one_iff.1 he with rfl | rfl
    · simp [pinchChart, pictureArc, hk]
      simp [pictureArc] at hm
      linarith
    · simp [pinchChart, pictureArc, hk]
      simp [pictureArc] at hm
      linarith

/-- **A crossing chart inside a crossing ball.**  It runs over the same small part of the plane as
the contracted ball, and on the arcs it agrees with the contracted ball. -/
theorem IsCrossingBall.exists_isCrossingChart (hL : D.IsProjectionOf L) (h : IsCrossingBall L φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), 0 < δ ∧ δ ≤ 1 ∧
      IsCrossingChart L ψ ∧ (∀ q, dist (vertProj (ψ q)) (vertProj (φ 0)) < ε) ∧
      (∀ p, |p 1| ≤ 1 → |p 2| ≤ 1 → vertProj (ψ p) = vertProj (φ (squeeze δ p))) ∧
        ∀ p ∈ longArcs, |p 2| ≤ 1 → ψ p = φ (squeeze δ p) := by
  obtain ⟨k, hk, hk', hk1, hk2⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_eq_id
  have hk0 : k 0 = 0 := hk1 0 (by simp)
  have hv := h.isVerticalChart
  have hc : Continuous fun c => vertProj (φ c) :=
    vertProjL.continuous.comp h.isOrientedBall.1.continuous
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.eventually_nhds_iff.1 ((h.eventually_eq hL).and
    (hc.continuousAt.eventually (Metric.ball_mem_nhds _ hε)))
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.eventually_nhds_iff.1
    (eventually_eq_of_vertProj_eq h.isOrientedBall hv (t₀ := 0) (by simp))
  obtain ⟨ρ, hρ, hρ₁, hρ₂, hρ₃⟩ : ∃ ρ > (0 : ℝ), ρ ≤ r₁ ∧ ρ ≤ r₂ ∧ ρ ≤ 1 / 2 :=
    ⟨min (min r₁ r₂) (1 / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  set δ := ρ / 3
  have hδ : 0 < δ := by positivity
  have hδk (t : ℝ) : |δ * k t| < ρ / 2 := by
    rw [abs_mul, abs_of_pos hδ]
    refine (mul_lt_mul_of_pos_left (hk2 t) hδ).trans_eq ?_
    simp only [δ]
    ring
  have hn (q : EuclideanSpace ℝ (Fin 3)) : ‖pinch k δ q‖ < ρ := by
    refine lt_of_pow_lt_pow_left₀ 2 hρ.le ?_
    have h3 := sq_lt_sq' (neg_lt_of_abs_lt (hδk ((q 1 + q 2) / 2))) (lt_of_abs_lt (hδk _))
    have h4 := sq_lt_sq' (neg_lt_of_abs_lt (hδk ((q 2 - q 1) / 2))) (lt_of_abs_lt (hδk _))
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [pinch, Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val]
    linarith
  obtain ⟨m, hm, hm0⟩ : ∃ m, 2 * pictureHeight 0 * m =
      φ (pictureArc 1 0) 2 - φ (pictureArc (-1) 0) 2 ∧ 0 < m := by
    have h3 := pictureHeight_pos 0
    refine ⟨(φ (pictureArc 1 0) 2 - φ (pictureArc (-1) 0) 2) / (2 * pictureHeight 0),
      mul_div_cancel₀ _ (by positivity), div_pos (sub_pos.2 ?_) (by positivity)⟩
    have h4 (e : ℝ) : pictureArc e 0 = 0 + (e * pictureHeight 0) • EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [pictureArc]
    rw [h4, h4]
    exact strictMono_apply_add hv 0 (by linarith)
  have hψ : IsColumnChart (pinchChart φ k δ m) :=
    isColumnChart_pinchChart h.isOrientedBall hv hk hk' hδ hm0 fun p q hpq =>
      h₂ (y := (pinch k δ p, pinch k δ q)) (by
        rw [zero_smul, Prod.dist_eq, dist_zero_right, dist_zero_right]
        exact max_lt ((hn p).trans_le hρ₂) ((hn q).trans_le hρ₂)) hpq
  have harc {e : ℝ} (he : e ^ 2 = 1) (u : ℝ) := pinchChart_pictureArc (δ := δ) hv hk0 hm he u
  have h3 : (1 / 2 : ℝ) < (√3)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) ((Real.sqrt_lt' two_pos).2 (by norm_num))
  refine ⟨δ, pinchChart φ k δ m, hδ, by simp only [δ]; linarith, ⟨hψ, fun q => ⟨fun hq => ?_,
    fun hq => ?_⟩⟩, fun q => ?_, fun p hp1 hp2 => ?_, fun p hp hp2 => ?_⟩
  · obtain ⟨q', hq1, hq'⟩ := h.exists_eq _ hq ⟨_, mem_image_of_mem φ (fun i => (PiLp.norm_apply_le
      (pinch k δ q) i).trans (by linarith [hn q])), (vertProj_pinchChart q).symm⟩
    have hA : q' ∈ longArcs := (h.mem_iff q' hq1).1 (hq' ▸ hq)
    obtain ⟨h5, h6⟩ := (h₁ (by rw [dist_zero_right]; exact (hn q).trans_le hρ₁)).1 q'
      ⟨hA, mem_closedBall_zero_iff.2 hq1⟩ (by rw [hq', vertProj_pinchChart])
    obtain ⟨e, he, hqe⟩ := exists_eq_pictureArc hA
    have h7 : q' 1 = e * q' 2 := congrArg (· 1) hqe
    suffices h8 : pictureArc e (q 2) = q from h8 ▸ (pictureArc_mem he (q 2)).1
    refine hψ.injective ((harc he _).trans ?_)
    rw [← hq', hqe]
    refine congrArg (fun u => φ (pictureArc e u)) ?_
    have h8 {u : ℝ} (hu : δ * k u = 0) : u = 0 := (strictMono_of_deriv_pos hk').injective
      (((mul_eq_zero.1 hu).resolve_left hδ.ne').trans hk0.symm)
    change δ * k ((q 1 + q 2) / 2) - δ * k ((q 2 - q 1) / 2) = _ at h5
    change δ * k ((q 1 + q 2) / 2) + δ * k ((q 2 - q 1) / 2) = _ at h6
    rcases sq_eq_one_iff.1 he with rfl | rfl
    · have h9 := h8 (u := (q 2 - q 1) / 2) (by linarith)
      rw [← h6, h9, hk0, show (q 1 + q 2) / 2 = q 2 by linarith, mul_zero, add_zero]
    · have h9 := h8 (u := (q 1 + q 2) / 2) (by linarith)
      rw [← h6, h9, hk0, show (q 2 - q 1) / 2 = q 2 by linarith, mul_zero, zero_add]
  · obtain ⟨e, he, hqe⟩ := exists_eq_pictureArc hq
    have h4 := (pictureArc_mem he (δ * k (q 2))).1
    rw [hqe, harc he]
    refine (h.mem_iff _ ((norm_le_one_iff_of_mem_longArcs h4).2 ?_)).2 h4
    exact (hδk _).le.trans (by linarith)
  · rw [vertProj_pinchChart]
    exact (h₁ (by rw [dist_zero_right]; exact (hn q).trans_le hρ₁)).2
  · rw [vertProj_pinchChart, ← vertProj_apply_add hv (pinch k δ p) (squeeze δ p 0)]
    congr 2
    rw [abs_le] at hp1 hp2
    have h4 := hk1 ((p 1 + p 2) / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h5 := hk1 ((p 2 - p 1) / 2) (abs_le.2 ⟨by linarith, by linarith⟩)
    ext i
    fin_cases i <;> simp [pinch, squeeze, h4, h5] <;> ring
  · obtain ⟨e, he, hpe⟩ := exists_eq_pictureArc hp
    rw [hpe, harc he, squeeze_pictureArc δ he, hk1 _ hp2]

end FurtherProofs.SingularCube
