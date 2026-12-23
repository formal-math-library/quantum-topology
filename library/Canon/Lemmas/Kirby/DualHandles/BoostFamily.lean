/-
Boosted images of the circles beside the lower circle, and the tube of a squeezed map.
-/
import Canon.Lemmas.Kirby.DualHandles.BoundaryPoint
import Canon.Lemmas.Kirby.DualHandles.Tube
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SphereCurveFamily
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The squeezed knot and its parallel

For a self-map `Φ` of the ring the curves `t ↦ B (Φ⁻¹ (u, q))`, with a boost `B`, the unit
`u = exp (i (t + θ))` and fixed points `q` of the pole chart, form links of the sphere as long as
their heights are positive, and move by isotopies when the boost, the shift and the points move.
So the tube of a squeezed map has the same pair of core and parallel, up to isotopy, as the curves
at `q = 0` and at any small `q ≠ 0` before squeezing.

## Main results

* `Kirby.DualHandles.isotopicB_of_circleImage`.
* `Kirby.DualHandles.exists_squeezed_tube`.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.DualHandles

variable (Φ : RingMap)

/-- The boosted preimage of the circle of shift `θ` over the chart point `q`. -/
def circleImage (l θ : ℝ) (q : ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ringConj (boost l) (Φ.invFun (ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 q)))

/-- The curve before the boost lies in the ring. -/
theorem invFun_circle_mem (θ : ℝ) (q : ℂ) (t : ℝ) :
    Φ.invFun (ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 q)) ∈ solidRing :=
  Φ.mapsTo_inv (ringPoint_mem_ring (mem_coordRing_polePoint (Circle.norm_coe _) q))

/-- The coordinates of the curve before the boost lie on the boundary. -/
theorem ringCoord_invFun_circle (θ : ℝ) (q : ℂ) (t : ℝ) :
    ringCoord (Φ.invFun (ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 q))) ∈ coordRing ∧
      (ringCoord (Φ.invFun (ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 q)))).2.1 ^ 2 +
        ‖(ringCoord (Φ.invFun (ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 q)))).2.2‖ ^ 2 =
          1 :=
  ⟨ringCoord_mem_coordRing (invFun_circle_mem Φ θ q t),
    Φ.symm.sq_add_sq_eq_one (mem_coordRing_polePoint (Circle.norm_coe _) q)
      (sq_add_sq_polePoint q)⟩

/-- The height of the boosted curve, up to a positive factor. -/
def circleHeight (l θ : ℝ) (q : ℂ) (t : ℝ) : ℝ :=
  (ringCoord (Φ.invFun (ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 q)))).2.1 +
    2 * l / (1 + l ^ 2)

/-- The boosted curve is in the ring. -/
theorem circleImage_mem {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) (q : ℂ) (t : ℝ) :
    circleImage Φ l θ q t ∈ solidRing :=
  mapsTo_ringConj (mapsTo_boost hl) (invFun_circle_mem Φ θ q t)

/-- The boosted curve is in the sphere where its height is positive. -/
theorem norm_circleImage {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) {θ : ℝ} {q : ℂ} {t : ℝ}
    (h : 0 < circleHeight Φ l θ q t) : ‖circleImage Φ l θ q t‖ = 1 := by
  obtain ⟨hc, hb⟩ := ringCoord_invFun_circle Φ θ q t
  show ‖ringPoint (boost l (ringCoord _))‖ = 1
  refine norm_ringPoint_eq_one (mapsTo_boost hl hc).1 ?_
    ((height_boost_boundary_pos hl hc hb).2 h).le
  rw [boost_sq_add (boostDenom_pos hl hc).ne', hb]
  ring

/-- The height is positive when the radius of the boosted curve is above `1/2`. -/
theorem circleHeight_pos_of_half_lt {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) {θ : ℝ} {q : ℂ} {t : ℝ}
    (h : 1 / 2 < ‖zPart (circleImage Φ l θ q t)‖) : 0 < circleHeight Φ l θ q t := by
  obtain ⟨hc, hb⟩ := ringCoord_invFun_circle Φ θ q t
  refine (height_boost_boundary_pos hl hc hb).1 ?_
  rw [← ringCoord_ringConj (mapsTo_boost hl) (invFun_circle_mem Φ θ q t)]
  exact height_pos_of_half_lt h

/-- Undoing the boost and the map gives the circle back. -/
theorem apply_ringConj_circleImage {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) (q : ℂ) (t : ℝ) :
    ringCoord (Φ (ringConj (boost (-l)) (circleImage Φ l θ q t))) =
      ((Circle.exp (t + θ) : ℂ), polePoint 1 q) := by
  have hm := mem_coordRing_polePoint (Circle.norm_coe (Circle.exp (t + θ))) q
  rw [circleImage, ringConj_ringConj (mapsTo_boost hl) (fun _ => boost_neg_boost hl)
    (invFun_circle_mem Φ θ q t), Φ.right_inv _ (ringPoint_mem_ring hm),
    ringCoord_ringPoint_of_mem hm]

/-- The boosted curves are smooth in all their arguments. -/
theorem contDiff_circleImage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l θ t : E → ℝ}
    {q : E → ℂ} (hl : ContDiff ℝ ∞ l) (hl1 : ∀ x, l x ∈ Ioo (-1 : ℝ) 1) (hθ : ContDiff ℝ ∞ θ)
    (hq : ContDiff ℝ ∞ q) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => circleImage Φ (l x) (θ x) (q x) (t x) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hE : ContDiff ℝ ∞ fun x => (Circle.exp (t x + θ x) : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (ht.add hθ)).mul contDiff_const).cexp
  have hP : ContDiffAt ℝ ∞
      (fun x => ((Circle.exp (t x + θ x) : ℂ), polePoint 1 (q x))) x :=
    hE.contDiffAt.prodMk (contDiff_polePoint_one.comp hq).contDiffAt
  have hR := mem_coordRing_polePoint (Circle.norm_coe (Circle.exp (t x + θ x))) (q x)
  have hi : ContDiffAt ℝ ∞
      (fun x => Φ.invFun (ringPoint ((Circle.exp (t x + θ x) : ℂ), polePoint 1 (q x)))) x :=
    (Φ.smooth_inv _ (ringPoint_mem_ring hR)).comp x
      (f := fun x => ringPoint ((Circle.exp (t x + θ x) : ℂ), polePoint 1 (q x)))
      ((contDiffAt_ringPoint (height_mem_Ioo_of_mem_coordRing hR)).comp x
        (f := fun x => ((Circle.exp (t x + θ x) : ℂ), polePoint 1 (q x))) hP)
  exact (contDiffAt_ringConj_boost (hl1 x) (invFun_circle_mem Φ (θ x) (q x) (t x))).comp x
    (f := fun x => (l x, Φ.invFun (ringPoint ((Circle.exp (t x + θ x) : ℂ), polePoint 1 (q x)))))
    (hl.contDiffAt.prodMk hi)

/-- The boosted curves do not stop. -/
theorem deriv_circleImage_ne_zero {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) (q : ℂ) (t : ℝ) :
    deriv (circleImage Φ l θ q) t ≠ 0 := by
  intro h0
  have hl' : -l ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hl.2], by linarith [hl.1]⟩
  have hy := circleImage_mem Φ hl θ q t
  have hy' := mapsTo_ringConj (mapsTo_boost hl') hy
  have hF : DifferentiableAt ℝ (fun y => (ringCoord (Φ (ringConj (boost (-l)) y))).1)
      (circleImage Φ l θ q t) := by
    refine (ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)).fst
    refine (contDiffAt_ringCoord (zPart_ne_zero (Φ.mapsTo hy'))).comp _
      (f := fun y => Φ (ringConj (boost (-l)) y)) ((Φ.smooth _ hy').comp _
        (f := fun y => ringConj (boost (-l)) y) ?_)
    exact (contDiffAt_ringConj_boost hl' hy).comp _
      (f := fun y => (-l, y)) (contDiffAt_const.prodMk contDiffAt_id)
  have hc : DifferentiableAt ℝ (circleImage Φ l θ q) t :=
    ((contDiff_circleImage Φ (l := fun _ : ℝ => l) contDiff_const (fun _ => hl)
      (θ := fun _ => θ) contDiff_const (q := fun _ => q) contDiff_const
      contDiff_id).differentiable (by simp)) t
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  rw [h0, map_zero] at hcomp
  have he : ((fun y => (ringCoord (Φ (ringConj (boost (-l)) y))).1) ∘ circleImage Φ l θ q) =
      fun t => Complex.exp (((t + θ : ℝ) : ℂ) * Complex.I) := funext fun s => by
    simp only [comp_apply, apply_ringConj_circleImage Φ hl, Circle.coe_exp]
  rw [he] at hcomp
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (((t + θ : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((t + θ : ℝ) : ℂ) * Complex.I) * Complex.I) t := by
    simpa using ((((hasDerivAt_id t).add_const θ).ofReal_comp).mul_const Complex.I).cexp
  exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero (hd.unique hcomp)

/-- Boosted curves over different chart points are disjoint and do not repeat. -/
theorem circleImage_inj {m : ℕ} {l θ : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) {q : Fin m → ℂ}
    (hq : Injective q) {i j : Fin m} {s t : ℝ}
    (h : circleImage Φ l θ (q i) s = circleImage Φ l θ (q j) t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h' := congrArg (fun y => ringCoord (Φ (ringConj (boost (-l)) y))) h
  simp only [apply_ringConj_circleImage Φ hl, Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  refine ⟨hq ?_, ?_⟩
  · have e := congrArg poleChart h2
    rwa [poleChart_polePoint one_pos, poleChart_polePoint one_pos] at e
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective h1)
    exact ⟨k, by linarith⟩

/-- The boosted curves are periodic. -/
theorem periodic_circleImage (l θ : ℝ) (q : ℂ) :
    Periodic (circleImage Φ l θ q) (2 * Real.pi) := fun t => by
  rw [circleImage, circleImage, show Circle.exp (t + 2 * Real.pi + θ) = Circle.exp (t + θ) from
    Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩]

/-- Boosted curves of positive height form a link of the sphere. -/
theorem exists_circleImage_link {m : ℕ} {l θ : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) {q : Fin m → ℂ}
    (hq : Injective q) (hpos : ∀ i t, 0 < circleHeight Φ l θ (q i) t) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m,
      ∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) = circleImage Φ l θ (q i) t :=
  ⟨Knot.Link.ofSphereCurve (fun i => circleImage Φ l θ (q i))
    (fun _ => contDiff_circleImage Φ contDiff_const (fun _ => hl) contDiff_const contDiff_const
      contDiff_id)
    (fun i t => mem_sphere_zero_iff_norm.2 (norm_circleImage Φ hl (hpos i t)))
    (fun i => periodic_circleImage Φ l θ (q i))
    (fun i t => deriv_circleImage_ne_zero Φ hl θ (q i) t)
    (fun _ _ _ _ h => circleImage_inj Φ hl hq h), fun _ _ => rfl⟩

/-- Moving the boost, the shift and the chart points moves the link by an isotopy. -/
theorem isotopicB_of_circleImage {m : ℕ}
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {l θ : ℝ → ℝ} {q : Fin m → ℝ → ℂ} (hl : ContDiff ℝ ∞ l) (hl1 : ∀ u, l u ∈ Ioo (-1 : ℝ) 1)
    (hθ : ContDiff ℝ ∞ θ) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hqi : ∀ u ∈ Icc (0 : ℝ) 1, Injective fun i => q i u)
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, 0 < circleHeight Φ (l u) (θ u) (q i u) t)
    (h0 : ∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) = circleImage Φ (l 0) (θ 0) (q i 0) t)
    (h1 : ∀ i t, (L' i t : EuclideanSpace ℝ (Fin 4)) = circleImage Φ (l 1) (θ 1) (q i 1) t) :
    L.IsotopicB L' :=
  Knot.Link.isotopic_of_sphereCurveFamily L L'
    (fun u i t => circleImage Φ (l u) (θ u) (q i u) t)
    (fun i => contDiff_circleImage Φ (hl.comp contDiff_fst) (fun p => hl1 p.1)
      (hθ.comp contDiff_fst) ((hq i).comp contDiff_fst) contDiff_snd)
    (fun u hu i t => mem_sphere_zero_iff_norm.2 (norm_circleImage Φ (hl1 u) (hpos u hu i t)))
    (fun u _ i => periodic_circleImage Φ (l u) (θ u) (q i u))
    (fun u _ i t => deriv_circleImage_ne_zero Φ (hl1 u) (θ u) (q i u) t)
    (fun u hu _ _ _ _ h => circleImage_inj Φ (hl1 u) (hqi u hu) h)
    (fun i t => (h0 i t).symm) fun i t => (h1 i t).symm

/-- The ratio `2 l / (1 + l²)` increases on `[0, 1]`. -/
theorem two_mul_div_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    2 * a / (1 + a ^ 2) ≤ 2 * b / (1 + b ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hab)
    (sub_nonneg.2 (mul_le_one₀ (hab.trans hb) (ha.trans hab) hb : a * b ≤ 1))]

/-- The height is kept positive by a stronger boost. -/
theorem circleHeight_pos_mono {l l' θ : ℝ} {q : ℂ} {t : ℝ} (h0 : 0 ≤ l) (h : l ≤ l') (h1 : l' ≤ 1)
    (hpos : 0 < circleHeight Φ l θ q t) : 0 < circleHeight Φ l' θ q t :=
  hpos.trans_le (add_le_add le_rfl (two_mul_div_le h0 h h1))

/-- A strong boost makes all the curves over the disc positive. -/
theorem exists_boost_pos (hoff : ∀ x ∈ solidRing, (ringCoord x).2.1 = -1 →
      0 < (ringCoord (Φ x)).2.1) :
    ∃ l₀ : ℝ, l₀ < 1 ∧ ∀ l ∈ Ico l₀ 1, ∀ θ q t, ‖q‖ ≤ 1 → 0 < circleHeight Φ l θ q t := by
  set a : ℂ × ℂ → ℝ := fun p => (ringCoord (Φ.invFun (ringPoint (p.1, polePoint 1 p.2)))).2.1
  set K : Set (ℂ × ℂ) := sphere 0 1 ×ˢ closedBall 0 1
  have hm : ∀ p ∈ K, (p.1, polePoint 1 p.2) ∈ coordRing := fun p hp =>
    mem_coordRing_polePoint (mem_sphere_zero_iff_norm.1 hp.1) p.2
  have hac : ContinuousOn a K := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    have hx := ringPoint_mem_ring (hm p hp)
    have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ringPoint (p.1, polePoint 1 p.2)) p :=
      (contDiffAt_ringPoint (height_mem_Ioo_of_mem_coordRing (hm p hp))).comp p
        (f := fun p : ℂ × ℂ => (p.1, polePoint 1 p.2))
        (contDiffAt_fst.prodMk (contDiff_polePoint_one.contDiffAt.comp p contDiffAt_snd))
    have h2 : ContDiffAt ℝ ∞
        (fun p : ℂ × ℂ => ringCoord (Φ.invFun (ringPoint (p.1, polePoint 1 p.2)))) p :=
      ((contDiffAt_ringCoord (zPart_ne_zero (Φ.mapsTo_inv hx))).comp _
        (Φ.smooth_inv _ hx)).comp p (f := fun p : ℂ × ℂ => ringPoint (p.1, polePoint 1 p.2)) h1
    exact (h2.snd.fst).continuousAt
  have hgt : ∀ p ∈ K, -1 < a p := fun p hp => by
    have hx := ringPoint_mem_ring (hm p hp)
    refine lt_of_le_of_ne (height_mem_of_mem_coordRing
      (ringCoord_mem_coordRing (Φ.mapsTo_inv hx))).1 fun he => ?_
    have h := hoff _ (Φ.mapsTo_inv hx) he.symm
    rw [Φ.right_inv _ hx, ringCoord_ringPoint_of_mem (hm p hp)] at h
    exact (polePoint_fst_nonpos (mem_closedBall_zero_iff.1 hp.2)).not_gt h
  obtain ⟨p₀, hp₀, hmin⟩ := ((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_isMinOn
    ⟨((1 : ℂ), (0 : ℂ)), by simp⟩ hac
  refine ⟨max 0 ((1 - a p₀) / 2), max_lt one_pos (by linarith [hgt p₀ hp₀]),
    fun l hl θ q t hq => ?_⟩
  have hl0 : 0 ≤ l := (le_max_left _ _).trans hl.1
  have hlow : a p₀ ≤ a ((Circle.exp (t + θ) : ℂ), q) :=
    hmin ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), mem_closedBall_zero_iff.2 hq⟩
  have hle : l ≤ 2 * l / (1 + l ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hl0 (show (0 : ℝ) ≤ 1 - l ^ 2 by nlinarith [hl.2])]
  have hhalf : (1 - a p₀) / 2 ≤ l := (le_max_right _ _).trans hl.1
  show 0 < a ((Circle.exp (t + θ) : ℂ), q) + 2 * l / (1 + l ^ 2)
  linarith [hgt p₀ hp₀]

/-- Points of the lower half pulled back by a squeezed map are boosted images of circles. -/
theorem squeezed_invFun_lowPoint {Φ' : RingMap} {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1)
    (hinv : Φ'.invFun = ringConj (boost l) ∘ Φ.invFun ∘ ringConj (boost (-l))) (t : ℝ) (w : ℂ) :
    Φ'.invFun (lowPoint ((Circle.exp t : ℂ), w)) =
      circleImage Φ l 0 (((1 - l) / (1 + l)) • w) t := by
  have hu := Circle.norm_coe (Circle.exp t)
  rw [hinv, comp_apply, comp_apply, lowPoint_eq_ringPoint hu,
    ringConj_ringPoint _ (mem_coordRing_polePoint hu w),
    boost_polePoint ⟨by linarith [hl.2], by linarith [hl.1]⟩, circleImage, add_zero,
    ← sub_eq_add_neg, sub_neg_eq_add]

/-- The tube of the squeezed map has, up to isotopy, the pair of core and parallel given by the
curves over `0` and a nonzero point of the disc before squeezing, or either one alone. -/
theorem exists_squeezed_tube (Φ' : RingMap) {l : ℝ} (hl : l ∈ Ico (0 : ℝ) 1) (hΦ' : Φ'.IsSpread)
    (hinv : Φ'.invFun = ringConj (boost l) ∘ Φ.invFun ∘ ringConj (boost (-l)))
    (hoff : ∀ x ∈ solidRing, (ringCoord x).2.1 = -1 → 0 < (ringCoord (Φ x)).2.1)
    {m : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {θ : ℝ} {p : ℂ}
    (hp0 : p ≠ 0) (hp : ‖p‖ ≤ 1) (e : Fin m ↪ Fin 2)
    (hM' : ∀ j t, (M j t : EuclideanSpace ℝ (Fin 4)) =
      Φ.invFun (ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 (if e j = 0 then 0 else p))))
    (hM : ∀ i t, 1 / 2 < ‖zPart (M i t : EuclideanSpace ℝ (Fin 4))‖) :
    ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K),
      (∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        (T 0 (t, w) : EuclideanSpace ℝ (Fin 4)) =
          Φ'.invFun (lowPoint ((Circle.exp t : ℂ), w))) ∧
      ((T.corePair 0).sublink e).IsotopicB M := by
  obtain ⟨K, T, hT⟩ := exists_tube_lowPoint Φ' hΦ'
  refine ⟨K, T, hT, ?_⟩
  have hlI : l ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hl.1], hl.2⟩
  set k := (1 - l) / (1 + l)
  have hk : 0 < k := div_pos (by linarith [hl.2]) (by linarith [hl.1])
  have hk1 : k ≤ 1 := by rw [div_le_one (by linarith [hl.1])]; linarith [hl.1]
  set qT : Fin m → ℂ := fun j => k • (((e j : Fin 2) : ℕ) : ℂ) with hqT
  set qM : Fin m → ℂ := fun j => if e j = 0 then 0 else p with hqM
  have hj : ∀ j : Fin m, ‖(((e j : Fin 2) : ℕ) : ℂ)‖ ≤ 1 := fun j => by
    generalize e j = i
    fin_cases i <;> simp
  have hTval : ∀ j t, ((T.corePair 0).sublink e j t : EuclideanSpace ℝ (Fin 4)) =
      circleImage Φ l 0 (qT j) t := fun j t => by
    show (T 0 (t, (((e j : Fin 2) : ℕ) : ℂ)) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hT t _ (hj j), squeezed_invFun_lowPoint Φ hlI hinv]
  have hMval : ∀ j t, (M j t : EuclideanSpace ℝ (Fin 4)) = circleImage Φ 0 θ (qM j) t :=
    fun j t => by
      rw [circleImage, ringConj, comp_apply, comp_apply, boost_zero,
        ringPoint_ringCoord (zPart_ne_zero (invFun_circle_mem Φ θ _ t))]
      exact hM' j t
  -- heights
  have hposM : ∀ l' ∈ Ico (0 : ℝ) 1, ∀ j t, 0 < circleHeight Φ l' θ (qM j) t := fun l' hl' j t => by
    refine circleHeight_pos_mono Φ le_rfl hl'.1 hl'.2.le
      (circleHeight_pos_of_half_lt Φ (by norm_num) ?_)
    rw [← hMval]
    exact hM j t
  have hposT : ∀ l' ∈ Ico l 1, ∀ j t, 0 < circleHeight Φ l' 0 (qT j) t := fun l' hl' j t => by
    refine circleHeight_pos_mono Φ hl.1 hl'.1 hl'.2.le (circleHeight_pos_of_half_lt Φ hlI ?_)
    rw [← squeezed_invFun_lowPoint Φ hlI hinv]
    have hu := Circle.norm_coe (Circle.exp t)
    have hr : ‖zPart (lowPoint ((Circle.exp t : ℂ), (((e j : Fin 2) : ℕ) : ℂ)))‖ ≤ 11 / 20 := by
      rw [norm_zPart_lowPoint hu]
      linarith [(lowRad_le_half_iff (sq_nonneg ‖(((e j : Fin 2) : ℕ) : ℂ)‖)).2
        (pow_le_one₀ (norm_nonneg _) (hj j))]
    linarith [(hΦ' _ (lowPoint_mem_ring hu) hr).2]
  obtain ⟨l₀, hl₀, hdisc⟩ := exists_boost_pos Φ hoff
  set L := max l l₀
  have hL : L ∈ Ico l 1 := ⟨le_max_left _ _, max_lt hl.2 hl₀⟩
  have hLI : L ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hl.1, hL.1], hL.2⟩
  have hinjT : Injective qT := fun i j h => by
    have := smul_right_injective ℂ hk.ne' h
    exact e.injective (Fin.ext (Nat.cast_injective this))
  have hinjM : Injective qM := fun i j h => by
    refine e.injective ?_
    revert h
    simp only [qM]
    generalize e i = a, e j = b
    fin_cases a <;> fin_cases b <;> simp [hp0, Ne.symm hp0]
  obtain ⟨P, hP⟩ := exists_circleImage_link Φ hLI hinjT fun j t => hposT L hL j t
  obtain ⟨Q, hQ⟩ := exists_circleImage_link Φ hLI hinjM
    fun j t => hposM L ⟨hl.1.trans hL.1, hL.2⟩ j t
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ01 : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  have hrise : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) L → a ≤ b → b ≤ L → ∀ u,
      a + σ u * (b - a) ∈ Icc a b ∧ a + σ u * (b - a) ∈ Ioo (-1 : ℝ) 1 := fun a b ha hab hb u => by
    have h1 := mul_nonneg (hσ01 u).1 (sub_nonneg.2 hab)
    have h2 := mul_le_mul_of_nonneg_right (hσ01 u).2 (sub_nonneg.2 hab)
    exact ⟨⟨by linarith, by linarith⟩, by linarith [ha.1], by linarith [hL.2]⟩
  have e1 : ((T.corePair 0).sublink e).IsotopicB P := by
    have hr := hrise l L ⟨hl.1, hL.1⟩ hL.1 le_rfl
    refine isotopicB_of_circleImage Φ (l := fun u => l + σ u * (L - l)) (θ := fun _ => 0)
      (q := fun j _ => qT j) (contDiff_const.add (hσ.mul contDiff_const)) (fun u => (hr u).2)
      contDiff_const (fun _ => contDiff_const) (fun _ _ => hinjT)
      (fun u _ j t => hposT _ ⟨(hr u).1.1, (hr u).2.2⟩ j t) (fun j t => ?_) fun j t => ?_
    · simpa [hσ0] using hTval j t
    · simpa [hσ1] using hP j t
  have e2 : P.IsotopicB Q := by
    set c : ℝ → ℂ := fun u =>
      Complex.exp ((1 - σ u : ℝ) * (Real.log k : ℂ) + (σ u : ℝ) * Complex.log p)
    have hc0 : ∀ u, c u ≠ 0 := fun u => Complex.exp_ne_zero _
    have hc1 : ∀ u, ‖c u‖ ≤ 1 := fun u => by
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.log_re]
      nlinarith [(hσ01 u).1, (hσ01 u).2, Real.log_nonpos hk.le hk1,
        Real.log_nonpos (norm_nonneg p) hp]
    refine isotopicB_of_circleImage Φ (l := fun _ => L) (θ := fun u => σ u * θ)
      (q := fun j u => if e j = 0 then 0 else c u) contDiff_const (fun _ => hLI)
      (hσ.mul contDiff_const) (fun j => ?_) (fun u _ i j => ?_)
      (fun u _ j t => hdisc L ⟨le_max_right _ _, hL.2⟩ _ _ _ ?_) (fun j t => ?_) fun j t => ?_
    · split_ifs
      · exact contDiff_const
      · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hσ)).mul
          contDiff_const |>.add ((Complex.ofRealCLM.contDiff.comp hσ).mul contDiff_const)).cexp
    · intro h
      refine e.injective ?_
      revert h
      dsimp only
      generalize e i = a, e j = b
      fin_cases a <;> fin_cases b <;> simp [hc0, (hc0 _).symm]
    · split_ifs
      · simp
      · exact hc1 u
    · rw [hP]
      simp only [qT]
      generalize e j = i
      fin_cases i
      · simp [hσ0]
      · simp [hσ0, c, ← Complex.ofReal_exp, Real.exp_log hk]
    · rw [hQ]
      simp only [qM]
      generalize e j = i
      fin_cases i
      · simp [hσ1]
      · simp [hσ1, c, Complex.exp_log hp0]
  have e3 : M.IsotopicB Q := by
    have hr := hrise 0 L ⟨le_rfl, hl.1.trans hL.1⟩ (hl.1.trans hL.1) le_rfl
    refine isotopicB_of_circleImage Φ (l := fun u => 0 + σ u * (L - 0)) (θ := fun _ => θ)
      (q := fun j _ => qM j) (contDiff_const.add (hσ.mul contDiff_const)) (fun u => (hr u).2)
      contDiff_const (fun _ => contDiff_const) (fun _ _ => hinjM)
      (fun u _ j t => hposM _ ⟨(hr u).1.1, (hr u).2.2⟩ j t) (fun j t => ?_) fun j t => ?_
    · simpa [hσ0] using hMval j t
    · simpa [hσ1] using hQ j t
  exact (e1.trans e2).trans e3.symm

end Kirby.DualHandles

end
