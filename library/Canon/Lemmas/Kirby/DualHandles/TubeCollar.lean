/-
The collar of the ring in the ball that a tube of a knot gives.
-/
import Canon.Lemmas.DehnSurgery.ConjugateCorePair
import Canon.Lemmas.Kirby.DualHandles.BoundaryPoint
import Canon.Lemmas.Kirby.DualHandles.CollarGluing
import Canon.Lemmas.Kirby.ZeroTrace.CollarMap
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# The collar of a tube

In the coordinates `(u, a, b)` of the ring an inversion of the ball `a² + ‖b‖² ≤ 1` about its point
`a = 1` gives the half-space `0 ≤ s` of points `(s, p)`, the lower half of the boundary of the ring
being `s = 0`, `‖p‖ ≤ 1`.  With a tube `T` of a knot the map `(u, s, p) ↦ (1 - s / 3) • T (u, p)`
then embeds the part of the ring near this lower half into the 4-ball.

## Main results

* `Kirby.DualHandles.exists_ringCollar`: up to a reflection of the discs every tube is a collar.
-/

open Set Metric Filter Function Module
open scoped Topology ContDiff Manifold ComplexConjugate

noncomputable section

namespace Kirby.DualHandles

/-! ### The inversion -/

/-- The part `0 < r < 3/5` of `ℝ⁴`. -/
def tubeDomain : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < ‖zPart x‖ ∧ ‖zPart x‖ < 3 / 5}

/-- The domain is open. -/
theorem isOpen_tubeDomain : IsOpen tubeDomain :=
  (isOpen_lt continuous_const contDiff_zPart.continuous.norm).inter
    (isOpen_lt contDiff_zPart.continuous.norm continuous_const)

/-- The part `r < 3/5` of the ring lies in the domain. -/
theorem nearRing_subset_tubeDomain : nearRing ⊆ tubeDomain := fun _ hx =>
  ⟨norm_zPart_pos (zPart_ne_zero hx.1), hx.2⟩

/-- The squared distance of a point of the coordinate ball from its point `a = 1`. -/
def poleDist (c : ℝ × ℂ) : ℝ := (1 - c.1) ^ 2 + ‖c.2‖ ^ 2

/-- The coordinates `(a, p)` in the handle of the point with coordinates `c` in the ring. -/
def toHandle (c : ℂ × ℝ × ℂ) : ℂ × ℂ :=
  (((2 + 2 * (1 - c.2.1) / poleDist c.2) / 3) • c.1, (2 / poleDist c.2) • c.2.2)

/-- The coordinates in the ring of the point with coordinates `q` in the handle. -/
def ofHandle (q : ℂ × ℂ) : ℂ × ℝ × ℂ :=
  (‖q.1‖⁻¹ • q.1, 1 - 2 * (3 * ‖q.1‖ - 2) / ((3 * ‖q.1‖ - 2) ^ 2 + ‖q.2‖ ^ 2),
    (2 / ((3 * ‖q.1‖ - 2) ^ 2 + ‖q.2‖ ^ 2)) • q.2)

/-- Off the pole the distance is positive. -/
theorem poleDist_pos {c : ℝ × ℂ} (h : c.1 < 1) : 0 < poleDist c :=
  add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) (sq_nonneg _)

/-- The norm of the first coordinate in the handle. -/
theorem norm_toHandle_fst {c : ℂ × ℝ × ℂ} (hu : ‖c.1‖ = 1) (h : c.2.1 < 1) :
    ‖(toHandle c).1‖ = (2 + 2 * (1 - c.2.1) / poleDist c.2) / 3 := by
  have h0 : 0 < 2 * (1 - c.2.1) / poleDist c.2 :=
    div_pos (by linarith) (poleDist_pos h)
  rw [toHandle, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]

/-- The second map undoes the first. -/
theorem ofHandle_toHandle {c : ℂ × ℝ × ℂ} (hu : ‖c.1‖ = 1) (h : c.2.1 < 1) :
    ofHandle (toHandle c) = c := by
  have hN := poleDist_pos h
  have h0 : 0 < 2 * (1 - c.2.1) / poleDist c.2 := div_pos (by linarith) hN
  have hn := norm_toHandle_fst hu h
  have hσ : 3 * ‖(toHandle c).1‖ - 2 = 2 * (1 - c.2.1) / poleDist c.2 := by
    rw [hn]
    ring
  have hp : ‖(toHandle c).2‖ ^ 2 = (2 / poleDist c.2) ^ 2 * ‖c.2.2‖ ^ 2 := by
    rw [toHandle, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hD : (3 * ‖(toHandle c).1‖ - 2) ^ 2 + ‖(toHandle c).2‖ ^ 2 = 4 / poleDist c.2 := by
    rw [hσ, hp]
    have : ‖c.2.2‖ ^ 2 = poleDist c.2 - (1 - c.2.1) ^ 2 := by rw [poleDist]; ring
    rw [this]
    field_simp
    ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ‖(toHandle c).1‖⁻¹ • (toHandle c).1 = c.1
    rw [hn, toHandle, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · show 1 - 2 * (3 * ‖(toHandle c).1‖ - 2) / _ = c.2.1
    rw [hD, hσ]
    field_simp
    ring
  · show (2 / _) • (toHandle c).2 = c.2.2
    rw [hD, toHandle, smul_smul]
    convert! one_smul ℝ c.2.2 using 2
    field_simp
    norm_num

/-- The first map is smooth off the pole. -/
theorem contDiffAt_toHandle {c : ℂ × ℝ × ℂ} (h : c.2.1 < 1) : ContDiffAt ℝ ∞ toHandle c := by
  have ha : ContDiffAt ℝ ∞ (fun c : ℂ × ℝ × ℂ => 1 - c.2.1) c :=
    contDiffAt_const.sub (contDiffAt_fst.comp c contDiffAt_snd)
  have hb : ContDiffAt ℝ ∞ (fun c : ℂ × ℝ × ℂ => c.2.2) c := contDiffAt_snd.comp c contDiffAt_snd
  have hN : ContDiffAt ℝ ∞ (fun c : ℂ × ℝ × ℂ => poleDist c.2) c :=
    (ha.pow 2).add (hb.norm_sq ℝ)
  have h0 := (poleDist_pos h).ne'
  exact (((contDiffAt_const.add ((contDiffAt_const.mul ha).div hN h0)).div_const 3).smul
    contDiffAt_fst).prodMk ((contDiffAt_const.div hN h0).smul hb)

/-- The second map is smooth where its denominators do not vanish. -/
theorem contDiffAt_ofHandle {q : ℂ × ℂ} (h : q.1 ≠ 0)
    (h0 : (3 * ‖q.1‖ - 2) ^ 2 + ‖q.2‖ ^ 2 ≠ 0) : ContDiffAt ℝ ∞ ofHandle q := by
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.1‖) q := contDiffAt_fst.norm ℝ h
  have hσ : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => 3 * ‖q.1‖ - 2) q :=
    (contDiffAt_const.mul hn).sub contDiffAt_const
  have hN : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (3 * ‖q.1‖ - 2) ^ 2 + ‖q.2‖ ^ 2) q :=
    (hσ.pow 2).add (contDiffAt_snd.norm_sq ℝ)
  exact ((hn.inv (norm_ne_zero_iff.2 h)).smul contDiffAt_fst).prodMk
    ((contDiffAt_const.sub ((contDiffAt_const.mul hσ).div hN h0)).prodMk
      ((contDiffAt_const.div hN h0).smul contDiffAt_snd))

/-- The height is below `1/2` on the domain. -/
theorem ringCoord_height_lt {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ tubeDomain) :
    (ringCoord x).2.1 < 1 / 2 := by
  show height ‖zPart x‖ < 1 / 2
  rw [height, div_lt_iff₀ (by linarith [hx.1])]
  linarith [hx.2]

/-- The coordinates in the handle of a point of the domain. -/
theorem norm_toHandle_ringCoord {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ tubeDomain) :
    0 < ‖(toHandle (ringCoord x)).1‖ ∧ ‖(toHandle (ringCoord x)).1‖ < 2 ∧
      (1 ≤ ‖(toHandle (ringCoord x)).1‖ ↔ x ∈ solidRing) := by
  have hz : zPart x ≠ 0 := norm_pos_iff.1 hx.1
  have hu := norm_ringCoord_fst hz
  have ha := ringCoord_height_lt hx
  set c := ringCoord x with hc
  have hN : 0 < poleDist c.2 := poleDist_pos (by linarith)
  have h0 : 0 < 2 * (1 - c.2.1) / poleDist c.2 := div_pos (by linarith) hN
  rw [norm_toHandle_fst hu (by linarith)]
  refine ⟨by positivity, ?_, ?_⟩
  · have : 2 * (1 - c.2.1) / poleDist c.2 < 4 := by
      rw [div_lt_iff₀ hN, poleDist]
      nlinarith [sq_nonneg ‖c.2.2‖]
    linarith
  · have e : x ∈ solidRing ↔ c.2.1 ^ 2 + ‖c.2.2‖ ^ 2 ≤ 1 := by
      rw [← ringPoint_mem_ring_iff hu (ringCoord_height_mem hz), hc, ringPoint_ringCoord hz]
    rw [e, show (1 : ℝ) ≤ (2 + 2 * (1 - c.2.1) / poleDist c.2) / 3 ↔
      1 ≤ 2 * (1 - c.2.1) / poleDist c.2 by constructor <;> intro h <;> linarith,
      le_div_iff₀ hN, poleDist]
    constructor <;> intro h <;> nlinarith

/-- The coordinates in the handle are smooth on the domain, with injective differential. -/
theorem contDiffAt_toHandle_ringCoord {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ tubeDomain) :
    ContDiffAt ℝ ∞ (fun x => toHandle (ringCoord x)) x ∧
      Injective (fderiv ℝ (fun x => toHandle (ringCoord x)) x) := by
  have hz : zPart x ≠ 0 := norm_pos_iff.1 hx.1
  have hs : ContDiffAt ℝ ∞ (fun x => toHandle (ringCoord x)) x :=
    (contDiffAt_toHandle (by linarith [ringCoord_height_lt hx])).comp x (contDiffAt_ringCoord hz)
  refine ⟨hs, ?_⟩
  have hinv : ∀ y ∈ tubeDomain, ringPoint (ofHandle (toHandle (ringCoord y))) = y := fun y hy => by
    have hy0 : zPart y ≠ 0 := norm_pos_iff.1 hy.1
    rw [ofHandle_toHandle (norm_ringCoord_fst hy0) (by linarith [ringCoord_height_lt hy]),
      ringPoint_ringCoord hy0]
  have hq : (toHandle (ringCoord x)).1 ≠ 0 := norm_pos_iff.1 (norm_toHandle_ringCoord hx).1
  have hσ : 3 * ‖(toHandle (ringCoord x)).1‖ - 2 ≠ 0 := by
    rw [norm_toHandle_fst (norm_ringCoord_fst hz) (by linarith [ringCoord_height_lt hx])]
    have : 0 < 2 * (1 - (ringCoord x).2.1) / poleDist (ringCoord x).2 :=
      div_pos (by linarith [ringCoord_height_lt hx]) (poleDist_pos (by
        linarith [ringCoord_height_lt hx]))
    intro h
    linarith
  have hB : ContDiffAt ℝ ∞ (fun q => ringPoint (ofHandle q)) (toHandle (ringCoord x)) := by
    refine ContDiffAt.comp (g := ringPoint) (f := ofHandle) _ ?_
      (contDiffAt_ofHandle hq (by positivity))
    rw [ofHandle_toHandle (norm_ringCoord_fst hz) (by linarith [ringCoord_height_lt hx])]
    exact contDiffAt_ringPoint (ringCoord_height_mem hz)
  have hid := (HasFDerivAt.comp (g := fun q => ringPoint (ofHandle q)) x
    (hB.differentiableAt (by simp)).hasFDerivAt
    (hs.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq (f₁ := id)
    ((eventually_of_mem (isOpen_tubeDomain.mem_nhds hx) hinv).mono fun _ h => h.symm)
  intro v w h
  have hkey := hid.unique (hasFDerivAt_id x)
  have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v) hkey
  have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L w) hkey
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, h]

/-! ### The collar of a tube -/

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube L) (i : Fin n)

/-- The embedding of the part of the ring near the lower half of its boundary in the ball. -/
def tubeCollar (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  collarMap T i (toHandle (ringCoord x))

/-- The embedding is smooth on the domain, with bijective differential. -/
theorem contDiffAt_tubeCollar {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ tubeDomain) :
    ContDiffAt ℝ ∞ (tubeCollar T i) x ∧ Bijective (fderiv ℝ (tubeCollar T i) x) := by
  obtain ⟨h0, h2, -⟩ := norm_toHandle_ringCoord hx
  obtain ⟨hs, hi⟩ := contDiffAt_toHandle_ringCoord hx
  have hq := norm_pos_iff.1 h0
  have hc := contDiffAt_collarMap T i hq
  refine ⟨hc.comp x hs, ?_⟩
  have hf : fderiv ℝ (tubeCollar T i) x = (fderiv ℝ (collarMap T i) (toHandle (ringCoord x))).comp
      (fderiv ℝ (fun x => toHandle (ringCoord x)) x) :=
    ((hc.differentiableAt (by simp)).hasFDerivAt.comp x
      (hs.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hinj : Injective (fderiv ℝ (tubeCollar T i) x) := by
    rw [hf]
    exact (bijective_fderiv_collarMap T i hq h2).1.comp hi
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (tubeCollar T i) x).toLinearMap)).1 hinj⟩

/-- The embedding is injective on the domain. -/
theorem injOn_tubeCollar : InjOn (tubeCollar T i) tubeDomain := fun x hx y hy e => by
  have hx0 : zPart x ≠ 0 := norm_pos_iff.1 hx.1
  have hy0 : zPart y ≠ 0 := norm_pos_iff.1 hy.1
  have h := injOn_collarMap T i
    ⟨(norm_toHandle_ringCoord hx).1, (norm_toHandle_ringCoord hx).2.1⟩
    ⟨(norm_toHandle_ringCoord hy).1, (norm_toHandle_ringCoord hy).2.1⟩ e
  have h' := congrArg ofHandle h
  rw [ofHandle_toHandle (norm_ringCoord_fst hx0) (by linarith [ringCoord_height_lt hx]),
    ofHandle_toHandle (norm_ringCoord_fst hy0) (by linarith [ringCoord_height_lt hy])] at h'
  rw [← ringPoint_ringCoord hx0, h', ringPoint_ringCoord hy0]

/-- The points of the ring are those that go to the closed ball. -/
theorem tubeCollar_mem_closedBall_iff {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ tubeDomain) :
    tubeCollar T i x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ x ∈ solidRing := by
  obtain ⟨-, h2, h⟩ := norm_toHandle_ringCoord hx
  rw [mem_closedBall_zero_iff, tubeCollar, norm_collarMap T i h2.le, ← h]
  constructor <;> intro h <;> linarith

/-- On the boundary of the ring the embedding is the tube. -/
theorem tubeCollar_lowPoint (t : ℝ) (p : ℂ) :
    tubeCollar T i (lowPoint ((Circle.exp t : ℂ), p)) = T i (t, p) := by
  have hu : ‖(Circle.exp t : ℂ)‖ = 1 := Circle.norm_coe _
  have ht : 0 < ‖p‖ ^ 2 + 1 := by positivity
  have hc : toHandle ((Circle.exp t : ℂ), polePoint 1 p) = ((Circle.exp t : ℂ), p) := by
    have hN : poleDist (polePoint 1 p) = 4 / (‖p‖ ^ 2 + 1) := by
      rw [poleDist]
      simp only [polePoint, one_mul, mul_one, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    refine Prod.ext ?_ ?_
    · show ((2 + 2 * (1 - (polePoint 1 p).1) / poleDist (polePoint 1 p)) / 3) • _ = _
      rw [hN]
      convert! one_smul ℝ (Circle.exp t : ℂ) using 2
      simp only [polePoint, one_mul]
      field_simp
      ring
    · show (2 / poleDist (polePoint 1 p)) • (polePoint 1 p).2 = p
      rw [hN, polePoint, smul_smul]
      convert! one_smul ℝ p using 2
      field_simp
      norm_num
  rw [tubeCollar, lowPoint_eq_ringPoint hu, ringCoord_ringPoint hu
    (height_mem_Ioo_of_mem_coordRing (mem_coordRing_polePoint hu p)), hc, collarMap, hu]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  exact congrArg Subtype.val (T.apply_eq_iff.2 ⟨rfl, rfl, m, by rw [hm]; ring⟩)

/-- The domain is connected. -/
theorem isPreconnected_tubeDomain : IsPreconnected tubeDomain := by
  have h : tubeDomain = (fun p : ℝ × ℝ × ℂ => toR4 ((p.1 : ℂ) * Circle.exp p.2.1, p.2.2)) ''
      (Ioo 0 (3 / 5) ×ˢ univ) := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · refine ⟨(‖zPart x‖, Complex.arg (zPart x), wPart x), ⟨hx, mem_univ _⟩, ?_⟩
      show toR4 ((‖zPart x‖ : ℂ) * Circle.exp (Complex.arg (zPart x)), wPart x) = x
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I, toR4_parts]
    · rintro _ ⟨p, hp, rfl⟩
      show 0 < ‖zPart _‖ ∧ ‖zPart _‖ < 3 / 5
      rw [zPart_toR4, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hp.1.1.le]
      exact hp.1
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- The reflection of the second complex coordinate. -/
def reflectW : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  toR4.symm.trans (((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE).trans toR4)

/-- The reflection in coordinates. -/
theorem reflectW_apply (x : EuclideanSpace ℝ (Fin 4)) :
    reflectW x = toR4 (zPart x, conj (wPart x)) := rfl

/-- The reflection reverses the orientation. -/
theorem det_reflectW :
    LinearMap.det (reflectW : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).toLinearMap =
      -1 := by
  have h : (reflectW : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).toLinearMap =
      (toR4.toLinearEquiv : (ℂ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
        (LinearMap.id.prodMap Complex.conjAe.toLinearEquiv.toLinearMap) ∘ₗ
          (toR4.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ) := rfl
  rw [h, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjAe, one_mul]

/-- Reflecting the discs of the tube reflects the collar. -/
theorem tubeCollar_conjOn (x : EuclideanSpace ℝ (Fin 4)) :
    tubeCollar (T.conjOn fun _ => true) i x = tubeCollar T i (reflectW x) := by
  have hc : ringCoord (reflectW x) =
      ((ringCoord x).1, (ringCoord x).2.1, conj (ringCoord x).2.2) := by
    simp only [ringCoord, reflectW_apply, zPart_toR4, wPart_toR4, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
  have hh : toHandle (ringCoord (reflectW x)) =
      ((toHandle (ringCoord x)).1, conj (toHandle (ringCoord x)).2) := by
    rw [hc]
    simp only [toHandle, poleDist, Complex.norm_conj, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
  rw [tubeCollar, tubeCollar, hh]
  rfl

/-- **Up to a reflection of its discs every tube of a knot is a collar**: an orientation preserving
embedding of the part `r < 3/5` of the ring in the ball continues the tube from the lower half of
the boundary of the ring. -/
theorem exists_ringCollar :
    ∃ (c : Bool) (J : RingCollar), ∀ x, J x = tubeCollar (T.conjOn fun _ => c) i x := by
  -- a tube whose collar preserves the orientation is a collar
  have key : ∀ S : Knot.Tube L, (∀ x ∈ tubeDomain, 0 < (fderiv ℝ (tubeCollar S i) x).det) →
      ∃ J : RingCollar, ∀ x, J x = tubeCollar S i x := fun S hS => by
    obtain ⟨ho, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_tubeDomain
      (fun x hx => (contDiffAt_tubeCollar S i hx).1.contDiffWithinAt) (injOn_tubeCollar S i)
      fun x hx => (contDiffAt_tubeCollar S i hx).2
    have hsub := nearRing_subset_tubeDomain
    refine ⟨⟨tubeCollar S i, invFunOn (tubeCollar S i) tubeDomain,
      fun x hx => (tubeCollar_mem_closedBall_iff S i (hsub hx)).2 hx.1,
      fun x hx => (injOn_tubeCollar S i).leftInvOn_invFunOn (hsub hx),
      fun x hx => (contDiffAt_tubeCollar S i (hsub hx)).1,
      fun x hx => hinv.contDiffAt (ho.mem_nhds ⟨x, hsub hx, rfl⟩), fun x hx => hS x (hsub hx),
      fun x hx => ?_⟩, fun x => rfl⟩
    filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds ⟨x, hsub hx, rfl⟩), self_mem_nhdsWithin]
    rintro _ ⟨y, hy, rfl⟩ hyb
    exact ⟨y, ⟨(tubeCollar_mem_closedBall_iff S i hy).1 hyb, hy.2⟩, rfl⟩
  by_cases hpos : ∀ x ∈ tubeDomain, 0 < (fderiv ℝ (tubeCollar T i) x).det
  · obtain ⟨J, hJ⟩ := key T hpos
    exact ⟨false, J, hJ⟩
  -- otherwise the determinant is negative everywhere, and the reflected tube is a collar
  push Not at hpos
  obtain ⟨y, hy, hy0⟩ := hpos
  have hneg : ∀ x ∈ tubeDomain, (fderiv ℝ (tubeCollar T i) x).det < 0 := fun x hx => by
    by_contra hn
    have hc : ContinuousOn (fun x => (fderiv ℝ (tubeCollar T i) x).det) tubeDomain := fun x hx =>
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        ((contDiffAt_tubeCollar T i hx).1.continuousAt_fderiv (by simp))).continuousWithinAt
    obtain ⟨z, hz, hz0⟩ := isPreconnected_tubeDomain.intermediate_value hy hx hc
      ⟨hy0, not_lt.1 hn⟩
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.1 hz0
      (LinearMap.ker_eq_bot.2 (contDiffAt_tubeCollar T i hz).2.1)
  refine ⟨true, key _ fun x hx => ?_⟩
  have hx' : reflectW x ∈ tubeDomain := by
    rw [reflectW_apply]
    show 0 < ‖zPart _‖ ∧ ‖zPart _‖ < 3 / 5
    rw [zPart_toR4]
    exact hx
  have hf : fderiv ℝ (tubeCollar (T.conjOn fun _ => true) i) x =
      (fderiv ℝ (tubeCollar T i) (reflectW x)).comp
        (reflectW : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    rw [funext (tubeCollar_conjOn T i)]
    exact (((contDiffAt_tubeCollar T i hx').1.differentiableAt (by simp)).hasFDerivAt.comp x
      reflectW.hasFDerivAt).fderiv
  rw [hf]
  show 0 < LinearMap.det ((fderiv ℝ (tubeCollar T i) (reflectW x)).toLinearMap ∘ₗ
    (reflectW : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).toLinearMap)
  rw [LinearMap.det_comp, det_reflectW]
  have := hneg _ hx'
  change LinearMap.det _ < 0 at this
  linarith

end Kirby.DualHandles

end
