/-
Boosts of the ring, and squeezing a self-map until the dual handles can be glued.
-/
import Canon.Lemmas.Kirby.DualHandles.RingCoordMap

/-!
# Squeezing self-maps of the ring

In the coordinates `(u, a, b)` the ball `a² + ‖b‖² ≤ 1` is the ball model of the hyperbolic space;
its boosts along the axis of `a` fix the two circles `a = ±1` and push everything away from the
circle `a = -1` towards the upper one.  Conjugating a self-map of the ring whose values and
inverse values at the circle `a = -1` avoid that circle by a strong boost gives a map satisfying
`Kirby.DualHandles.RingMap.IsSpread`.

## Main definitions

* `Kirby.DualHandles.boost`.

## Main results

* `Kirby.DualHandles.exists_boostMap`, `Kirby.DualHandles.contDiffAt_ringConj_boost`.
* `Kirby.DualHandles.RingMap.exists_isSpread`.
-/

open Set Filter Function
open scoped Topology ContDiff

noncomputable section

namespace Kirby.DualHandles

/-- The denominator of a boost. -/
def boostDenom (l : ℝ) (c : ℂ × ℝ × ℂ) : ℝ :=
  1 + 2 * l * c.2.1 + l ^ 2 * (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2)

/-- The boost of parameter `l` of the coordinates along the axis of the height. -/
def boost (l : ℝ) (c : ℂ × ℝ × ℂ) : ℂ × ℝ × ℂ :=
  (c.1, ((1 + l ^ 2) * c.2.1 + l * (1 + (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2))) / boostDenom l c,
    ((1 - l ^ 2) / boostDenom l c) • c.2.2)

/-- The boost of parameter zero is the identity. -/
theorem boost_zero (c : ℂ × ℝ × ℂ) : boost 0 c = c := by simp [boost, boostDenom]

/-- The denominator is at least `(1 + l a)²`. -/
theorem sq_le_boostDenom (l : ℝ) (c : ℂ × ℝ × ℂ) : (1 + l * c.2.1) ^ 2 ≤ boostDenom l c := by
  unfold boostDenom
  nlinarith [mul_nonneg (sq_nonneg l) (sq_nonneg ‖c.2.2‖)]

/-- For a parameter of absolute value below one the denominator is positive on the ring. -/
theorem boostDenom_pos {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) :
    0 < boostDenom l c := by
  obtain ⟨ha1, ha2⟩ := height_mem_of_mem_coordRing hc
  refine lt_of_lt_of_le (pow_pos ?_ 2) (sq_le_boostDenom l c)
  rcases le_total 0 l with h | h <;> nlinarith [hl.1, hl.2]

/-- The boosts are smooth in the parameter and the point. -/
theorem contDiffAt_boost {l : ℝ} {c : ℂ × ℝ × ℂ} (h : boostDenom l c ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ × ℂ => boost p.1 p.2) (l, c) := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ × ℂ => p.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ × ℂ => p.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ × ℂ => p.1 := contDiff_fst
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ × ℂ => p.2.2.1 ^ 2 + ‖p.2.2.2‖ ^ 2 :=
    (ha.pow 2).add (hb.norm_sq ℝ)
  have hD : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ × ℂ => boostDenom p.1 p.2) (l, c) :=
    ((contDiff_const.add ((contDiff_const.mul hl).mul ha)).add ((hl.pow 2).mul hq)).contDiffAt
  exact (contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
    (((((contDiff_const.add (hl.pow 2)).mul ha).add
      (hl.mul (contDiff_const.add hq))).contDiffAt.div hD h).prodMk
    (((contDiff_const.sub (hl.pow 2)).contDiffAt.div hD h).smul hb.contDiffAt))

/-- The square norm of the last two coordinates after a boost. -/
theorem boost_sq_add {l : ℝ} {c : ℂ × ℝ × ℂ} (h : boostDenom l c ≠ 0) :
    (boost l c).2.1 ^ 2 + ‖(boost l c).2.2‖ ^ 2 =
      1 - (1 - l ^ 2) * (1 - (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2)) / boostDenom l c := by
  simp only [boost, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  unfold boostDenom
  ring

/-- A boost keeps the ring. -/
theorem mapsTo_boost {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) : MapsTo (boost l) coordRing coordRing := by
  intro c hc
  have hD := boostDenom_pos hl hc
  refine ⟨hc.1, ?_⟩
  rw [boost_sq_add hD.ne']
  have : 0 ≤ (1 - l ^ 2) * (1 - (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2)) / boostDenom l c :=
    div_nonneg (mul_nonneg (by nlinarith [hl.1, hl.2]) (by linarith [hc.2])) hD.le
  linarith

/-- The opposite parameter gives the inverse boost. -/
theorem boost_neg_boost {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) :
    boost (-l) (boost l c) = c := by
  have hD := boostDenom_pos hl hc
  have hl2 : (1 : ℝ) - l ^ 2 ≠ 0 := by nlinarith [hl.1, hl.2]
  have hD' : boostDenom (-l) (boost l c) = (1 - l ^ 2) ^ 2 / boostDenom l c := by
    rw [boostDenom, boost_sq_add hD.ne', boost]
    dsimp only
    field_simp
    unfold boostDenom
    ring
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show ((1 + (-l) ^ 2) * (boost l c).2.1 + -l * (1 + ((boost l c).2.1 ^ 2 +
      ‖(boost l c).2.2‖ ^ 2))) / boostDenom (-l) (boost l c) = c.2.1
    rw [hD', boost_sq_add hD.ne', boost]
    dsimp only
    field_simp
    unfold boostDenom
    ring
  · show ((1 - (-l) ^ 2) / boostDenom (-l) (boost l c)) • ((1 - l ^ 2) / boostDenom l c) • c.2.2 =
      c.2.2
    rw [hD', smul_smul, neg_sq]
    have : (1 - l ^ 2) / ((1 - l ^ 2) ^ 2 / boostDenom l c) * ((1 - l ^ 2) / boostDenom l c) = 1 :=
      by field_simp
    rw [this, one_smul]

/-- The circle `a = -1` is fixed by every boost. -/
theorem boost_of_height_eq_neg_one {l : ℝ} (hl : l ≠ 1) {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing)
    (ha : c.2.1 = -1) : boost l c = c := by
  have hb : c.2.2 = 0 := norm_eq_zero.1 (by nlinarith [hc.2, norm_nonneg c.2.2])
  have hD : boostDenom l c = (1 - l) ^ 2 := by simp [boostDenom, ha, hb]; ring
  refine Prod.ext rfl (Prod.ext ?_ (by simp [boost, hb]))
  have : (1 : ℝ) - l ≠ 0 := sub_ne_zero.2 hl.symm
  simp only [boost, hD, ha, hb, norm_zero]
  field_simp
  ring

/-- A boost towards the upper half does not lower a point of the upper half below it. -/
theorem height_boost_pos {l : ℝ} (hl : l ∈ Ico (0 : ℝ) 1) {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing)
    (ha : 0 < c.2.1) : 0 < (boost l c).2.1 := by
  have hD := boostDenom_pos ⟨by linarith [hl.1], hl.2⟩ hc
  have := hl.1
  exact div_pos (by positivity) hD

/-- A strong boost sends what avoids the lower circle near the upper one. -/
theorem one_sub_height_boost_le {l δ : ℝ} (hl : l ∈ Ico (0 : ℝ) 1) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) (ha : δ - 1 ≤ c.2.1) :
    1 - (boost l c).2.1 ≤ 2 * (1 - l) / δ ^ 2 := by
  obtain ⟨ha1, ha2⟩ := height_mem_of_mem_coordRing hc
  have hD := boostDenom_pos ⟨by linarith [hl.1], hl.2⟩ hc
  have hδD : δ ^ 2 ≤ boostDenom l c := by
    refine le_trans (pow_le_pow_left₀ hδ.1.le ?_ 2) (sq_le_boostDenom l c)
    rcases le_total 0 c.2.1 with h | h <;> nlinarith [hl.1, hl.2, hδ.2]
  have heq : 1 - (boost l c).2.1 = (1 - l) *
      (1 - (1 - l) * c.2.1 - l * (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2)) / boostDenom l c := by
    simp only [boost]
    field_simp
    unfold boostDenom
    ring
  rw [heq]
  refine div_le_div₀ (by linarith [hl.2]) ?_ (pow_pos hδ.1 2) hδD
  have hnum : 1 - (1 - l) * c.2.1 - l * (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2) ≤ 2 := by
    nlinarith [hl.1, hl.2, mul_nonneg hl.1 (add_nonneg (sq_nonneg c.2.1) (sq_nonneg ‖c.2.2‖))]
  linarith [mul_le_mul_of_nonneg_left hnum (sub_nonneg.2 hl.2.le)]

/-- A strong inverse boost sends what avoids the upper circle near the lower one. -/
theorem one_add_height_boost_neg_le {l : ℝ} (hl : l ∈ Ico (0 : ℝ) 1)
    {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) (ha : c.2.1 ≤ 1 / 7) :
    1 + (boost (-l) c).2.1 ≤ 3 * (1 - l) := by
  obtain ⟨ha1, ha2⟩ := height_mem_of_mem_coordRing hc
  have hD := boostDenom_pos (l := -l) ⟨by linarith [hl.2], by linarith [hl.1]⟩ hc
  have hlow : 36 / 49 ≤ boostDenom (-l) c := by
    refine le_trans ?_ (sq_le_boostDenom (-l) c)
    have h67 : 6 / 7 ≤ 1 + -l * c.2.1 := by nlinarith [hl.1, hl.2]
    nlinarith
  have heq : 1 + (boost (-l) c).2.1 = (1 - l) *
      (1 + (1 - l) * c.2.1 - l * (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2)) / boostDenom (-l) c := by
    simp only [boost]
    field_simp
    unfold boostDenom
    ring
  rw [heq, div_le_iff₀ hD]
  have hnum : 1 + (1 - l) * c.2.1 - l * (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2) ≤ 2 := by
    nlinarith [hl.1, hl.2, mul_nonneg hl.1 (add_nonneg (sq_nonneg c.2.1) (sq_nonneg ‖c.2.2‖))]
  linarith [mul_le_mul_of_nonneg_left hnum (sub_nonneg.2 hl.2.le),
    mul_le_mul_of_nonneg_left hlow (sub_nonneg.2 hl.2.le), hl.2]

/-- The boosts of the ring are smooth in the parameter and the point. -/
theorem contDiffAt_ringConj_boost {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ solidRing) :
    ContDiffAt ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ringConj (boost p.1) p.2) (l, x) := by
  have hc := ringCoord_mem_coordRing hx
  refine (contDiffAt_ringPoint
    (height_mem_Ioo_of_mem_coordRing (mapsTo_boost hl hc))).comp (l, x)
    (f := fun p : ℝ × EuclideanSpace ℝ (Fin 4) => boost p.1 (ringCoord p.2)) ?_
  exact (contDiffAt_boost (boostDenom_pos hl hc).ne').comp (l, x)
    (f := fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, ringCoord p.2))
    (contDiffAt_fst.prodMk ((contDiffAt_ringCoord (zPart_ne_zero hx)).comp (l, x) contDiffAt_snd))

/-- A boost is a self-map of the ring. -/
theorem exists_boostMap {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) : ∃ B : RingMap,
    B.toFun = ringConj (boost l) ∧ B.invFun = ringConj (boost (-l)) := by
  have hneg : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 → -t ∈ Ioo (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsm : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 →
      ∀ c ∈ coordRing, ContDiffAt ℝ ∞ (boost t) c := fun ht c hc =>
    (contDiffAt_boost (boostDenom_pos ht hc).ne').comp c (f := fun c => (_, c))
      (contDiffAt_const.prodMk contDiffAt_id)
  have hc₀ : ((1, 0, 0) : ℂ × ℝ × ℂ) ∈ coordRing := by simp [coordRing]
  have hx₀ := ringPoint_mem_ring hc₀
  set x₀ := ringPoint ((1, 0, 0) : ℂ × ℝ × ℂ)
  set d : ℝ → ℝ := fun t => (fderiv ℝ (ringConj (boost t)) x₀).det
  have hd : ∀ t ∈ Ioo (-1 : ℝ) 1, d t ≠ 0 := fun t ht h0 => by
    have h := det_mul_det_eq_one (fun _ => contDiffAt_ringConj_of_mem (mapsTo_boost ht) (hsm ht))
      (fun _ => contDiffAt_ringConj_of_mem (mapsTo_boost (hneg ht)) (hsm (hneg ht)))
      (mapsTo_ringConj (mapsTo_boost ht))
      (fun _ => ringConj_ringConj (mapsTo_boost ht) fun _ => boost_neg_boost ht) hx₀
    rw [show (fderiv ℝ (ringConj (boost t)) x₀).det = 0 from h0, mul_zero] at h
    exact zero_ne_one h
  have hcont : ContinuousOn d (Ioo (-1 : ℝ) 1) := fun t ht => by
    refine (ContinuousLinearMap.continuous_det.continuousAt.comp ?_).continuousWithinAt
    set F : ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun p => ringConj (boost p.1) p.2
    have hev : ∀ᶠ s in 𝓝 t, fderiv ℝ (ringConj (boost s)) x₀ =
        (fderiv ℝ F (s, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 4))) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (((contDiffAt_ringConj_boost hs hx₀).differentiableAt (by simp)).hasFDerivAt.comp x₀
        (hasFDerivAt_prodMk_right s x₀)).fderiv
    refine (ContinuousAt.clm_comp ?_ continuousAt_const).congr_of_eventuallyEq hev
    exact ((contDiffAt_ringConj_boost ht hx₀).continuousAt_fderiv (by simp)).comp
      (f := fun s => (s, x₀)) (continuousAt_id.prodMk continuousAt_const)
  have hd0 : d 0 = 1 := by
    have h : ringConj (boost 0) =ᶠ[𝓝 x₀] id :=
      ringConj_eventuallyEq_id (zPart_ne_zero hx₀) (Eventually.of_forall boost_zero)
    simp only [d, h.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  refine exists_ringMap_ringConj (mapsTo_boost hl) (mapsTo_boost (hneg hl))
    (fun _ => boost_neg_boost hl) (fun c hc => ?_) (hsm hl) (hsm (hneg hl)) hx₀ ?_
  · simpa using boost_neg_boost (hneg hl) hc
  · by_contra hn
    obtain ⟨t, ht, ht0⟩ := isPreconnected_Ioo.intermediate_value hl
      (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num) hcont ⟨not_lt.1 hn, hd0 ▸ zero_le_one⟩
    exact hd t ht ht0

/-- The radius is at most `11/20` only up to the height `1/7`. -/
theorem height_le_of_le {r : ℝ} (h0 : 0 < r) (h : r ≤ 11 / 20) : height r ≤ 1 / 7 := by
  rw [height, div_le_iff₀ (by linarith)]
  linarith

/-- The radius is above `3/5` from the height `3/11` on. -/
theorem lt_of_lt_height {r : ℝ} (h0 : 0 < r) (h : 3 / 11 < height r) : 3 / 5 < r := by
  rw [height, lt_div_iff₀ (by linarith)] at h
  linarith

namespace RingMap

/-- If a self-map of the ring and its inverse carry the circle `a = -1` off itself, then its
conjugate by a strong boost is spreading. -/
theorem exists_isSpread (Φ : RingMap)
    (h : ∀ x ∈ solidRing, (ringCoord x).2.1 = -1 →
      (ringCoord (Φ x)).2.1 ≠ -1 ∧ (ringCoord (Φ.invFun x)).2.1 ≠ -1) :
    ∃ l ∈ Ico (0 : ℝ) 1, ∃ Φ' : RingMap, Φ'.IsSpread ∧
      Φ'.toFun = ringConj (boost l) ∘ Φ.toFun ∘ ringConj (boost (-l)) ∧
      Φ'.invFun = ringConj (boost l) ∘ Φ.invFun ∘ ringConj (boost (-l)) := by
  set a : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => (ringCoord x).2.1
  have hac : ∀ x ∈ solidRing, ContinuousAt a x := fun x hx =>
    (continuous_fst.comp continuous_snd).continuousAt.comp
      (contDiffAt_ringCoord (zPart_ne_zero hx)).continuousAt
  have hab : ∀ x ∈ solidRing, a x ∈ Icc (-1 : ℝ) 1 := fun x hx =>
    height_mem_of_mem_coordRing (ringCoord_mem_coordRing hx)
  set G : EuclideanSpace ℝ (Fin 4) → ℝ := fun x =>
    (1 + a x) + (1 + a (Φ x)) * (1 + a (Φ.invFun x))
  have hGc : ContinuousOn G solidRing := fun x hx =>
    ((continuousAt_const.add (hac x hx)).add
      ((continuousAt_const.add ((hac _ (Φ.mapsTo hx)).comp (Φ.smooth x hx).continuousAt)).mul
        (continuousAt_const.add ((hac _ (Φ.mapsTo_inv hx)).comp
          (Φ.smooth_inv x hx).continuousAt)))).continuousWithinAt
  have hGpos : ∀ x ∈ solidRing, 0 < G x := fun x hx => by
    have h1 := (hab x hx).1
    have h2 := (hab _ (Φ.mapsTo hx)).1
    have h3 := (hab _ (Φ.mapsTo_inv hx)).1
    rcases h1.lt_or_eq with hlt | heq
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    · obtain ⟨h4, h5⟩ := h x hx heq.symm
      exact add_pos_of_nonneg_of_pos (by linarith)
        (mul_pos (by linarith [lt_of_le_of_ne h2 (Ne.symm h4)])
          (by linarith [lt_of_le_of_ne h3 (Ne.symm h5)]))
  have hne : solidRing.Nonempty :=
    ⟨_, ringPoint_mem_ring (show ((1, 0, 0) : ℂ × ℝ × ℂ) ∈ coordRing by simp [coordRing])⟩
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_ring.exists_isMinOn hne hGc
  set ε := G x₁
  have hε : 0 < ε := hGpos x₁ hx₁
  set δ := min 1 (ε / 4)
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by linarith), min_le_left _ _⟩
  have hkey : ∀ x ∈ solidRing, 1 + a x < ε / 2 →
      δ - 1 ≤ a (Φ x) ∧ δ - 1 ≤ a (Φ.invFun x) := fun x hx hlt => by
    have hG : ε ≤ G x := hmin hx
    obtain ⟨h2, h2'⟩ := hab _ (Φ.mapsTo hx)
    obtain ⟨h3, h3'⟩ := hab _ (Φ.mapsTo_inv hx)
    have hδ4 : δ ≤ ε / 4 := min_le_right _ _
    have hp : ε / 2 < (1 + a (Φ x)) * (1 + a (Φ.invFun x)) := by
      simp only [G] at hG
      linarith
    constructor <;> nlinarith
  set t := min (1 / 2) (min (ε / 10) (δ ^ 2 / 6))
  have ht : 0 < t := lt_min one_half_pos (lt_min (by linarith) (by nlinarith [hδ.1]))
  have htε : 3 * t < ε / 2 := by
    linarith [(min_le_right (1 / 2) _).trans (min_le_left (ε / 10) (δ ^ 2 / 6))]
  have htδ : 2 * t / δ ^ 2 ≤ 1 / 3 := by
    rw [div_le_iff₀ (pow_pos hδ.1 2)]
    linarith [(min_le_right (1 / 2) _).trans (min_le_right (ε / 10) (δ ^ 2 / 6))]
  have hl : 1 - t ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left (1 / 2) (min (ε / 10) (δ ^ 2 / 6))], by linarith⟩
  have hl' : 1 - t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hl.1], hl.2⟩
  obtain ⟨B, hB, hB'⟩ := exists_boostMap hl'
  refine ⟨1 - t, hl, B.symm.trans (Φ.trans B), fun x hx hr => ?_, ?_, ?_⟩
  rotate_left
  · rw [← hB, ← hB']; rfl
  · rw [← hB, ← hB']; rfl
  have hz := norm_zPart_pos (zPart_ne_zero hx)
  have hc := ringCoord_mem_coordRing hx
  have hm : MapsTo (boost (-(1 - t))) coordRing coordRing :=
    mapsTo_boost ⟨by linarith [hl'.2], by linarith [hl'.1]⟩
  have hy : ringConj (boost (-(1 - t))) x ∈ solidRing := mapsTo_ringConj hm hx
  have hlow : 1 + a (ringConj (boost (-(1 - t))) x) < ε / 2 := by
    simp only [a, ringCoord_ringConj hm hx]
    linarith [one_add_height_boost_neg_le hl hc (height_le_of_le hz hr)]
  have hhigh : ∀ z ∈ solidRing, δ - 1 ≤ a z →
      3 / 5 < ‖zPart (ringConj (boost (1 - t)) z)‖ := fun z hz' haz => by
    have hz1 := mapsTo_ringConj (mapsTo_boost hl') hz'
    refine lt_of_lt_height (norm_zPart_pos (zPart_ne_zero hz1)) ?_
    have h1 := one_sub_height_boost_le hl hδ (ringCoord_mem_coordRing hz') haz
    rw [sub_sub_cancel, ← ringCoord_ringConj (mapsTo_boost hl') hz'] at h1
    show 3 / 11 < (ringCoord (ringConj (boost (1 - t)) z)).2.1
    linarith
  obtain ⟨h1, h2⟩ := hkey _ hy hlow
  constructor
  · show 3 / 5 < ‖zPart (B.toFun (Φ.toFun (B.invFun x)))‖
    rw [hB, hB']
    exact hhigh _ (Φ.mapsTo hy) h1
  · show 3 / 5 < ‖zPart (B.toFun (Φ.invFun (B.invFun x)))‖
    rw [hB, hB']
    exact hhigh _ (Φ.mapsTo_inv hy) h2

end RingMap

end Kirby.DualHandles
