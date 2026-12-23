/-
The value of a twisted path transport on the third parallel at a node of a graph clasper.
-/
import Canon.Lemmas.Clasper.ParallelArcs
import Canon.Lemmas.FurtherTheory.HomologyCylinders.ClasperTransport

/-!
# The commutator at a node

The parallel of a core at a node crosses the risen disc of the next core and the fallen disc of the
previous core in turn.  So a path transport which takes up the element `a` at the first disc and `b`
at the second has the value of a commutator of `a` and `b` on this parallel.

## Main results

* `Clasper.exists_lift_next`, `Clasper.exists_lift_prev`: the winding functions of the two discs
  along the parallel.
* `Clasper.IsAtlas.toFun_third_parallel`: the value on the parallel.
* `Clasper.IsAtlas.exists_transport_node`: the transport in the complement of a clasper with one
  node.
-/

open Set Filter Metric Topology FundamentalGroup StatementNotions.NullType
open scoped Manifold ContDiff IsMulCommutative Real commutatorElement

noncomputable section

namespace Clasper

/-- A lift of the collapse to the line, with the value `b` on the right half plane. -/
def wedgeLift (b : ℤ) (u : ℂ) : ℝ :=
  if u.re < 0 then max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2)) else b

/-- It is a lift. -/
theorem exp_wedgeLift (b : ℤ) (u : ℂ) :
    wedgeCollapse u = Circle.exp (2 * π * wedgeLift b u) := by
  unfold wedgeCollapse wedgeLift
  split_ifs
  · rfl
  · rw [mul_comm, Circle.exp_int_mul_two_pi]

/-- On the right half plane the lift has the value `b`. -/
theorem wedgeLift_of_re_nonneg {b : ℤ} {u : ℂ} (h : 0 ≤ u.re) : wedgeLift b u = b :=
  if_neg (not_lt.2 h)

/-- Above the wedge the lift has the value `1`. -/
theorem wedgeLift_eq_one {b : ℤ} {u : ℂ} (h : u.re < 0) (h' : min 1 (-u.re) / 8 ≤ u.im) :
    wedgeLift b u = 1 := by
  have hm : 0 < min 1 (-u.re) := lt_min one_pos (by linarith)
  have h1 : 1 ≤ u.im / (min 1 (-u.re) / 8) := (one_le_div (by positivity)).2 h'
  rw [wedgeLift, if_pos h, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Below the wedge the lift has the value `0`. -/
theorem wedgeLift_eq_zero {b : ℤ} {u : ℂ} (h : u.re < 0) (h' : u.im ≤ -(min 1 (-u.re) / 8)) :
    wedgeLift b u = 0 := by
  have hm : 0 < min 1 (-u.re) := lt_min one_pos (by linarith)
  have h1 : u.im / (min 1 (-u.re) / 8) ≤ -1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  rw [wedgeLift, if_pos h, max_eq_left ((min_le_right _ _).trans (by linarith))]

/-- The lift is continuous where the points of the imaginary axis lie above the origin, if `b` is
`1`, or below it, if `b` is `0`. -/
theorem continuousAt_wedgeLift {b : ℤ} {u : ℂ}
    (h : u.re = 0 → b = 1 ∧ 0 < u.im ∨ b = 0 ∧ u.im < 0) : ContinuousAt (wedgeLift b) u := by
  have hre := Complex.continuous_re.continuousAt (x := u)
  have him := Complex.continuous_im.continuousAt (x := u)
  rcases lt_trichotomy u.re 0 with h0 | h0 | h0
  · have hc : ContinuousAt
        (fun u : ℂ => max 0 (min 1 ((u.im / (min 1 (-u.re) / 8) + 1) / 2))) u := by
      have hm : min 1 (-u.re) / 8 ≠ 0 := by
        have : 0 < min 1 (-u.re) := lt_min one_pos (by linarith)
        positivity
      fun_prop (disch := assumption)
    refine hc.congr ?_
    filter_upwards [hre.eventually_lt_const h0] with z hz
    rw [wedgeLift, if_pos hz]
  · have hsmall : ∀ᶠ z : ℂ in 𝓝 u, -z.re < |u.im| := by
      have hpos : 0 < |u.im| := by
        rcases h h0 with ⟨-, h⟩ | ⟨-, h⟩
        exacts [abs_pos.2 h.ne', abs_pos.2 h.ne]
      exact (hre.neg).eventually_lt_const (by simpa [h0] using hpos)
    have hbig : ∀ᶠ z : ℂ in 𝓝 u, |u.im| / 2 < |z.im| := by
      have hpos : 0 < |u.im| := by
        rcases h h0 with ⟨-, h⟩ | ⟨-, h⟩
        exacts [abs_pos.2 h.ne', abs_pos.2 h.ne]
      exact him.abs.eventually_const_lt (by linarith)
    refine ContinuousAt.congr (f := fun _ => (b : ℝ)) continuousAt_const ?_
    rcases h h0 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · filter_upwards [hsmall, hbig, him.eventually_const_lt h1] with z hz hz' hz1
      rcases le_or_gt 0 z.re with h2 | h2
      · exact (wedgeLift_of_re_nonneg h2).symm
      · rw [abs_of_pos hz1] at hz'
        rw [wedgeLift_eq_one h2 (by linarith [min_le_right 1 (-z.re)]), Int.cast_one]
    · filter_upwards [hsmall, hbig, him.eventually_lt_const h1] with z hz hz' hz1
      rcases le_or_gt 0 z.re with h2 | h2
      · exact (wedgeLift_of_re_nonneg h2).symm
      · rw [abs_of_neg hz1] at hz'
        rw [wedgeLift_eq_zero h2 (by linarith [min_le_right 1 (-z.re)]), Int.cast_zero]
  · refine ContinuousAt.congr (f := fun _ => (b : ℝ)) continuousAt_const ?_
    filter_upwards [hre.eventually_const_lt h0] with z hz
    exact (wedgeLift_of_re_nonneg hz.le).symm

/-- The bounds on a level from its coordinates. -/
theorem level_bounds {z : ℂ} (hz : z.re * z.re + z.im * z.im ≤ 9 / 4) :
    ‖z‖ - 2 ≤ -(1 / 2) ∧ |(z ^ 3).im| ≤ 27 / 8 := by
  have h1 : ‖z‖ ≤ 3 / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  refine ⟨by linarith, (Complex.abs_im_le_norm _).trans ?_⟩
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg z) h1 3).trans (by norm_num)

/-- On the third arc the parallel lies deep inside the next circle and not high above it. -/
theorem levelNext_bounds {t : ℝ} (hc : Real.cos t ≤ -(1 / 2)) (hs : 0 ≤ Real.sin t) :
    (wallLevel (1, false) (stdTube (t, 1))).re ≤ -(1 / 2) ∧
      (wallLevel (1, false) (stdTube (t, 1))).im ≤ 1 / 8 := by
  obtain ⟨z, hx, hy, hre, him⟩ := levelNext_eq t
  have h1 := cos_mul_self_add_sin_mul_self t
  have hr : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr1 : 1732 / 1000 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hS : Real.sin t * Real.sin t ≤ 3 / 4 := by nlinarith
  obtain ⟨h2, h3⟩ := level_bounds (z := z) (by
    rw [hx, hy]
    rcases le_or_gt (Real.cos t) (-(87 / 100)) with h | h
    · nlinarith [mul_nonneg hs (Real.sqrt_nonneg 3)]
    · have h2 : 49 / 100 ≤ Real.sin t := by nlinarith
      nlinarith)
  rw [hre, him]
  have h4 := mul_nonneg hs (by linarith : (0 : ℝ) ≤ 3 - 4 * (Real.sin t * Real.sin t))
  exact ⟨h2, by linarith [(abs_le.1 h3).2]⟩

/-- On the fourth arc the parallel lies deep inside the previous circle and not far below it. -/
theorem levelPrev_bounds {t : ℝ} (hc : Real.cos t ≤ -(1 / 2)) (hs : Real.sin t ≤ 0) :
    (wallLevel (2, false) (stdTube (t, 1))).re ≤ -(1 / 2) ∧
      -(1 / 8) ≤ (wallLevel (2, false) (stdTube (t, 1))).im := by
  obtain ⟨z, hx, hy, hre, him⟩ := levelPrev_eq t
  have h1 := cos_mul_self_add_sin_mul_self t
  have hr : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr1 : 1732 / 1000 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hS : Real.sin t * Real.sin t ≤ 3 / 4 := by nlinarith
  obtain ⟨h2, h3⟩ := level_bounds (z := z) (by
    rw [hx, hy]
    rcases le_or_gt (Real.cos t) (-(87 / 100)) with h | h
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hs (Real.sqrt_nonneg 3)]
    · have h2 : Real.sin t ≤ -(49 / 100) := by nlinarith
      nlinarith)
  rw [hre, him]
  have h4 := mul_nonpos_of_nonpos_of_nonneg hs
    (by linarith : (0 : ℝ) ≤ 3 - 4 * (Real.sin t * Real.sin t))
  exact ⟨h2, by linarith [(abs_le.1 h3).1]⟩

/-- The parallel of the core of a slot meets the risen disc of the next slot on two arcs only. -/
theorem parallel_notMem_discZone_one {t : ℝ} (h : 0 ≤ Real.sin t ∧ Real.cos t ≤ -(1 / 2) ∨
    Real.sin t ≤ 0 ∧ -(1 / 2) ≤ Real.cos t) :
    slotRot 2 (stdTube (t, 1)) ∉ discZone 1 := fun hm => by
  rcases h with ⟨hs, hc⟩ | h
  · obtain ⟨h1, h2⟩ := levelNext_bounds hc hs
    change ‖(slotRot 2 (stdTube (t, 1))).2 - 1‖ - 2 ≤ _ at h1
    linarith [discGap_ge (d := 2 - ‖(slotRot 2 (stdTube (t, 1))).2 - 1‖) (by linarith),
      (le_of_mem_discZone_one hm).trans h2]
  · exact not_le.2 (re_levelNext_pos (Or.inl h)) (sub_nonpos.2 hm.1)

/-- The parallel of the core of a slot meets the fallen disc of the previous slot on two arcs
only. -/
theorem parallel_notMem_discZone_neg_one {t : ℝ} (h : 0 ≤ Real.sin t ∧ -(1 / 2) ≤ Real.cos t ∨
    Real.sin t ≤ 0 ∧ Real.cos t ≤ -(1 / 2)) :
    slotRot 1 (stdTube (t, 1)) ∉ discZone (-1) := fun hm => by
  rcases h with h | ⟨hs, hc⟩
  · exact not_le.2 (re_levelPrev_pos (Or.inl h)) (sub_nonpos.2 hm.1)
  · obtain ⟨h1, h2⟩ := levelPrev_bounds hc hs
    change ‖(slotRot 1 (stdTube (t, 1))).2 - 1‖ - 2 ≤ _ at h1
    have h3 := le_of_mem_discZone_neg_one hm
    linarith [discGap_ge (d := 2 - ‖(slotRot 1 (stdTube (t, 1))).2 - 1‖) (by linarith),
      h2.trans h3]

/-- The shifted level depends continuously on the level. -/
theorem continuous_shiftLevel (s : ℝ) : Continuous (shiftLevel s) := by
  have e : shiftLevel s = fun u : ℂ =>
      u - ((s * min (1 / 2) (max 0 (-u.re)) : ℝ) : ℂ) * Complex.I := by
    funext u
    exact Complex.ext (by simp [shiftLevel]) (by simp [shiftLevel])
  rw [e]
  fun_prop

/-- The imaginary part of the shifted level. -/
theorem shiftLevel_im (s : ℝ) (u : ℂ) :
    (shiftLevel s u).im = u.im - s * min (1 / 2) (max 0 (-u.re)) := rfl

/-- **The parallel and the risen disc of the next slot**: a lift of the winding function along the
parallel, which leaves the value `1` and comes back to it. -/
theorem exists_lift_next : ∃ c : ℝ → ℝ, Continuous c ∧
    (∀ t, shiftedWinding 1 (slotRot 2 (stdTube (t, 1))) = Circle.exp (2 * π * c t)) ∧
    (∀ t, Real.sin t ≤ 0 → -(1 / 2) ≤ Real.cos t → c t = 1) ∧
    ∀ t, 0 ≤ Real.sin t → Real.cos t ≤ -(1 / 2) → c t = 0 := by
  let u : ℝ → ℂ := fun t => wallLevel (1, false) (stdTube (t, 1))
  have hu : Continuous u := (continuous_wallLevel _).comp
    (contDiff_stdTube.continuous.comp (by fun_prop))
  refine ⟨fun t => wedgeLift 1 (shiftLevel 1 (u t)), continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t => shiftLevel 1 (u t)) (continuousAt_wedgeLift fun h0 =>
      Or.inl ⟨rfl, ?_⟩) ((continuous_shiftLevel 1).comp hu).continuousAt,
    fun t => exp_wedgeLift _ _, fun t hs hc => ?_, fun t hs hc => ?_⟩
  · replace h0 : (u t).re = 0 := h0
    rw [shiftLevel_im, h0, neg_zero, max_self, min_eq_right (by norm_num), mul_zero, sub_zero]
    refine im_levelNext_pos ?_ h0
    rcases le_total 0 (Real.sin t) with hs | hs
    · refine Or.inl ⟨abs_le.2 ⟨?_, ?_⟩, hs⟩
      · by_contra! hc
        linarith [(levelNext_bounds hc.le hs).1]
      · by_contra! hc
        exact (re_levelNext_pos (Or.inr hc.le)).ne' h0
    · refine Or.inr ⟨?_, hs⟩
      by_contra! hc
      exact (re_levelNext_pos (Or.inl ⟨hs, hc.le⟩)).ne' h0
  · exact (wedgeLift_of_re_nonneg (u := shiftLevel 1 (u t))
      (re_levelNext_pos (Or.inl ⟨hs, hc⟩)).le).trans Int.cast_one
  · obtain ⟨h1, h2⟩ := levelNext_bounds hc hs
    refine wedgeLift_eq_zero (by linarith [show (shiftLevel 1 (u t)).re = (u t).re from rfl]) ?_
    have h3 : (shiftLevel 1 (u t)).re = (u t).re := rfl
    have h4 := discGap_ge (d := -(u t).re) (by linarith)
    unfold discGap at h4
    rw [max_eq_right (by linarith : 0 ≤ -(u t).re)] at h4
    rw [shiftLevel_im, h3, max_eq_right (by linarith : 0 ≤ -(u t).re)]
    linarith

/-- **The parallel and the fallen disc of the previous slot.** -/
theorem exists_lift_prev : ∃ c : ℝ → ℝ, Continuous c ∧
    (∀ t, shiftedWinding (-1) (slotRot 1 (stdTube (t, 1))) = Circle.exp (2 * π * c t)) ∧
    (∀ t, 0 ≤ Real.sin t → -(1 / 2) ≤ Real.cos t → c t = 0) ∧
    ∀ t, Real.sin t ≤ 0 → Real.cos t ≤ -(1 / 2) → c t = 1 := by
  let u : ℝ → ℂ := fun t => wallLevel (2, false) (stdTube (t, 1))
  have hu : Continuous u := (continuous_wallLevel _).comp
    (contDiff_stdTube.continuous.comp (by fun_prop))
  refine ⟨fun t => wedgeLift 0 (shiftLevel (-1) (u t)), continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t => shiftLevel (-1) (u t)) (continuousAt_wedgeLift fun h0 =>
      Or.inr ⟨rfl, ?_⟩) ((continuous_shiftLevel (-1)).comp hu).continuousAt,
    fun t => exp_wedgeLift _ _, fun t hs hc => ?_, fun t hs hc => ?_⟩
  · replace h0 : (u t).re = 0 := h0
    rw [shiftLevel_im, h0, neg_zero, max_self, min_eq_right (by norm_num), mul_zero, sub_zero]
    refine im_levelPrev_neg ?_ h0
    rcases le_total 0 (Real.sin t) with hs | hs
    · refine Or.inr ⟨?_, hs⟩
      by_contra! hc
      exact (re_levelPrev_pos (Or.inl ⟨hs, hc.le⟩)).ne' h0
    · refine Or.inl ⟨abs_le.2 ⟨?_, ?_⟩, hs⟩
      · by_contra! hc
        linarith [(levelPrev_bounds hc.le hs).1]
      · by_contra! hc
        exact (re_levelPrev_pos (Or.inr hc.le)).ne' h0
  · exact (wedgeLift_of_re_nonneg (u := shiftLevel (-1) (u t))
      (re_levelPrev_pos (Or.inl ⟨hs, hc⟩)).le).trans Int.cast_zero
  · obtain ⟨h1, h2⟩ := levelPrev_bounds hc hs
    have h3 : (shiftLevel (-1) (u t)).re = (u t).re := rfl
    have h4 := discGap_ge (d := -(u t).re) (by linarith)
    unfold discGap at h4
    rw [max_eq_right (by linarith : 0 ≤ -(u t).re)] at h4
    refine wedgeLift_eq_one (by linarith) ?_
    rw [shiftLevel_im, h3, max_eq_right (by linarith : 0 ≤ -(u t).re)]
    linarith

variable {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
  {o : Manifold.Orientation (𝓡 3) W} {γ : Set W} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set W} {diskLeaf : Fin nd → Set W} {node : Fin nn → Set W}
  {edge : Fin ne → Set W} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → W}
  {M : Type} [TopologicalSpace M] {j : W → M} {H : Type*} [Group H]

omit [T2Space W] in
/-- The parallel at a slot with a leaf in the coordinates of another slot of the node. -/
theorem IsAtlas.parallel_eq_box (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) {v : Fin nn} {k k' : Fin 3} (hk : IsLeafSlot ends (v, k)) (t : ℝ)
    {p : windingBox} (e : boxChart j χ v k' p =
      j (χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 1))))) :
    (p : ℝ × ℂ) = slotRot (k - k') (stdTube (t, 1)) := by
  rcases h.tube_eq_box (Sum.inr (Sum.inr (v, k))) (by simp) p.2 (hj.injective e).symm with
    ⟨-, e⟩ | ⟨⟨hx, hx'⟩, -⟩
  · exact e
  · exact absurd (by rw [hk.eq_of_edge_eq hx']) hx

omit [T2Space W] in
/-- The winding function of a slot along the parallel at a slot with a leaf. -/
theorem IsAtlas.shiftedCircle_parallel (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) {v : Fin nn} {k : Fin 3} (k' : Fin 3) (hk : IsLeafSlot ends (v, k))
    {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    shiftedCircle j χ v k' s (j (χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 1))))) =
      shiftedWinding s (slotRot (k - k') (stdTube (t, 1))) := by
  by_cases h1 : j (χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 1)))) ∈ range (boxChart j χ v k')
  · obtain ⟨p, hp⟩ := h1
    rw [← hp, ← h.parallel_eq_box hj hk t hp]
    exact (h.isOpenEmbedding_boxChart hj v k').injective.extend_apply _ _ p
  · refine (Function.extend_apply' _ _ _ h1).trans (shiftedWinding_eq_one fun hm => h1 ?_).symm
    exact ⟨⟨_, discHull_subset_windingBox (discZone_subset_discHull hs hm)⟩, by
      rw [boxChart, slotRot_slotRot, add_sub_cancel]⟩

omit [T2Space W] in
/-- **The value on the third parallel at a node.**  A path transport which takes up `a₁` at the
risen disc of the next core and `a₂` at the fallen disc of the previous one has the value of a
commutator on the parallel of the core of a slot. -/
theorem IsAtlas.toFun_third_parallel (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) {v : Fin nn} {k : Fin 3} (hk : IsLeafSlot ends (v, k)) {E V : Set M}
    {ρ : PathTransport E H} {u : M → H} {a₁ a₂ : H} {Φ₁ Φ₂ : C(E, Circle)}
    (hΦ₁ : ∀ y, Φ₁ y = shiftedCircle j χ v (k + 1) 1 y)
    (hΦ₂ : ∀ y, Φ₂ y = shiftedCircle j χ v (k + 2) (-1) y)
    (h₁ : ∀ {a b : E} (p : Path a b), (∀ s, (p s : M) ∈ V) →
      (∀ s, (p s : M) ∉ nodeZone j χ v (k + 2) (-1)) →
      ρ.toFun p = (u a)⁻¹ * a₁ ^ ((PathTransport.winding Φ₁).toFun p).toAdd * u b)
    (h₂ : ∀ {a b : E} (p : Path a b), (∀ s, (p s : M) ∈ V) →
      (∀ s, (p s : M) ∉ nodeZone j χ v (k + 1) 1) →
      ρ.toFun p = (u a)⁻¹ * a₂ ^ ((PathTransport.winding Φ₂).toFun p).toAdd * u b)
    (hV : ∀ t, j (χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 1)))) ∈ V) {L : C(Circle, E)}
    (hL : ∀ z : Circle, (L z : M) =
      j (χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube ((z : ℂ).arg, 1))))) :
    ρ.toFun (circleLoop L) = (u (L 1))⁻¹ * ⁅a₁⁻¹, a₂⁆ * u (L 1) := by
  have hγ : ∀ s : unitInterval, (circleLoop L s : M) =
      j (χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (2 * π * s, 1)))) := fun s => by
    refine (hL (Circle.exp (2 * π * s))).trans ?_
    rw [stdTube_eq_of_exp_eq (t := 2 * π * s)]
    rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.exp_arg]
  have e1 : k - (k + 1) = 2 := by rw [sub_add_cancel_left]; rfl
  have e2 : k - (k + 2) = 1 := by rw [sub_add_cancel_left]; rfl
  -- the windings of a function with a lift along a part of the parallel
  have hw : ∀ (Φ : C(E, Circle)) (c : ℝ → ℝ), Continuous c →
      (∀ s : unitInterval, Φ (circleLoop L s) = Circle.exp (2 * π * c (2 * π * s))) →
      ∀ (s s' : unitInterval) (m n : ℤ), c (2 * π * s) = m → c (2 * π * s') = n →
        ((PathTransport.winding Φ).toFun ((circleLoop L).subpath s s')).toAdd = n - m := by
    intro Φ c hc hΦ s s' m n hs hs'
    rw [PathTransport.winding_of_lift Φ ((circleLoop L).subpath s s')
      (c := fun r => c (2 * π * (Icc.convexComb s s' r : unitInterval)))
      (hc.comp (by fun_prop)) (fun r => hΦ _) (m := m) (n := n) (by simpa using hs)
      (by simpa using hs'), toAdd_ofAdd]
  obtain ⟨c₁, hc₁, h1c, h1a, h1b⟩ := exists_lift_next
  obtain ⟨c₂, hc₂, h2c, h2a, h2b⟩ := exists_lift_prev
  have hw₁ := hw Φ₁ c₁ hc₁ fun s => by
    rw [hΦ₁, hγ, h.shiftedCircle_parallel hj _ hk (by norm_num), e1, h1c]
  have hw₂ := hw Φ₂ c₂ hc₂ fun s => by
    rw [hΦ₂, hγ, h.shiftedCircle_parallel hj _ hk (by norm_num), e2, h2c]
  -- the parts of the parallel that miss one of the discs
  have hm₁ : ∀ s : unitInterval, (0 ≤ Real.sin (2 * π * s) ∧ Real.cos (2 * π * s) ≤ -(1 / 2) ∨
      Real.sin (2 * π * s) ≤ 0 ∧ -(1 / 2) ≤ Real.cos (2 * π * s)) →
      (circleLoop L s : M) ∉ nodeZone j χ v (k + 1) 1 := by
    rintro s hs ⟨p, hp, e⟩
    rw [hγ] at e
    rw [mem_ofPred_eq, h.parallel_eq_box hj hk _ e, e1] at hp
    exact parallel_notMem_discZone_one hs hp
  have hm₂ : ∀ s : unitInterval, (0 ≤ Real.sin (2 * π * s) ∧ -(1 / 2) ≤ Real.cos (2 * π * s) ∨
      Real.sin (2 * π * s) ≤ 0 ∧ Real.cos (2 * π * s) ≤ -(1 / 2)) →
      (circleLoop L s : M) ∉ nodeZone j χ v (k + 2) (-1) := by
    rintro s hs ⟨p, hp, e⟩
    rw [hγ] at e
    rw [mem_ofPred_eq, h.parallel_eq_box hj hk _ e, e2] at hp
    exact parallel_notMem_discZone_neg_one hs hp
  have p₁ : ∀ (s s' : unitInterval) (m n : ℤ), s ≤ s' → c₁ (2 * π * s) = m → c₁ (2 * π * s') = n →
      (∀ x : unitInterval, s ≤ x → x ≤ s' →
        0 ≤ Real.sin (2 * π * x) ∧ -(1 / 2) ≤ Real.cos (2 * π * x) ∨
          Real.sin (2 * π * x) ≤ 0 ∧ Real.cos (2 * π * x) ≤ -(1 / 2)) →
      ρ.toFun ((circleLoop L).subpath s s') =
        (u (circleLoop L s))⁻¹ * a₁ ^ (n - m) * u (circleLoop L s') :=
    fun s s' m n hss hm hn hx => (h₁ ((circleLoop L).subpath s s')
      (fun r => (hγ _).symm ▸ hV _) fun r =>
        hm₂ _ (hx _ (Icc.le_convexComb hss r) (Icc.convexComb_le hss r))).trans
        (by rw [hw₁ s s' m n hm hn])
  have p₂ : ∀ (s s' : unitInterval) (m n : ℤ), s ≤ s' → c₂ (2 * π * s) = m → c₂ (2 * π * s') = n →
      (∀ x : unitInterval, s ≤ x → x ≤ s' →
        0 ≤ Real.sin (2 * π * x) ∧ Real.cos (2 * π * x) ≤ -(1 / 2) ∨
          Real.sin (2 * π * x) ≤ 0 ∧ -(1 / 2) ≤ Real.cos (2 * π * x)) →
      ρ.toFun ((circleLoop L).subpath s s') =
        (u (circleLoop L s))⁻¹ * a₂ ^ (n - m) * u (circleLoop L s') :=
    fun s s' m n hss hm hn hx => (h₂ ((circleLoop L).subpath s s')
      (fun r => (hγ _).symm ▸ hV _) fun r =>
        hm₁ _ (hx _ (Icc.le_convexComb hss r) (Icc.convexComb_le hss r))).trans
        (by rw [hw₂ s s' m n hm hn])
  have hπ := Real.pi_pos
  have q₁ : ∀ {t : ℝ}, t ∈ Icc 0 (2 * π / 3) → 0 ≤ Real.sin t ∧ -(1 / 2) ≤ Real.cos t :=
    fun {t} ht => ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]), by
      rw [← cos_two_pi_div_three']
      exact Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith) ht.2⟩
  have q₄ : ∀ {t : ℝ}, t ∈ Icc (4 * π / 3) (2 * π) → Real.sin t ≤ 0 ∧ -(1 / 2) ≤ Real.cos t :=
    fun {t} ht => by
      have := q₁ (t := 2 * π - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub] at this
      exact ⟨by linarith, this.2⟩
  let s₁ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let s₂ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let s₃ : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  have i : ∀ {x y z : ℝ}, x ≤ y → y ≤ z → 2 * π * y ∈ Icc (2 * π * x) (2 * π * z) := fun h h' =>
    ⟨by gcongr, by gcongr⟩
  have i₁ : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 3 → 2 * π * x ∈ Icc 0 (2 * π / 3) := fun h h' => by
    convert i h h' using 2 <;> ring
  have i₂ : ∀ {x : ℝ}, 1 / 3 ≤ x → x ≤ 1 / 2 → 2 * π * x ∈ Icc (2 * π / 3) π := fun h h' => by
    convert i h h' using 2 <;> ring
  have i₃ : ∀ {x : ℝ}, 1 / 2 ≤ x → x ≤ 2 / 3 → 2 * π * x ∈ Icc π (4 * π / 3) := fun h h' => by
    convert i h h' using 2 <;> ring
  have i₄ : ∀ {x : ℝ}, 2 / 3 ≤ x → x ≤ 1 → 2 * π * x ∈ Icc (4 * π / 3) (2 * π) := fun h h' => by
    convert i h h' using 2 <;> ring
  have v₁ : ∀ {x : ℝ}, 1 / 3 ≤ x → x ≤ 1 / 2 → c₁ (2 * π * x) = (0 : ℤ) := fun h h' =>
    (h1b _ (cos_sin_arc_three (i₂ h h')).2 (cos_sin_arc_three (i₂ h h')).1).trans Int.cast_zero.symm
  have v₂ : ∀ {x : ℝ}, 1 / 2 ≤ x → x ≤ 2 / 3 → c₂ (2 * π * x) = (1 : ℤ) := fun h h' =>
    (h2b _ (cos_sin_arc_four (i₃ h h')).2 (cos_sin_arc_four (i₃ h h')).1).trans Int.cast_one.symm
  have r₁ := p₁ 0 s₁ 1 0 s₁.2.1 (by rw [h1a] <;> norm_num) (v₁ le_rfl (by norm_num))
    fun x _ hx => Or.inl (q₁ (i₁ x.2.1 hx))
  have r₂ := p₂ s₁ s₂ 0 1 (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num)
    ((h2a _ (q₁ (i₁ (by norm_num) le_rfl)).1 (q₁ (i₁ (by norm_num) le_rfl)).2).trans
      Int.cast_zero.symm) (v₂ le_rfl (by norm_num))
    fun x hx hx' => Or.inl (cos_sin_arc_three (i₂ hx hx')).symm
  have r₃ := p₁ s₂ s₃ 0 1 (show (1 / 2 : ℝ) ≤ 2 / 3 by norm_num) (v₁ (by norm_num) le_rfl)
    ((h1a _ (q₄ (i₄ le_rfl (by norm_num))).1 (q₄ (i₄ le_rfl (by norm_num))).2).trans
      Int.cast_one.symm) fun x hx hx' => Or.inr (cos_sin_arc_four (i₃ hx hx')).symm
  have r₄ := p₂ s₃ 1 1 0 s₃.2.2 (v₂ (by norm_num) le_rfl) (by rw [h2a] <;> norm_num)
    fun x hx _ => Or.inr (q₄ (i₄ hx x.2.2))
  have key := ρ.map_subpath_mul (circleLoop L) 0 s₃ 1
  rw [← ρ.map_subpath_mul (circleLoop L) 0 s₂ s₃, ← ρ.map_subpath_mul (circleLoop L) 0 s₁ s₂, r₁,
    r₂, r₃, r₄, Path.subpath_zero_one, PathTransport.map_cast] at key
  rw [← key, commutatorElement_def]
  simp only [Path.source, Path.target]
  group

omit [T2Space W] in
/-- A path transport has a potential on the domain of a node all of whose slots have leaves. -/
theorem IsAtlas.exists_isPotentialOn_node (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hj : IsOpenEmbedding j) (t : PathTransport M H) {v : Fin nn}
    (hv : ∀ k, IsLeafSlot ends (v, k)) :
    IsOpen ((fun p => j (χ (Sum.inr (Sum.inr v)) p)) '' nodeDomain) ∧
      ∃ u : M → H, t.IsPotentialOn ((fun p => j (χ (Sum.inr (Sum.inr v)) p)) '' nodeDomain) u := by
  have hinj : InjOn (χ (Sum.inr (Sum.inr v))) nodeDomain := fun p hp p' hp' e => by
    rcases (h.2.2.2.2.2.2.1 (Sum.inr (Sum.inr v)) (Sum.inr (Sum.inr v)) p p' hp hp').1 e with
      ⟨-, e⟩ | ⟨x, y, hxy, hxy', hx, hy, -⟩
    · exact e
    · obtain ⟨k, rfl⟩ : ∃ k, x = Sum.inr (Sum.inr (v, k)) :=
        ⟨endSlot x, eq_of_endConstituent_eq_of_endSlot_eq hx rfl⟩
      obtain ⟨k', rfl⟩ : ∃ k, y = Sum.inr (Sum.inr (v, k)) :=
        ⟨endSlot y, eq_of_endConstituent_eq_of_endSlot_eq hy rfl⟩
      exact absurd (by rw [(hv k).eq_of_edge_eq hxy']) hxy
  have hemb : IsOpenEmbedding fun p : nodeDomain => j (χ (Sum.inr (Sum.inr v)) p) :=
    hj.comp (isOpenEmbedding_domRestrict_of_injOn isOpen_nodeDomain (h.1 _).continuousOn hinj)
  have hz : (0 : ℝ × ℂ) ∈ nodeDomain := Or.inl ⟨by simp, by simp⟩
  have : ContractibleSpace nodeDomain := StarConvex.contractibleSpace (x := (0 : ℝ × ℂ))
    (starConvex_zero_iff.2 fun p hp a h0 h1 => smul_mem_nodeDomain hp h0 h1) ⟨0, hz⟩
  have : ContractibleSpace (range fun p : nodeDomain => j (χ (Sum.inr (Sum.inr v)) p)) :=
    hemb.isEmbedding.toHomeomorph.symm.contractibleSpace
  rw [image_eq_range]
  exact ⟨hemb.isOpen_range, t.exists_isPotentialOn _⟩

/-- In a group of nilpotency class two signs of the letters come out of a commutator. -/
theorem commutatorElement_zpow_bandSign (hH : commutator H ≤ Subgroup.center H) (a b : H)
    (s s' : Bool) : ⁅(a ^ (-bandSign s))⁻¹, b ^ (-bandSign s')⁆ =
      ⁅a, b⁆ ^ (-(bandSign s * bandSign s')) := by
  have hc : ∀ x, x⁻¹ * ⁅a, b⁆ * x = ⁅a, b⁆ := fun x => by
    rw [mul_assoc, ← Subgroup.mem_center_iff.1 (hH (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top a) (Subgroup.mem_top b))) x, inv_mul_cancel_left]
  have h1 : ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
    rw [← hc a, commutatorElement_def, commutatorElement_def]
    group
  have h2 : ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := by
    rw [← hc b, commutatorElement_def, commutatorElement_def]
    group
  have h3 : ⁅a⁻¹, b⁻¹⁆ = ⁅a, b⁆ := by
    rw [← hc (b * a), commutatorElement_def, commutatorElement_def]
    group
  cases s <;> cases s' <;> simp [bandSign, h1, h2, h3]

/-- **The transport in the complement of a clasper with one node.**  Let a path transport be trivial
on one of the three leaves and let a circle-valued function on the complement of the cores wind once
along the parallel of the core at the slot of this leaf, and not along the two others.  Then the
transport can be changed inside the clasper so that it is trivial on all parallels, and outside by
the commutator of its values on the two other leaves, to the winding of the function. -/
theorem IsAtlas.exists_transport_node [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hj : IsOpenEmbedding j)
    (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : nn = 1)
    (hH : commutator H ≤ Subgroup.center H) (t : PathTransport M H) {E : Set M}
    (hE : ∀ y ∈ E, ∀ (q : Fin nn × Fin 3) (s : ℝ),
      y ≠ j (χ (Sum.inr (Sum.inr q.1)) (slotRot q.2 (stdTube (s, 0)))))
    (par : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 → C(Circle, E))
    (hpar : ∀ x z, (par x z : M) =
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))))
    {v : Fin nn} {k : Fin 3} {l : Fin 3 → Fin nl}
    (hl : ∀ i, (ends (Sum.inl (l i))).1 = (ends (Sum.inr (Sum.inr (v, i)))).1)
    (hk : (t.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun
      (circleLoop (par (Sum.inl (l k)))) = 1)
    (Ψ : C(E, Circle)) (hΨ : ∀ i, Circle.degree (Ψ.comp (par (Sum.inr (Sum.inr (v, i))))) =
      if i = k then 1 else 0) :
    ∃ ρ : PathTransport E H, (∀ x, ρ.toFun (circleLoop (par x)) = 1) ∧
      ∀ {a b : E} (p : Path a b), (∀ s, (p s : M) ∉ range j) →
        ρ.toFun p = t.toFun (p.map continuous_subtype_val) *
          ⁅(t.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun
              (circleLoop (par (Sum.inl (l (k + 1))))),
            (t.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun
              (circleLoop (par (Sum.inl (l (k + 2)))))⁆ ^
            (bandSign (twist (ends (Sum.inl (l (k + 1)))).1) *
              bandSign (twist (ends (Sum.inl (l (k + 2)))).1) *
                ((PathTransport.winding Ψ).toFun p).toAdd) := by
  classical
  let val : C(E, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hvv : ∀ v', v' = v := fun v' => by
    subst hn
    exact Subsingleton.elim _ _
  have hsl : ∀ v' i, IsLeafSlot ends (v', i) := fun v' i => ⟨l i, hvv v' ▸ hl i⟩
  choose hVo u hu using fun v' => h.exists_isPotentialOn_node hj t (hsl v')
  have hlu : ∀ i l', (ends (Sum.inl l')).1 = (ends (Sum.inr (Sum.inr (v, i)))).1 → l' = l i :=
    fun i l' hl' => by
      rcases eq_or_eq_of_ends_fst_eq (a := Sum.inr (Sum.inr (v, i))) (b := Sum.inl (l i)) (by simp)
        (hl i) hl' with e | e
      · exact absurd e (by simp)
      · exact Sum.inl_injective e
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h.exists_transport_center hj hcon hd (by omega) hH t hE par hpar
    (fun _ => k) (fun v' l' hl' => by
      obtain rfl := hvv v'
      rw [hlu k l' hl', hk])
    (V := fun q => (fun p => j (χ (Sum.inr (Sum.inr q.1)) p)) '' nodeDomain)
    (fun q => hVo q.1) (fun q => range_subset_iff.2 fun p =>
      ⟨_, slotRot_mem_of_windingBox (nl := nl) (nd := nd) q.1 q.2 p.2, rfl⟩)
    (u := fun q => u q.1) (fun q => hu q.1)
  let e : Fin nn → Fin 3 := fun _ => k
  let Φ : Fin 3 → C(E, Circle) := fun i =>
    ⟨fun y => shiftedCircle j χ v i (discSign e (v, i)) y,
      h.continuous_shiftedCircle hj continuous_const (fun _ => abs_discSign_le e (v, i))
        continuous_subtype_val fun y s => hE y y.2 (v, i) s⟩
  have s1 : discSign e (v, k + 1) = 1 := if_pos rfl
  have s2 : discSign e (v, k + 2) = -1 := if_neg fun h => absurd (add_left_cancel h) (by decide)
  have n1 : k + 1 ≠ k := fun h => absurd (add_eq_left.1 h) (by decide)
  have n2 : k + 2 ≠ k := fun h => absurd (add_eq_left.1 h) (by decide)
  have hval := h.toFun_third_parallel hj (hsl v k) (ρ := ρ) (u := u v) (Φ₁ := Φ (k + 1))
    (Φ₂ := Φ (k + 2)) (fun y => by rw [← s1]; rfl) (fun y => by rw [← s2]; rfl)
    (fun p hp hp' => h4 (v, k + 1) (l (k + 1)) (hl _) n1 (Φ (k + 1)) (fun _ => rfl) p hp
      fun ⟨v', i⟩ _ hi hne s => by
        obtain rfl := hvv v'
        obtain rfl : i = k + 2 := by
          rcases exists_slots (k := i) hi n1 fun h => hne (by rw [h]) with ⟨-, h⟩ | ⟨h, -⟩
          exacts [absurd (add_left_cancel h) (by decide), h]
        exact s2 ▸ hp' s)
    (fun p hp hp' => h4 (v, k + 2) (l (k + 2)) (hl _) n2 (Φ (k + 2)) (fun _ => rfl) p hp
      fun ⟨v', i⟩ _ hi hne s => by
        obtain rfl := hvv v'
        obtain rfl : i = k + 1 := by
          rcases exists_slots (k := i) hi n2 fun h => hne (by rw [h]) with ⟨h, -⟩ | ⟨-, h⟩
          exacts [h, absurd (add_left_cancel h) (by decide)]
        exact s1 ▸ hp' s) (fun s => ⟨_, slotRot_stdTube_mem_chartDomain_of_norm_le_two
          (nl := nl) (nd := nd) (Sum.inr (Sum.inr (v, k))) s (by simp), rfl⟩)
    (L := par (Sum.inr (Sum.inr (v, k)))) fun z => hpar _ z
  rw [commutatorElement_zpow_bandSign hH] at hval
  let z : Subgroup.center H := ⟨_, hH (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top ((t.comap val).toFun (circleLoop (par (Sum.inl (l (k + 1)))))))
    (Subgroup.mem_top ((t.comap val).toFun (circleLoop (par (Sum.inl (l (k + 2))))))))⟩ ^
      (bandSign (twist (ends (Sum.inl (l (k + 1)))).1) *
        bandSign (twist (ends (Sum.inl (l (k + 2)))).1))
  have hz : ρ.toFun (circleLoop (par (Sum.inr (Sum.inr (v, k))))) * (z : H) = 1 := by
    have h5 : _ = _ * (z : H)⁻¹ * _ := hval.trans (by rw [zpow_neg]; rfl)
    rw [h5, mul_assoc, Subgroup.mem_center_iff.1 z.2, ← mul_assoc, inv_mul_cancel_right,
      inv_mul_cancel]
  obtain ⟨ρ₁, hρ₁⟩ := PathTransport.exists_central ρ (fun _ : Unit => Ψ) fun _ => z
  have hdeg : ∀ x, ρ₁.toFun (circleLoop (par x)) =
      ρ.toFun (circleLoop (par x)) * (z ^ Circle.degree (Ψ.comp (par x)) : Subgroup.center H) :=
    fun x => by rw [hρ₁, windingTransport_circleLoop, Fintype.prod_unique]
  obtain ⟨ρ', h5, h6⟩ := h.exists_transport_of_center hj hcon hd (by omega) hE par hpar ρ₁
    (fun x => hdeg x ▸ mul_mem (h2 x) (Subtype.prop _)) fun ⟨v', i⟩ hi => by
      obtain rfl := hvv v'
      rw [hdeg, hΨ]
      by_cases hik : i = k
      · rw [if_pos hik, zpow_one, hik, hz]
      · rw [if_neg hik, h3 _ hi hik, zpow_zero, Subgroup.coe_one, mul_one]
  refine ⟨ρ', h6, fun p hp => ?_⟩
  rw [h5 p hp, hρ₁, h1 p hp, zpow_mul]
  exact congrArg (_ * ·) (congrArg Subtype.val (Fintype.prod_unique _))

end Clasper

end
