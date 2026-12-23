/-
A Y-clasper whose three leaves are twisted once.
-/
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Clasper.SlotDir
import Canon.Lemmas.Clasper.TwistedY
import Canon.Lemmas.Links2.CircleMapDegree
import Canon.Lemmas.Links2.Clasper.RingTwist
import Canon.Lemmas.Skein.SmoothTransitionHalf

/-!
# The Y-clasper with twisted leaves in `ℝ × ℂ`

The flat Y-clasper of `ℝ × ℂ` has a node, three straight edges and three flat annuli.  Each annulus
is turned once about the circle of radius `2` by `Clasper.ringTwist`.

## Main definitions and results

* `Clasper.ringY`: the Y-clasper with twisted leaves.
* `Clasper.ringFrame k`: coordinates of `ℝ × ℂ` in which the unit circle is the core of the `k`-th
  leaf.
* `Clasper.ringFrame_mem_leaf`: the leaf contains a collar of the core, which turns once about it,
  as `Clasper.mapDegree_ringTurn` says.
* `Clasper.disjoint_ringFrame_disc`: the open unit disc misses the edges and the other constituents.
-/

open Set Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Clasper

/-- The Y-clasper in `ℝ × ℂ` with a flat node, flat edges and three leaves that are twisted once. -/
def ringY : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) where
  numLeaves := 3
  numDiskLeaves := 0
  numNodes := 1
  numEdges := 3
  leaf := fun k => flatYChart (Sum.inl k) '' (ringTwist '' stdAnnulus)
  diskLeaf := fun d => d.elim0
  node := fun _ => stdDisc
  edge := fun k => slotRot k '' stdBand
  exists_atlas' := ⟨flatYEnds, fun _ => false, _,
    (isAtlas_flatY ∅ (fun _ _ _ => id) fun _ _ => id).precomp_leaves
      (fun _ hp => (ringTwist_mem hp).1) contMDiffOn_ringTwist injOn_ringTwist
      (fun _ hp => preservesAt_ringTwist hp) fun _ hp => ringTwist_of_mem_stdStrip hp⟩

/-- The Y-clasper with twisted leaves is connected. -/
theorem isConnected_ringY_carrier : IsConnected ringY.carrier := by
  have hc : ∀ c, IsJoined flatYEnds (Sum.inr (Sum.inr 0)) c := by decide
  refine ⟨⟨(0, 0), Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1),
    show ((0 : ℝ), (0 : ℂ)) ∈ stdDisc from ⟨rfl, by norm_num, fun k => by simp⟩⟩))⟩, ?_⟩
  have h : IsAtlas stdOr ∅ ringY.leaf ringY.diskLeaf ringY.node ringY.edge flatYEnds
      (fun _ => false) fun c => flatYChart c ∘ leafAdjust ringTwist c :=
    (isAtlas_flatY ∅ (fun _ _ _ => id) fun _ _ => id).precomp_leaves
      (fun _ hp => (ringTwist_mem hp).1) contMDiffOn_ringTwist injOn_ringTwist
      (fun _ hp => preservesAt_ringTwist hp) fun _ hp => ringTwist_of_mem_stdStrip hp
  exact h.isPreconnected_carrier _ fun c => Relation.ReflTransGen.single (hc c)

/-- The standard annulus lies in the chart domain of a leaf. -/
theorem stdAnnulus_subset : stdAnnulus ⊆ leafDomain := fun p ⟨⟨h1, h2, _⟩, h3⟩ =>
  ⟨Or.inl ⟨by rw [h1]; norm_num, h2.trans_lt (by norm_num)⟩,
    (by norm_num : (2 / 5 : ℝ) < 1 / 2).trans_le h3⟩

/-- The leaves lie in the charts of the leaves of the flat Y-clasper. -/
theorem ringY_leaf_subset (k : Fin 3) :
    ringY.leaf k ⊆ flatYChart (Sum.inl k) '' leafDomain := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact ⟨_, (ringTwist_mem (stdAnnulus_subset ha)).1, rfl⟩

/-! ### The turning of the collar -/

private theorem exp_neg_twistAngle {s : ℝ} (h : 1 / 4 ≤ |s|) : Circle.exp (-twistAngle s) = 1 := by
  rcases le_abs.1 h with h | h
  · rw [twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, neg_zero,
      Circle.exp_zero]
  · rw [twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one, neg_neg,
      Circle.exp_two_pi]

/-- The direction in which a leaf leaves the point `z` of its core: inwards on the half next to the
band, and turned by `Clasper.twistAngle` on the other half. -/
def ringTurn : C(Circle, Circle) where
  toFun z := if 0 ≤ (z : ℂ).re then -1 else -Circle.exp (-twistAngle (z : ℂ).im)
  continuous_toFun := by
    refine Continuous.if_le continuous_const ?_ continuous_const
      (Complex.continuous_re.comp continuous_subtype_val) fun z hz => ?_
    · have ha : Continuous twistAngle :=
        continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop))
      exact (Circle.exp.continuous.comp
        (ha.comp (Complex.continuous_im.comp continuous_subtype_val)).neg).neg
    · have h1 := re_sq_add_im_sq (Circle.norm_coe z)
      rw [← hz] at h1
      rw [exp_neg_twistAngle]
      nlinarith [abs_nonneg (z : ℂ).im, sq_abs (z : ℂ).im]

/-- The collar turns once about the core. -/
theorem mapDegree_ringTurn : Circle.mapDegree ringTurn = 1 := by
  have h := Circle.degree_zpow_mul_zpow ringTurn (ContinuousMap.const Circle (-1)) 1 1
  rw [Circle.degree_const, Circle.degree_eq_one_of_forall_ne_neg] at h
  · rw [Published2.CircleDegree.mapDegree_eq_degree]
    omega
  · intro z hz
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, zpow_one, mul_neg, mul_one] at hz
    have hn := re_sq_add_im_sq (Circle.norm_coe z)
    rcases le_or_gt 0 (z : ℂ).re with hre | hre
    · have h1 : ringTurn z = -1 := if_pos hre
      rw [h1, neg_neg] at hz
      have h2 := congrArg (fun c : Circle => (c : ℂ).re) hz
      simp only [Circle.coe_one, Circle.coe_neg, Complex.one_re, Complex.neg_re] at h2
      linarith
    · have h1 : ringTurn z = -Circle.exp (-twistAngle (z : ℂ).im) := if_neg (not_le.2 hre)
      rw [h1, neg_neg, twistAngle, neg_mul, neg_neg] at hz
      set τ := Real.smoothTransition ((1 / 4 - (z : ℂ).im) * 2) with hτ
      have hsin : Real.sin (2 * Real.pi * τ) = -(z : ℂ).im := by
        have h2 := congrArg (fun c : Circle => (c : ℂ).im) hz
        simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Circle.coe_neg,
          Complex.neg_im] using h2
      have hcos : Real.cos (2 * Real.pi * τ) = -(z : ℂ).re := by
        have h2 := congrArg (fun c : Circle => (c : ℂ).re) hz
        simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Circle.coe_neg,
          Complex.neg_re] using h2
      have h0 := Real.smoothTransition.nonneg ((1 / 4 - (z : ℂ).im) * 2)
      have h1 := Real.smoothTransition.le_one ((1 / 4 - (z : ℂ).im) * 2)
      rw [← hτ] at h0 h1
      have hhalf := Skein.smoothTransition_half
      have hpi := Real.pi_pos
      rcases lt_trichotomy (z : ℂ).im 0 with him | him | him
      · have h3 : 1 / 2 ≤ τ := hhalf ▸ Real.smoothTransition.monotone (by linarith)
        have h4 : Real.sin (2 * Real.pi * τ) ≤ 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
        linarith
      · rw [hτ, him, sub_zero, show (1 / 4 * 2 : ℝ) = 1 / 2 by norm_num, hhalf,
          show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at hcos
        linarith
      · have h3 : τ ≤ 1 / 2 := hhalf ▸ Real.smoothTransition.monotone (by linarith)
        have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * τ) (by positivity)
          (by nlinarith)
        linarith

/-! ### The frame of a leaf -/

/-- The coordinates of `ℝ × ℂ` in which the unit circle is the core of the `k`-th leaf. -/
def ringFrame (k : Fin 3) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun p := slotRot k (stdFlip false (2 * p.1, 2 * p.2))
  invFun q := ((stdFlip false (slotRotInv k q)).1 / 2, (stdFlip false (slotRotInv k q)).2 / 2)
  left_inv p := by simp [slotRotInv_slotRot, stdFlip]
  right_inv q := by
    rw [slotRot_eq_iff]
    simp [stdFlip, mul_div_cancel₀]
  continuous_toFun := by
    simp only [stdFlip, slotRot]
    fun_prop
  continuous_invFun := by
    simp only [stdFlip, slotRotInv]
    fun_prop

theorem smoothPosAt_ringFrame (k : Fin 3) (p : ℝ × ℂ) : SmoothPosAt (ringFrame k) p := by
  have h : SmoothPosAt (fun q : ℝ × ℂ => (2 : ℝ) • q) p := by
    refine ⟨(contDiff_id.const_smul (2 : ℝ)).contDiffAt, ?_⟩
    have hd : HasFDerivAt (fun q : ℝ × ℂ => (2 : ℝ) • q)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℂ)) p :=
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℂ)).hasFDerivAt
    rw [hd.fderiv]
    show 0 < LinearMap.det ((2 : ℝ) • LinearMap.id : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity
  refine ((smoothPosAt_slotRot k _).comp ((smoothPosAt_stdFlip _).comp h)).congr
    (Filter.Eventually.of_forall fun q => ?_)
  show slotRot k (stdFlip false ((2 : ℝ) • q)) = slotRot k (stdFlip false (2 * q.1, 2 * q.2))
  congr 3

/-- The circles of radius between `1` and `2` lie in the standard annulus. -/
theorem ofReal_mul_mem_stdAnnulus (z : Circle) {c : ℝ} (h1 : 1 ≤ c) (h2 : c ≤ 2) :
    ((0 : ℝ), (c : ℂ) * (z : ℂ)) ∈ stdAnnulus := by
  have hn : ‖(c : ℂ) * (z : ℂ)‖ = c := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨⟨rfl, by rw [hn]; linarith, fun j => ?_⟩, by rw [hn]; linarith⟩
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, hn, RCLike.norm_conj, norm_slotDir, one_mul]
  exact h2

/-- The leaf contains a collar of the core. -/
theorem ringFrame_mem_leaf (k : Fin 3) (z : Circle) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    ringFrame k (-(s * (ringTurn z : ℂ).im), (1 + s * (ringTurn z : ℂ).re : ℝ) * (z : ℂ)) ∈
      ringY.leaf k := by
  have hz := Circle.norm_coe z
  suffices h : ∃ a ∈ stdAnnulus, ringTwist a = (2 * -(s * (ringTurn z : ℂ).im),
      2 * ((1 + s * (ringTurn z : ℂ).re : ℝ) * (z : ℂ))) by
    obtain ⟨a, ha, e⟩ := h
    exact ⟨_, ⟨a, ha, e⟩, rfl⟩
  rcases le_or_gt 0 (z : ℂ).re with hre | hre
  · have h1 : ringTurn z = -1 := if_pos hre
    refine ⟨(0, ((2 - 2 * s : ℝ) : ℂ) * z), ofReal_mul_mem_stdAnnulus z (by linarith [hs.2])
      (by linarith [hs.1]), ?_⟩
    rw [h1, ringTwist_of_re_nonneg]
    · refine Prod.ext ?_ ?_
      · simp
      · simp
        ring
    · rw [Complex.re_ofReal_mul]
      exact mul_nonneg (by linarith [hs.2]) hre
  · have h1 : ringTurn z = -Circle.exp (-twistAngle (z : ℂ).im) := if_neg (not_le.2 hre)
    obtain ⟨h2, h3⟩ := twistFactor_mem (z : ℂ).im
    set σ := 2 * s / twistFactor (z : ℂ).im with hσ
    have h4 : twistFactor (z : ℂ).im * σ = 2 * s := mul_div_cancel₀ _ (by linarith)
    have h5 : 0 ≤ σ := div_nonneg (by linarith [hs.1]) (by linarith)
    have h6 : σ ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hs.2])
    have hc : 0 < 2 - σ := by linarith
    refine ⟨(0, ((2 - σ : ℝ) : ℂ) * z), ofReal_mul_mem_stdAnnulus z (by linarith)
      (by linarith), ?_⟩
    have hdir : planeDirection (((2 - σ : ℝ) : ℂ) * z) = z := planeDirection_mul hz hc
    have hdis : ringDisplacement (0, ((2 - σ : ℝ) : ℂ) * z) = ((-σ : ℝ) : ℂ) := by
      refine Complex.ext ?_ rfl
      show ‖((2 - σ : ℝ) : ℂ) * z‖ - 2 = -σ
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
      ring
    have hmul : twistMultiplier (z : ℂ).im * ((-σ : ℝ) : ℂ) =
        ((-(2 * s) : ℝ) : ℂ) * Complex.exp ((twistAngle (z : ℂ).im : ℂ) * Complex.I) := by
      rw [← h4, twistMultiplier]
      push_cast
      ring
    rw [ringTwist, if_pos (by
      rw [Complex.re_ofReal_mul]
      exact mul_neg_of_pos_of_neg hc hre), ringMul, hdir, hdis, hmul, Complex.im_ofReal_mul,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h1]
    refine Prod.ext ?_ ?_
    · rw [Circle.coe_neg, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg]
      ring
    · rw [Circle.coe_neg, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg]
      push_cast
      ring

/-- The edge of a leaf ends at the core. -/
theorem ringFrame_mem_edge (k : Fin 3) : ringFrame k (0, 1) ∈ ringY.edge k := by
  refine ⟨(0, 16 / 5), ⟨rfl, ?_, ?_, ?_⟩, ?_⟩ 
  · norm_num
  · norm_num
  · norm_num
  · show slotRot k _ = slotRot k _
    simp [stdFlip]
    norm_num

/-- Seen from the slot `k`, the half plane in front of another slot lies behind. -/
private theorem re_conj_slotDir_mul_le {j k : Fin 3} (h : j ≠ k) (w : ℂ) :
    (conj (slotDir k) * (slotDir j * w)).re ≤ |w.im| - w.re / 2 := by
  have h3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have h1 (c : ℂ) (hc : slotDir k = slotDir j * c) :
      conj (slotDir k) * (slotDir j * w) = conj c * w := by
    rw [hc, map_mul]
    linear_combination (conj c * w) * slotDir_mul_conj j
  rcases slotDir_eq_mul_of_ne h with hc | hc
  · rw [h1 _ hc, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    show -1 / 2 * w.re - -(Real.sqrt 3 / 2) * w.im ≤ _
    nlinarith [le_abs_self w.im, abs_nonneg w.im]
  · rw [h1 _ hc, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    show -1 / 2 * w.re - - -(Real.sqrt 3 / 2) * w.im ≤ _
    nlinarith [neg_abs_le w.im, abs_nonneg w.im]

/-- Seen from the slot `k`, the node, the edges and the charts of the other leaves lie behind the
line at distance `16/5`, on which the edge ends. -/
theorem re_conj_slotDir_mul_le_of_mem (k : Fin 3) {L : Fin 3 → Set (ℝ × ℂ)}
    (hL : ∀ j, L j ⊆ flatYChart (Sum.inl j) '' leafDomain) {x : ℝ × ℂ}
    (hx : x ∈ (((⋃ j, L j) ∪ (⋃ d : Fin 0, d.elim0) ∪ (⋃ _ : Fin 1, stdDisc) ∪
      ⋃ i, slotRot i '' stdBand) \ L k) ∪ ⋃ i, slotRot i '' stdBand) :
    (conj (slotDir k) * x.2).re ≤ 16 / 5 := by
  have hedge (i : Fin 3) (hx : x ∈ slotRot i '' stdBand) :
      (conj (slotDir k) * x.2).re ≤ 16 / 5 := by
    obtain ⟨q, ⟨-, h1, h2, h3⟩, rfl⟩ := hx
    show (conj (slotDir k) * (slotDir i * q.2)).re ≤ 16 / 5
    rcases eq_or_ne i k with rfl | hik
    · rwa [← mul_assoc, mul_comm (conj _), slotDir_mul_conj, one_mul]
    · linarith [re_conj_slotDir_mul_le hik q.2]
  rcases hx with ⟨((hx | hx) | hx) | hx, hk⟩ | hx
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    have hjk : j ≠ k := by
      rintro rfl
      exact hk hj
    obtain ⟨b, hb, rfl⟩ := hL j hj
    have h1 := re_conj_slotDir_mul_le hjk (26 / 5 - b.2)
    have h2 : (26 / 5 - b.2 : ℂ).re = 26 / 5 - b.2.re := by simp
    have h3 : (26 / 5 - b.2 : ℂ).im = -b.2.im := by simp
    have h4 : (flatYChart (Sum.inl j) b).2 = slotDir j * (26 / 5 - b.2) := by
      show slotDir j * (stdFlip false b).2 = _
      simp [stdFlip]
    rw [h2, h3, abs_neg] at h1
    rw [h4]
    rcases hb.1 with hb | hb
    · linarith [hb.2, Complex.re_le_norm b.2, Complex.abs_im_le_norm b.2]
    · linarith [hb.2.2.1, hb.2.2.2]
  · exact (mem_iUnion.1 hx).choose.elim0
  · obtain ⟨-, -, h2, -⟩ := mem_iUnion.1 hx
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul]
    exact h2.trans (by norm_num)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact hedge i hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact hedge i hi

/-- The open disc of the core misses the node, the edges and the charts of the other leaves. -/
theorem disjoint_ringFrame_disc (k : Fin 3) {L : Fin 3 → Set (ℝ × ℂ)}
    (hL : ∀ j, L j ⊆ flatYChart (Sum.inl j) '' leafDomain) :
    Disjoint (ringFrame k '' ({0} ×ˢ ball 0 1))
      ((((⋃ j, L j) ∪ (⋃ d : Fin 0, d.elim0) ∪ (⋃ _ : Fin 1, stdDisc) ∪ ⋃ i, slotRot i '' stdBand) \
        L k) ∪ ⋃ i, slotRot i '' stdBand) := by
  rw [disjoint_left]
  rintro _ ⟨⟨_, ζ⟩, ⟨rfl, hζ⟩, rfl⟩ hx
  have h1 := re_conj_slotDir_mul_le_of_mem k hL hx
  have h2 : (ringFrame k (0, ζ)).2 = slotDir k * (26 / 5 - 2 * ζ) := by
    show slotDir k * (stdFlip false (2 * 0, 2 * ζ)).2 = _
    simp [stdFlip]
  have h3 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
  rw [h2, ← mul_assoc, mul_comm (conj _), slotDir_mul_conj, one_mul] at h1
  have h4 := Complex.re_le_norm ζ
  simp at h1
  linarith

end Clasper
