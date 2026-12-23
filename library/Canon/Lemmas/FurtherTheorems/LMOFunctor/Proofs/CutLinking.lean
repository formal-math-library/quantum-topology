/-
The cores of the two new leaves of a cut edge have linking number one.
-/
import Canon.Lemmas.Knot.CurlTranslate
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.CutModels
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.CutOvals
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkingTransfer
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.SurgeryLinking

/-!
# The linking number of the loops at a cut edge

When an edge is cut, surgery on the two new components gives the edge back.  Close each half of the
edge by an oval.  Each oval links the new core on its side.  The moved ovals do not link each other,
but surgery carries them to the ovals of the edge, which do.  So the new cores have linking number
one.  Each core slides to the loop in its piece, and the pieces are disjoint.

## Main results

* `FurtherTheorems.LMOFunctor.linkingIntegral_core`: the linking number of the new cores.
* `FurtherTheorems.LMOFunctor.linkingIntegral_cutLoop`: the linking number of the two loops.
* `FurtherTheorems.LMOFunctor.linksWith_cutLoop`: the same in every copy of space.
-/

open Set Topology FiniteTypeFoundations FiniteTypeFoundations.Cutting
open Canon (coreCircle standardOrientation)
open Canon.Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

variable {K : Bool → Space → Space}

/-- The plane of the new leaf at the side `b` and of its short edge, off the hole of the leaf. -/
def cutPlane (K : Bool → Space → Space) (b : Bool) : Set Space :=
  K b '' (leafPlace b '' framingPlane ∪ edgeTurn (!b) '' framingPlane)

/-- The same plane in the chart of the new leaf, which has its hole at the origin. -/
def flatPart : Set Space :=
  {p | p 2 = 0 ∧ p 0 ∈ Icc (-3 : ℝ) 13 ∧ p 1 ∈ Icc (-2 : ℝ) 2 ∧ 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2}

/-- The points of the plane in the chart. -/
theorem exists_flatPart {b : Bool} {x : Space} (hx : x ∈ cutPlane K b) :
    ∃ p ∈ flatPart, K b (leafPlace b p) = x := by
  rcases hx with ⟨_, ⟨p, ⟨⟨h0, h1, -⟩, h2, h⟩, rfl⟩ | ⟨p, ⟨⟨h0, h1, -⟩, h2, h⟩, rfl⟩, rfl⟩
  · exact ⟨p, ⟨h2, ⟨h0.1, h0.2.trans (by norm_num)⟩, h1, h⟩, rfl⟩
  · refine ⟨joinMap false p, ⟨?_, ?_, ?_, ?_⟩,
      congrArg (fun q => K b (edgeTurn (!b) q)) (involutive_joinMap false p)⟩
    · simpa [joinMap] using h2
    · simp [joinMap]
      constructor <;> linarith [h0.1, h0.2]
    · simp [joinMap]
      constructor <;> linarith [h1.1, h1.2]
    · simp [joinMap]
      nlinarith [h0.1, h0.2, sq_nonneg (p 1)]

/-- The plane lies in the chart of the piece. -/
theorem leafPlace_mem_cutDomain {b : Bool} {p : Space} (hp : p ∈ flatPart) :
    leafPlace b p ∈ cutDomain b Constituent.leaf.region := by
  obtain ⟨h2, h0, h1, h⟩ := hp
  rcases le_or_gt (p 0) 6 with h6 | h6
  · exact Or.inr ⟨p, ⟨⟨⟨h0.1, h6⟩, h1, by rw [h2]; norm_num⟩, h⟩, rfl⟩
  · refine Or.inl (mem_iUnion.2 ⟨!b, joinMap false p, ⟨?_, ?_, ?_⟩, ?_⟩)
    · simp [joinMap]
      constructor <;> linarith [h0.1, h0.2]
    · simp [joinMap]
      constructor <;> linarith [h1.1, h1.2]
    · simp [joinMap, h2]
    · rfl

/-- The plane of a new leaf lies in its piece. -/
theorem cutPlane_subset (b : Bool) :
    cutPlane K b ⊆ K b '' cutDomain b Constituent.leaf.region := fun _ hx => by
  obtain ⟨p, hp, rfl⟩ := exists_flatPart hx
  exact mem_image_of_mem _ (leafPlace_mem_cutDomain hp)

/-- The ovals between the loop in the piece of a new leaf, at `v = 0`, and the core of the leaf, at
`v = 1`, in the chart of the leaf. -/
def leafOval (b : Bool) (v : ℝ) (z : Circle) : Space :=
  !₂[(1 - v) * (z : ℂ).re + v * (5 + 13 / 2 * (z : ℂ).re),
    (if b then -1 else 1) * ((1 - v) * ((z : ℂ).im / (249 / 200)) + v * ovalHeight z), 0]

/-- The ovals run round the hole of the leaf. -/
theorem leafOval_mem (b : Bool) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (z : Circle) :
    leafOval b v z ∈ flatPart := by
  have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [← Circle.normSq_coe z, Complex.normSq_apply]
    ring
  have hH := ovalHeight_sq (Circle.normSq_coe z)
  have hr : 0 < √(ovalFactor (5 + 13 / 2 * (z : ℂ).re)) * (13 / 2) :=
    mul_pos (Real.sqrt_pos.2 (ovalFactor_pos _)) (by norm_num)
  have hrH : ovalHeight z = √(ovalFactor (5 + 13 / 2 * (z : ℂ).re)) * (13 / 2) * (z : ℂ).im :=
    (mul_assoc _ _ _).symm
  rw [leafOval, hrH]
  rw [hrH] at hH
  set r := √(ovalFactor (5 + 13 / 2 * (z : ℂ).re)) * (13 / 2)
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  have hx1 := (sq_le_one_iff_abs_le_one x).1 (by linarith [sq_nonneg y])
  have hx := abs_le.1 hx1
  have hy := abs_le.1 ((sq_le_one_iff_abs_le_one y).1 (by linarith [sq_nonneg x]))
  have hy' := abs_le.1 ((sq_le_one_iff_abs_le_one (r * y)).1 (hH.trans_le (profile_le_one _)))
  have hw : (1 - v) * (y / (249 / 200)) + v * (r * y) ∈ Icc (-2 : ℝ) 2 :=
    convex_Icc _ _ (by constructor <;> linarith) (by constructor <;> linarith)
      (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel _ _)
  have hry : (200 / 249) ^ 2 * y ^ 2 ≤ (r * y) ^ 2 := by
    rw [← sq_abs x] at h1
    rw [hH]
    rcases le_total (5 - 13 / 2 * |x|) (-1) with h | h
    · rw [profile_eq_of_le h]
      linarith [mul_nonneg (sub_nonneg.2 hx1)
        (show 0 ≤ 13 / 2 - (200 / 249) ^ 2 * (1 + |x|) by linarith)]
    · rcases le_total (-1 / 2) (5 - 13 / 2 * |x|) with h' | h'
      · rw [profile_eq_one h']
        linarith [sq_nonneg |x|]
      · refine le_trans ?_ (half_le_profile h)
        linarith [mul_self_le_mul_self (by norm_num) (show 11 / 13 ≤ |x| by linarith)]
  have hyw : (200 / 249) ^ 2 * y ^ 2 ≤ ((1 - v) * (y / (249 / 200)) + v * (r * y)) ^ 2 := by
    have h2 := mul_nonneg hv.1 (show 0 ≤ (r - 200 / 249) * y ^ 2 from
      nonneg_of_mul_nonneg_left (b := r + 200 / 249) (by linarith) (by linarith))
    linarith [sq_nonneg (v * ((r - 200 / 249) * y))]
  have hn : 1 / 4 ≤ ((1 - v) * x + v * (5 + 13 / 2 * x)) ^ 2 +
      ((1 - v) * (y / (249 / 200)) + v * (r * y)) ^ 2 := by
    have key : ∀ c : ℝ, 0 ≤ ((1 - v) * x + v * (5 + 13 / 2 * x) - c) *
        ((1 - v) * x + v * (5 + 13 / 2 * x) + c) → 1 / 4 ≤ c ^ 2 + (200 / 249) ^ 2 * y ^ 2 →
        1 / 4 ≤ ((1 - v) * x + v * (5 + 13 / 2 * x)) ^ 2 +
          ((1 - v) * (y / (249 / 200)) + v * (r * y)) ^ 2 := fun c h h' => by linarith
    rcases le_total 0 x with h | h
    · have h5 := mul_nonneg hv.1 (show 0 ≤ 5 + 11 / 2 * x by linarith)
      exact key x (mul_nonneg (by linarith) (by linarith)) (by linarith [sq_nonneg x])
    rcases le_total 0 (5 + 13 / 2 * x) with h' | h'
    · exact key 0 (by rw [sub_zero, add_zero]; exact mul_self_nonneg _)
        (by linarith [mul_nonneg (neg_nonneg.2 h) h'])
    rcases le_total 0 (5 + 11 / 2 * x) with h'' | h''
    · have h5 := mul_nonneg (sub_nonneg.2 hv.2) h''
      exact key (5 + 13 / 2 * x) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (by linarith [sq_nonneg (x + 7811 / 10000)])
    · have h5 := mul_nonneg hv.1 (neg_nonneg.2 h'')
      exact key x (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (by linarith [sq_nonneg x])
  refine ⟨rfl, convex_Icc _ _ (by constructor <;> linarith) (by constructor <;> linarith)
    (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel _ _), ?_, ?_⟩
  · cases b
    · simpa using hw
    · exact ⟨by simpa using hw.2, by simpa using neg_le_neg hw.1⟩
  · show 1 / 4 ≤ _ ^ 2 + ((if b then -1 else 1) * _) ^ 2
    rwa [mul_pow, show (if b then -1 else 1 : ℝ) ^ 2 = 1 by cases b <;> norm_num, one_mul]

/-- At `v = 0` the oval is the loop in the piece of the new leaf. -/
theorem leafOval_zero (b : Bool) (z : Circle) :
    K b (leafPlace b (leafOval b 0 z)) = cutLoop K b z := by
  cases b <;> simp [leafOval, cutLoop, Clasper.ModelBridge.breadth, neg_div]

/-- The core of a new leaf lies in its piece. -/
theorem cutLoop_mem (b : Bool) (z : Circle) :
    cutLoop K b z ∈ K b '' cutDomain b Constituent.leaf.region := by
  rw [← leafOval_zero]
  exact mem_image_of_mem _ (leafPlace_mem_cutDomain (leafOval_mem b ⟨le_rfl, zero_le_one⟩ z))

section Chart

variable (hK : IsEdgeCut K) (b : Bool)
include hK

/-- The chart of a new leaf. -/
theorem isOpenEmbedding_leafChart : IsOpenEmbedding (K b ∘ leafPlace b) :=
  (isOpenEmbedding_of_isPositiveEmbeddingOn (hK.isPositiveEmbeddingOn b)).comp
    (isOpenEmbedding_leafPlace b)

/-- A loop in the plane of a new leaf, read in the chart of the leaf. -/
theorem exists_lift_cutPlane (ℓ : C(Circle, Space)) (hℓ : ∀ z, ℓ z ∈ cutPlane K b) :
    ∃ p : C(Circle, Space), ∀ z, p z ∈ flatPart ∧ K b (leafPlace b (p z)) = ℓ z := by
  choose p hp hpx using fun z => exists_flatPart (hℓ z)
  refine ⟨⟨p, (isOpenEmbedding_leafChart hK b).isEmbedding.continuous_iff.2 ?_⟩,
    fun z => ⟨hp z, hpx z⟩⟩
  rw [show (K b ∘ leafPlace b) ∘ p = ℓ from funext hpx]
  exact ℓ.continuous

/-- A loop in the plane of a new leaf does not link a curve in this plane. -/
theorem loopLinking_eq_zero_of_cutPlane {c : ℝ → Space} (hc : ContDiff ℝ 1 c)
    (hcp : Function.Periodic c (2 * Real.pi)) (hcf : ∀ t, c t ∈ cutPlane K b)
    (ℓ : C(Circle, ↥(range c)ᶜ)) (hℓ : ∀ z, (ℓ z : Space) ∈ cutPlane K b) :
    Knot.loopLinking hc hcp ℓ = 0 := by
  have he := isOpenEmbedding_leafChart hK b
  obtain ⟨p, hp⟩ := exists_lift_cutPlane hK b
    ⟨fun z => (ℓ z : Space), continuous_subtype_val.comp ℓ.continuous⟩ hℓ
  let H : unitInterval × Circle → Space := fun q =>
    (1 - (q.1 : ℝ)) • p q.2 + (q.1 : ℝ) • !₂[0, 0, 1]
  have hH : Continuous H := by fun_prop
  have hoff : ∀ q, K b (leafPlace b (H q)) ∉ range c := by
    rintro q ⟨t, ht⟩
    obtain ⟨v, hv, e⟩ := exists_flatPart (hcf t)
    have h2 := congrArg (fun w : Space => w 2) (he.injective (e.trans ht) : v = H q)
    have hq : (q.1 : ℝ) = 0 := by simpa [H, hv.1, (hp q.2).1.1] using h2.symm
    refine (ℓ q.2).2 ⟨t, (ht.trans ?_).trans (hp q.2).2⟩
    simp [H, hq]
  refine (Knot.loopLinking_eq_of_homotopic hc hcp
    (ℓ' := ContinuousMap.const Circle ⟨_, hoff (1, 1)⟩)
    ⟨⟨⟨fun q => ⟨K b (leafPlace b (H q)), hoff q⟩, (he.continuous.comp hH).subtype_mk _⟩,
      fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩).trans
        (Circle.degree_const (Knot.solidAngleCircle hc hcp ⟨_, hoff (1, 1)⟩))
  · simpa [H] using (hp z).2
  · simp [H]

/-- The ovals in the piece of a new leaf form a smooth family. -/
theorem contDiff_leafOval :
    ContDiff ℝ 2 fun q : ℝ × ℝ => K b (leafPlace b (leafOval b q.1 (Circle.exp q.2))) := by
  have hH : ContDiff ℝ 2 fun q : ℝ × ℝ => ovalHeight (Complex.exp (q.2 * Complex.I)) :=
    (contDiff_ovalHeight.of_le ENat.LEInfty.out).comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  refine (((contMDiffOn_univ.1 (hK.isPositiveEmbeddingOn b).2.1).contDiff.comp
    (contDiff_leafPlace b)).of_le ENat.LEInfty.out).comp (contDiff_euclidean.2 fun i => ?_)
  cases b <;> fin_cases i <;> simp [leafOval] <;> fun_prop

/-- The loop in the piece of a new leaf is a smooth curve. -/
theorem contDiff_cutLoop : ContDiff ℝ 1 fun t : ℝ => cutLoop K b (Circle.exp t) := by
  simpa [Function.comp_def, leafOval_zero] using ((contDiff_leafOval hK b).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 fun t : ℝ => ((0 : ℝ), t))).of_le one_le_two

end Chart

section Split

variable {τ σ : Bool → Circle × ℂ → Space} {φ : Space → Space} {B : Set Space}
  (h : IsEdgeSplit K τ σ φ B)

include h

/-- The cores of the new leaves are moved ovals. -/
theorem coreCircle_eq_range (b : Bool) :
    coreCircle (τ b) = range fun z => K b (cutOval false b z) := by
  rw [(h.core_plane b).1, ← range_cutOval, ← range_comp]
  rfl

/-- The moved ovals which close the halves of the edge do not meet the new cores. -/
theorem cutOval_notMem_coreCircle (b c : Bool) (z : Circle) :
    K b (cutOval true (!b) z) ∉ coreCircle (τ c) := by
  have hK := h.isEdgeCut
  rcases eq_or_ne c b with rfl | hcb
  · rw [coreCircle_eq_range h]
    rintro ⟨w, hw⟩
    cases c
    · exact (linkingIntegral_cutOval true false).1 z w (hK.injective _ hw).symm
    · exact (linkingIntegral_cutOval false true).1 w z (hK.injective _ hw)
  · obtain rfl := Bool.eq_not_of_ne hcb
    rintro ⟨w, hw⟩
    refine disjoint_left.1 (hK.disjoint_not b) (mem_image_of_mem _ (Or.inl (mem_iUnion.2
      ⟨b, cutOval_mem_slab b z⟩))) (cutPlane_subset (!b) ?_)
    rw [← hw]
    exact_mod_cast (h.core_plane (!b)).2 w 0

/-- Surgery carries the moved ovals back to the ovals of the edge. -/
theorem exists_image_cutOval (b : Bool) : ∃ v : C(Circle, Circle), Circle.degree v = 1 ∧
    ∀ z, cutOval true (!b) (v z) = φ (K b (cutOval true (!b) z)) := by
  have hK := h.isEdgeCut
  have hfix : ∀ q ∈ edgeTurn b '' joint, φ (K b q) = q := fun q hq => by
    rw [hK.fix_joint b hq]
    exact h.eq_self q fun hB => disjoint_left.1 (h.disjoint_joint b) hB hq
  obtain ⟨v, hv⟩ := exists_circleMap (continuous_cutOval true (!b)) (injective_cutOval true (!b))
    (f := fun z => φ (K b (cutOval true (!b) z))) (p := fun z w => w ≠ -z)
    (h.gluing.contMDiffOn.continuousOn.comp_continuous
      ((isOpenEmbedding_of_isPositiveEmbeddingOn (hK.isPositiveEmbeddingOn b)).continuous.comp
        (continuous_cutOval true (!b))) fun z hm => by
          obtain ⟨c, hc⟩ := mem_iUnion.1 hm
          exact cutOval_notMem_coreCircle h b c z hc) fun z => by
      rcases le_or_gt 4 (edgeAbscissa b z) with hz | hz
      · exact ⟨z, (hfix _ (cutOval_mem_joint hz)).symm, fun e => z.coe_ne_zero
          (self_eq_neg.1 (congrArg (fun w : Circle => (w : ℂ)) e))⟩
      · obtain ⟨p, hp, hpz, e⟩ := exists_mem_hairpin hz.le
        obtain ⟨q, hq, hqp⟩ := (h.moved b).1.subset
          (mem_image_of_mem φ (mem_image_of_mem (K b) (mem_image_of_mem (edgeTurn b) hp)))
        have hq4 : q 0 < 4 := by
          by_contra hq4
          have hqs := (hairpin_subset_leafRegion hq).1
          have hqj := mem_image_of_mem (edgeTurn b) (show q ∈ joint from
            ⟨⟨not_lt.1 hq4, hqs.1.2⟩, hqs.2⟩)
          have hpq := h.gluing.injOn (fun hm => ?_) (fun hm => ?_) ((hfix _ hqj).trans hqp)
          · obtain rfl := edgeTurn_injective b (hK.injective b hpq)
            exact hq4 (hpz.trans_lt hz)
          · obtain ⟨c, hc⟩ := mem_iUnion.1 hm
            rw [hK.fix_joint b hqj] at hc
            exact disjoint_left.1 (h.disjoint_joint b)
              (h.range_subset c (Canon.coreCircle_subset_range _ hc)) hqj
          · obtain ⟨c, hc⟩ := mem_iUnion.1 hm
            exact cutOval_notMem_coreCircle h b c z (e ▸ hc)
        obtain ⟨w, hwq, hw⟩ := exists_cutOval_eq b hq hq4.le
        refine ⟨w, hw.trans (hqp.trans (by rw [e])), ?_⟩
        rintro rfl
        have h2 : edgeAbscissa b (-z) = 10 - edgeAbscissa b z := by
          simp [edgeAbscissa]
          ring
        linarith
  exact ⟨v, degree_eq_one_of_ne_neg fun z => (hv z).2, fun z => (hv z).1⟩

/-- The new core and the moved oval on one side of the edge have linking number `-1`. -/
theorem linkingIntegral_core_cutOval (b : Bool) :
    Knot.linkingIntegral (fun t => K b (cutOval false b (Circle.exp t)))
      (fun t => K b (cutOval true (!b) (Circle.exp t))) = -(4 * Real.pi) := by
  have hper : ∀ {k : Circle → Space}, Function.Periodic (fun t => k (Circle.exp t)) (2 * Real.pi) :=
    fun {k} t => congrArg k (Circle.periodic_exp t)
  obtain ⟨hne, hI⟩ : (∀ z w, cutOval false b z ≠ cutOval true (!b) w) ∧
      Knot.linkingIntegral (fun t => cutOval false b (Circle.exp t))
        (fun t => cutOval true (!b) (Circle.exp t)) = -(4 * Real.pi) := by
    cases b
    · obtain ⟨hne, hI⟩ := linkingIntegral_cutOval true false
      exact ⟨fun z w e => hne w z e.symm, (Knot.linkingIntegral_symm
        ((contDiff_cutOval _ _).of_le one_le_two) ((contDiff_cutOval _ _).of_le one_le_two)
          fun s t e => hne _ _ e.symm).trans hI⟩
    · exact linkingIntegral_cutOval false true
  exact (linkingIntegral_comp_of_isPositiveEmbeddingOn (h.isEdgeCut.isPositiveEmbeddingOn b)
    (contDiff_cutOval _ _) (contDiff_cutOval _ _) hper hper fun s t => hne _ _).trans hI

/-- **The two new cores have linking number one.** -/
theorem linkingIntegral_core :
    Knot.linkingIntegral (fun t => K true (cutOval false true (Circle.exp t)))
      (fun t => K false (cutOval false false (Circle.exp t))) = 4 * Real.pi := by
  have hK := h.isEdgeCut
  have hKc := fun b =>
    (isOpenEmbedding_of_isPositiveEmbeddingOn (hK.isPositiveEmbeddingOn b)).continuous
  have hoval := continuous_cutOval
  have hcont : ∀ b c c', Continuous fun z => K b (cutOval c c' z) := fun b c c' =>
    (hKc b).comp (hoval c c')
  have hs : ∀ b c c', ContDiff ℝ 1 fun t : ℝ => K b (cutOval c c' (Circle.exp t)) := fun b c c' =>
    ((contMDiffOn_univ.1 (hK.isPositiveEmbeddingOn b).2.1).contDiff.of_le ENat.LEInfty.out).comp
      ((contDiff_cutOval c c').of_le one_le_two)
  have hcore : ∀ b z, K b (cutOval false b z) ∈ coreCircle (τ b) := fun b z => by
    rw [coreCircle_eq_range h]
    exact mem_range_self z
  have hplane : ∀ b z (t : ℝ), τ b (z, t) ∈ cutPlane K b := fun b => (h.core_plane b).2
  have hflat : ∀ b, coreCircle (τ b) ⊆ cutPlane K b := fun b => by
    rintro _ ⟨z, rfl⟩
    exact_mod_cast hplane b z 0
  have hA : ∀ b z, K b (cutOval true (!b) z) ∈ (⋃ b, coreCircle (τ b))ᶜ := fun b z hm => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    exact cutOval_notMem_coreCircle h b c z hc
  have hslab : ∀ b z, cutOval true (!b) z ∈ edgeRegion := fun b z =>
    mem_iUnion.2 ⟨b, cutOval_mem_slab b z⟩
  -- the moved oval at `true` bounds a disc in its piece
  have hE : ∀ s : unitInterval, ∀ z, K true ((s : ℝ) • cutOval true false z) ∈
      (coreCircle (τ false) ∪ range fun z => K false (cutOval true true z))ᶜ := fun s z hm =>
    disjoint_left.1 hK.disjoint (union_subset ((hflat false).trans (cutPlane_subset false))
      (range_subset_iff.2 fun z => mem_image_of_mem _ (Or.inl (hslab false z))) hm)
        (mem_image_of_mem _ (Or.inl (edgeRegion_props.2.1.smul_mem (hslab true z) s.2.1 s.2.2)))
  have hE1 : ∀ z, K true (cutOval true false z) ∈
      (coreCircle (τ false) ∪ range fun z => K false (cutOval true true z))ᶜ := fun z => by
    simpa using hE 1 z
  have key := linkingIntegral_gluing_mul h.gluing (fun b => hcont b false b) (fun b => hs b false b)
    hcore (fun hp E hEτ => loopLinking_eq_zero_of_cutPlane hK false _ hp
      (fun t => hflat _ (hcore _ _)) E fun z => by
        simpa [hEτ] using hplane false z (1 / 2))
    ⟨fun z => ⟨K false (cutOval true true z), hA false z⟩, (hcont _ _ _).subtype_mk _⟩ (hs _ _ _)
    ⟨fun z => ⟨K true (cutOval true false z), hE1 z⟩, (hcont _ _ _).subtype_mk hE1⟩
    (y := ⟨K true 0, by simpa using hE 0 1⟩)
    ⟨⟨⟨fun q => ⟨_, hE (unitInterval.symm q.1) q.2⟩, ((hKc true).comp (by fun_prop)).subtype_mk _⟩,
      fun z => Subtype.ext (by simp), fun z => Subtype.ext (by simp)⟩⟩
    (cutOval_notMem_coreCircle h true true) (hs _ _ _)
  -- surgery carries the moved ovals to those of the edge
  obtain ⟨hne, hI⟩ := linkingIntegral_cutOval true true
  obtain ⟨v, hv, hv'⟩ := exists_image_cutOval h false
  obtain ⟨w, hw, hw'⟩ := exists_image_cutOval h true
  have hφ := fun b => ((contMDiffOn_iff_contDiffOn.1 h.gluing.contMDiffOn).of_le
    ENat.LEInfty.out).comp_contDiff (hs b true (!b)) fun t => hA b _
  have himg := linkingIntegral_comp_circleMap (hoval true true) (hoval true false)
    ((contDiff_cutOval _ _).of_le one_le_two) (hφ false) ((contDiff_cutOval _ _).of_le one_le_two)
    (hφ true) hne v w hv' hw'
  rw [hI, hv, hw, Int.cast_one, one_mul, one_mul] at himg
  have e := (congrArg (· * _) himg).symm.trans (key.trans (congrArg Neg.neg (congrArg₂ (· * ·)
    (linkingIntegral_core_cutOval h false) (linkingIntegral_core_cutOval h true))))
  rw [← Knot.linkingIntegral_symm (hs false false false) (hs true false true) fun s t e =>
    disjoint_left.1 hK.disjoint (cutPlane_subset false (hflat _ (hcore false _)))
      (e ▸ cutPlane_subset true (hflat _ (hcore true _)))]
  exact mul_left_cancel₀ (neg_ne_zero.2 (by positivity : 4 * Real.pi ≠ 0)) (e.trans (by ring))

/-- **The two loops at a cut edge have linking number one.** -/
theorem linkingIntegral_cutLoop :
    Knot.linkingIntegral (fun t => cutLoop K true (Circle.exp t))
      (fun t => cutLoop K false (Circle.exp t)) = 4 * Real.pi := by
  have hK := h.isEdgeCut
  let g : Bool → ℝ → ℝ → Space := fun b v s => K b (leafPlace b (leafOval b v (Circle.exp s)))
  have hgp : ∀ b v, Function.Periodic (g b v) (2 * Real.pi) := fun b v s =>
    congrArg (fun z => K b (leafPlace b (leafOval b v z))) (Circle.periodic_exp s)
  have hne : ∀ v ∈ uIcc (0 : ℝ) 1, ∀ s t, g true v s ≠ g false v t := fun v hv s t e => by
    have hm : ∀ b t, g b v t ∈ K b '' cutDomain b Constituent.leaf.region := fun b t =>
      mem_image_of_mem _ (leafPlace_mem_cutDomain
        (leafOval_mem b (by rwa [uIcc_of_le zero_le_one] at hv) _))
    exact disjoint_left.1 hK.disjoint (hm false t) (e ▸ hm true s)
  have h0 : ∀ b, g b 0 = fun t => cutLoop K b (Circle.exp t) := fun b =>
    funext fun t => leafOval_zero b _
  have h1 : g true 1 = fun t => K true (cutOval false true (Circle.exp t)) := by
    funext t
    refine congrArg (K true) ?_
    ext i
    fin_cases i <;> simp [leafOval, cutOval, drawIn, leafPlace, edgeTurn, joinMap]
    ring
  have h2 : (fun t => g false 1 (t + Real.pi)) =
      fun t => K false (cutOval false false (Circle.exp t)) := by
    funext t
    refine congrArg (K false) ?_
    ext i
    fin_cases i <;> simp [leafOval, cutOval, drawIn, leafPlace, edgeTurn, joinMap]
    · ring
    · rw [ovalHeight, ovalHeight, ← ovalFactor_symm, Complex.neg_re, Complex.neg_im]
      ring_nf
  rw [← h0, ← h0, Knot.linkingIntegral_eq_of_disjoint_on_uIcc (contDiff_leafOval hK true)
    (contDiff_leafOval hK false) (hgp true) (hgp false) hne,
    ← Knot.linkingIntegral_comp_add (hgp true 1) (hgp false 1) 0 Real.pi, h2]
  simp only [add_zero, h1]
  exact linkingIntegral_core h

/-- The two loops at a cut edge link in every copy of space: each is minus the meridian of the other
one. -/
theorem linksWith_cutLoop : LinksWith (cutLoop K) (-1) :=
  linksWith_of_linkingIntegral (contDiff_cutLoop h.isEdgeCut) (fun z z' e =>
    disjoint_left.1 h.isEdgeCut.disjoint (cutLoop_mem false z') (e ▸ cutLoop_mem true z))
      ((linkingIntegral_cutLoop h).trans (by simp))

/-- The two loops at a cut edge link with some sign in every copy of space. -/
theorem exists_linksWith_cutLoop : ∃ ε : ℤˣ, LinksWith (cutLoop K) ε := ⟨_, linksWith_cutLoop h⟩

end Split

end FurtherTheorems.LMOFunctor

end
