/-
The quaternions over the flat bundle of the empty web off the arc.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Bundle

/-!
# The quaternions off the arc

Five regions of pairs off the pairs of positive reals carry branches of the two square roots.  A
point of a chart and a region give the quaternion of the signs against the branches, times a fixed
quaternion of the half planes of the pair.  The quotients of two of these lie over the changes of
frames and are locally constant off the arc.

## Main definitions

* `GaugeAnalysis.EmptyWebFlat.arcLift`: the lift off the arc.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas FarTopology.Excision.ParallelFrame

noncomputable section

namespace GaugeAnalysis.EmptyWebFlat

/-- Whether the branch of a region on a component is the principal one. -/
def usesMain : Fin 5 → Bool → Bool
  | 0, _ => false
  | 1, k => k
  | 2, k => !k
  | 3, _ => true
  | 4, _ => true

/-- The branch of a square root. -/
def branch (b : Bool) (z : ℂ) : ℂ := if b then mainRoot z else upperRoot z

/-- Where a branch is continuous. -/
def branchDomain (b : Bool) : Set ℂ := {z | (if b then z else -z) ∈ Complex.slitPlane}

/-- The five regions: two of them contain a half of the neighbourhood of the positive pairs. -/
def regionSet (m : Fin 5) : Set (ℂ × ℂ) :=
  {v | v.1 ∈ branchDomain (usesMain m false) ∧ v.2 ∈ branchDomain (usesMain m true) ∧
    (m = 3 → v.1.im ≠ 0 ∨ 0 < v.2.im) ∧ (m = 4 → v.1.im ≠ 0 ∨ v.2.im < 0)}

/-- The quaternion of a region in the half planes given by two signs. -/
def frameSign (m : Fin 5) (a b : Bool) : ℍ[ℝ] :=
  (if m = 4 ∧ a then -1 else 1) * kleinLift (usesMain m false && a) (usesMain m true && b)

/-- The change between the quaternions of two regions. -/
def frameChange (m n : Fin 5) (a b : Bool) : ℍ[ℝ] := frameSign n a b * star (frameSign m a b)

/-- The sign of a half plane. -/
def lowerHalf (z : ℂ) : Bool := decide (z.im < 0)

/-- The signs of the roots at a point against the branches of a region. -/
def rootSign (r : ℝ) (m : Fin 5) (i : Bool × Bool) (x : E3) (k : Bool) : Bool :=
  opposite (entry k (rootPair i x))
    (branch (usesMain m k) (entry k (linkPair r (coverPoint r i x))))

/-- The quaternion of a point of a chart in a region. -/
def regionFrame (r : ℝ) (m : Fin 5) (i : Bool × Bool) (x : E3) : ℍ[ℝ] :=
  kleinLift (rootSign r m i x false) (rootSign r m i x true) *
    frameSign m (lowerHalf (linkPair r (coverPoint r i x)).1)
      (lowerHalf (linkPair r (coverPoint r i x)).2)

variable {r : ℝ} {i j : Bool × Bool} {m n : Fin 5}

theorem isOpen_branchDomain (b : Bool) : IsOpen (branchDomain b) :=
  Complex.isOpen_slitPlane.preimage (by cases b <;> simp <;> fun_prop)

theorem isOpen_regionSet (m : Fin 5) : IsOpen (regionSet m) := by
  have h1 : Continuous fun v : ℂ × ℂ => v.1.im := Complex.continuous_im.comp continuous_fst
  have h2 : Continuous fun v : ℂ × ℂ => v.2.im := Complex.continuous_im.comp continuous_snd
  refine ((isOpen_branchDomain _).preimage continuous_fst).inter
    (((isOpen_branchDomain _).preimage continuous_snd).inter (IsOpen.inter ?_ ?_))
  · show IsOpen {v : ℂ × ℂ | m = 3 → v.1.im ≠ 0 ∨ 0 < v.2.im}
    simp only [imp_iff_not_or]
    exact isOpen_const.union ((isOpen_ne_fun h1 continuous_const).union
      (isOpen_lt continuous_const h2))
  · show IsOpen {v : ℂ × ℂ | m = 4 → v.1.im ≠ 0 ∨ v.2.im < 0}
    simp only [imp_iff_not_or]
    exact isOpen_const.union ((isOpen_ne_fun h1 continuous_const).union
      (isOpen_lt h2 continuous_const))

theorem branch_sq (b : Bool) (z : ℂ) : branch b z ^ 2 = z := by
  cases b
  · exact upperRoot_sq z
  · exact mainRoot_sq z

theorem continuousAt_branch {b : Bool} {z : ℂ} (h : z ∈ branchDomain b) :
    ContinuousAt (branch b) z := by
  cases b
  · exact continuousAt_upperRoot h
  · exact continuousAt_mainRoot h

open Classical in
/-- The sign of a branch against the branch that is upper off the positive reals. -/
theorem opposite_branch {b : Bool} {z : ℂ} (h : z ∈ branchDomain b) :
    opposite (branch b z) (if -z ∈ Complex.slitPlane then upperRoot z else mainRoot z) =
      (b && lowerHalf z) := by
  cases b
  · rw [if_pos (show -z ∈ Complex.slitPlane from h)]
    exact opposite_self _
  · rw [Bool.true_and]
    have h' : z ∈ Complex.slitPlane := h
    by_cases hz : z.im = 0
    · have hre : 0 < z.re := h'.resolve_right (not_not.2 hz)
      rw [if_neg fun e => ?_]
      · simp [branch, opposite_self, lowerHalf, hz]
      · rcases e with e | e
        · simp at e
          linarith
        · simp [hz] at e
    · rw [if_pos (show -z ∈ Complex.slitPlane from Or.inr (by simpa using hz))]
      exact opposite_mainRoot_upperRoot hz

theorem norm_frameSign (m : Fin 5) (a b : Bool) : ‖frameSign m a b‖ = 1 := by
  rw [frameSign, norm_mul, norm_kleinLift, mul_one]
  split_ifs <;> simp

theorem liftsRotation_frameSign (m : Fin 5) (a b : Bool) :
    LiftsRotation (frameSign m a b) (kleinTurn (usesMain m false && a) (usesMain m true && b)) := by
  rw [frameSign]
  split_ifs
  · rw [neg_one_mul]
    exact liftsRotation_neg (liftsRotation_kleinLift _ _)
  · rw [one_mul]
    exact liftsRotation_kleinLift _ _

/-- Where two regions meet on a real first component their change does not see its half plane. -/
theorem frameChange_eq_left {v : ℂ × ℂ} (hm : v ∈ regionSet m) (hn : v ∈ regionSet n)
    (hmn : m ≠ n) (h1 : v.1.im = 0) (h2 : v.2.im ≠ 0) (a : Bool) :
    frameChange m n a (lowerHalf v.2) = frameChange m n false (lowerHalf v.2) := by
  simp only [regionSet, branchDomain, Complex.mem_slitPlane_iff, mem_ofPred_eq] at hm hn
  cases a
  · rfl
  rcases lt_or_gt_of_ne h2 with h | h
  · rw [show lowerHalf v.2 = true from decide_eq_true h]
    fin_cases m <;> fin_cases n <;>
      simp [usesMain, h1, h, h2, h.not_gt] at hm hn hmn <;>
      first
      | linarith
      | (refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
          simp [frameChange, frameSign, usesMain, kleinLift_apply, Quaternion.re_mul,
            Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul])
  · rw [show lowerHalf v.2 = false from decide_eq_false (not_lt.2 h.le)]
    fin_cases m <;> fin_cases n <;>
      simp [usesMain, h1, h, h2, h.not_gt] at hm hn hmn <;>
      first
      | linarith
      | (refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
          simp [frameChange, frameSign, usesMain, kleinLift_apply, Quaternion.re_mul,
            Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul])

/-- Where two regions meet on a real second component their change does not see its half plane. -/
theorem frameChange_eq_right {v : ℂ × ℂ} (hm : v ∈ regionSet m) (hn : v ∈ regionSet n)
    (hmn : m ≠ n) (h1 : v.1.im ≠ 0) (h2 : v.2.im = 0) (a b : Bool) :
    frameChange m n a b = frameChange m n a false := by
  simp only [regionSet, branchDomain, Complex.mem_slitPlane_iff, mem_ofPred_eq] at hm hn
  cases b
  · rfl
  fin_cases m <;> fin_cases n <;>
    simp [usesMain, h1, h2] at hm hn hmn <;>
    first
    | linarith
    | (cases a <;> refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
        simp [frameChange, frameSign, usesMain, kleinLift_apply, Quaternion.re_mul,
          Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul])

/-- Where two regions meet their change does not see the half plane across a real component. -/
theorem frameChange_eq {v : ℂ × ℂ} (hm : v ∈ regionSet m) (hn : v ∈ regionSet n) {a b : Bool}
    (ha : v.1.im ≠ 0 → a = lowerHalf v.1) (hb : v.2.im ≠ 0 → b = lowerHalf v.2) :
    frameChange m n a b = frameChange m n (lowerHalf v.1) (lowerHalf v.2) := by
  by_cases hmn : m = n
  · subst hmn
    simp only [frameChange]
    rw [(unit_mul_star (norm_frameSign m _ _)).1, (unit_mul_star (norm_frameSign m _ _)).1]
  have hfalse : ∀ z : ℂ, z.im = 0 → lowerHalf z = false := fun z h => by simp [lowerHalf, h]
  by_cases h1 : v.1.im = 0
  · by_cases h2 : v.2.im = 0
    · exfalso
      simp only [regionSet, branchDomain, Complex.mem_slitPlane_iff, mem_ofPred_eq] at hm hn
      fin_cases m <;> fin_cases n <;> simp [usesMain, h1, h2] at hm hn hmn <;> linarith
    · rw [hb h2, hfalse _ h1, frameChange_eq_left hm hn hmn h1 h2]
  · by_cases h2 : v.2.im = 0
    · rw [ha h1, hfalse _ h2, frameChange_eq_right hm hn hmn h1 h2]
    · rw [ha h1, hb h2]

theorem linkPair_coverPoint (hr : 0 < r) (i : Bool × Bool) (x : E3) :
    linkPair r (coverPoint r i x) =
      rayTime r (squares (rootPair i x)) • squares (rootPair i x) :=
  linkPair_rayPoint hr (squares_rootPair_ne_zero i x)

/-- A root at a regular point and a branch at its pair are on one ray. -/
theorem sameRay_branch (hr : 0 < r) {x : E3} (hx : IsFree ({1, 2} : Finset (Fin 3)) x) (k : Bool)
    {z : ℂ} (hz : z ^ 2 = entry k (linkPair r (coverPoint r i x))) :
    SameRay z (entry k (rootPair i x)) := by
  have hτ := rayTime_pos hr (squares_rootPair_ne_zero i x)
  rw [linkPair_coverPoint hr, entry_smul, entry_squares] at hz
  refine ⟨fun h => ?_, entry_ne_zero i hx k, _, hτ, hz⟩
  rw [h, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at hz
  exact hz.elim (Complex.ofReal_ne_zero.2 hτ.ne') (pow_ne_zero 2 (entry_ne_zero i hx k))

open Classical in
/-- The branch off the positive reals where there is one, at a point of the sphere. -/
def referenceRoot (r : ℝ) (k : Bool) (p : ThreeSphere) : ℂ :=
  if -entry k (linkPair r p) ∈ Complex.slitPlane then upperRoot (entry k (linkPair r p))
  else mainRoot (entry k (linkPair r p))

theorem referenceRoot_sq (r : ℝ) (k : Bool) (p : ThreeSphere) :
    referenceRoot r k p ^ 2 = entry k (linkPair r p) := by
  unfold referenceRoot
  split_ifs
  · exact upperRoot_sq _
  · exact mainRoot_sq _

theorem mem_branchDomain_entry {v : ℂ × ℂ} (h : v ∈ regionSet m) (k : Bool) :
    entry k v ∈ branchDomain (usesMain m k) := by
  cases k
  · exact h.1
  · exact h.2.1

/-- The quaternion of a point lies over the signs of the roots against the reference roots. -/
theorem liftsRotation_regionFrame (hr : 0 < r) {x : E3}
    (hx : IsFree ({1, 2} : Finset (Fin 3)) x)
    (hm : linkPair r (coverPoint r i x) ∈ regionSet m) :
    LiftsRotation (regionFrame r m i x)
      (kleinTurn (opposite (entry false (rootPair i x)) (referenceRoot r false (coverPoint r i x)))
        (opposite (entry true (rootPair i x)) (referenceRoot r true (coverPoint r i x)))) := by
  have h := lifts_mul (liftsRotation_kleinLift (rootSign r m i x false) (rootSign r m i x true))
    (liftsRotation_frameSign m (lowerHalf (linkPair r (coverPoint r i x)).1)
      (lowerHalf (linkPair r (coverPoint r i x)).2))
  have key : ∀ k, opposite (entry k (rootPair i x)) (referenceRoot r k (coverPoint r i x)) =
      Bool.xor (rootSign r m i x k)
        (usesMain m k && lowerHalf (entry k (linkPair r (coverPoint r i x)))) := fun k => by
    rw [← opposite_branch (mem_branchDomain_entry hm k)]
    exact opposite_trans (sameRay_branch hr hx k (branch_sq _ _)).symm
      ((sameRay_branch hr hx k (branch_sq _ _)).trans
        (sameRay_branch hr hx k (referenceRoot_sq r k _)).symm)
  rw [kleinTurn_mul] at h
  rw [key false, key true]
  exact h

/-- The quotients lie over the changes of frames. -/
theorem liftsRotation_regionFrame_mul (hr : 0 < r) {x y : E3}
    (hx : IsFree ({1, 2} : Finset (Fin 3)) x) (hy : IsFree ({1, 2} : Finset (Fin 3)) y)
    (hm : linkPair r (coverPoint r i x) ∈ regionSet m)
    (hn : linkPair r (coverPoint r j y) ∈ regionSet n)
    (h : coverPoint r i x = coverPoint r j y) :
    LiftsRotation (regionFrame r n j y * star (regionFrame r m i x)) (frameTurn i j x y) := by
  have h' := lifts_mul (liftsRotation_regionFrame hr hy hn)
    (lifts_star (liftsRotation_regionFrame hr hx hm)).1
  rw [star_kleinTurn, kleinTurn_mul, ← h] at h'
  have key : ∀ k, opposite (entry k (rootPair j y)) (entry k (rootPair i x)) =
      Bool.xor (opposite (entry k (rootPair j y)) (referenceRoot r k (coverPoint r i x)))
        (opposite (entry k (rootPair i x)) (referenceRoot r k (coverPoint r i x))) := fun k => by
    rw [opposite_comm (entry k (rootPair i x)) (referenceRoot r k _)]
    exact opposite_trans (sameRay_branch hr hy k (h ▸ referenceRoot_sq r k _)).symm
      (sameRay_branch hr hx k (referenceRoot_sq r k _))
  rw [← key false, ← key true] at h'
  exact h'

theorem norm_regionFrame (r : ℝ) (m : Fin 5) (i : Bool × Bool) (x : E3) :
    ‖regionFrame r m i x‖ = 1 := by
  rw [regionFrame, norm_mul, norm_kleinLift, norm_frameSign, one_mul]

theorem eventually_rootSign (hr : 0 < r) {x : E3} (hx : IsFree ({1, 2} : Finset (Fin 3)) x)
    (hm : linkPair r (coverPoint r i x) ∈ regionSet m) (k : Bool) :
    ∀ᶠ x' in 𝓝 x, rootSign r m i x' k = rootSign r m i x k :=
  eventually_opposite_eq (continuous_entry_rootPair i k).continuousAt
    (ContinuousAt.comp (g := branch (usesMain m k))
      (f := fun x' => entry k (linkPair r (coverPoint r i x' : Four)))
      (continuousAt_branch (mem_branchDomain_entry hm k))
      ((continuous_entry k).comp ((contDiff_linkPair r).continuous.comp
        (contDiff_coe_coverPoint hr i).continuous)).continuousAt)
    (sameRay_branch hr hx k (branch_sq _ _)).symm

theorem eventually_lowerHalf {X : Type*} [TopologicalSpace X] {f : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (h : (f x).im ≠ 0) :
    ∀ᶠ x' in 𝓝 x, lowerHalf (f x') = lowerHalf (f x) := by
  have hc : ContinuousAt (fun x' => (f x').im) x := Complex.continuous_im.continuousAt.comp hf
  rcases lt_or_gt_of_ne h with h0 | h0
  · filter_upwards [hc.eventually (eventually_lt_nhds h0)] with x' h'
    exact (decide_eq_true h').trans (decide_eq_true h0).symm
  · filter_upwards [hc.eventually (eventually_gt_nhds h0)] with x' h'
    exact (decide_eq_false (not_lt.2 h'.le)).trans (decide_eq_false (not_lt.2 h0.le)).symm

/-! ### The lift -/

/-- The regular part of the marked ball off the arc. -/
def offArc (r : ℝ) : Set ThreeSphere := markedBall r \ (sharpSet Web.empty r ∪ hopfArc r)

/-- The points of a chart over a region off the arc. -/
def pieceSet (r : ℝ) (i : Bool × Bool) (m : Fin 5) : Set E3 :=
  {x | (x ∈ band i ∧ IsFree ({1, 2} : Finset (Fin 3)) x) ∧
    coverPoint r i x ∈ offArc r ∧ linkPair r (coverPoint r i x) ∈ regionSet m}

open Classical in
/-- The region of a piece. -/
def regionOf (r : ℝ) (p : (Bool × Bool) × Set E3) : Fin 5 :=
  if p.2 = pieceSet r p.1 3 then 3 else if p.2 = pieceSet r p.1 4 then 4
  else if h : ∃ m, p.2 = pieceSet r p.1 m then h.choose else 0

theorem pieceSet_regionOf {p : (Bool × Bool) × Set E3} (h : ∃ m, p.2 = pieceSet r p.1 m) :
    p.2 = pieceSet r p.1 (regionOf r p) := by
  unfold regionOf
  split_ifs with h3 h4
  · exact h3
  · exact h4
  · exact h.choose_spec

theorem isOpenEmbedding_fromInfinity : Topology.IsOpenEmbedding fromInfinity :=
  .of_continuous_injective_isOpenMap continuous_fromInfinity fromInfinity_injective fun U hU => by
    rw [← signedPoint_false, image_signedPoint]
    exact ((contDiffOn_coords _).continuousOn.isOpen_inter_preimage (isOpen_half _) hU).preimage
      continuous_subtype_val

theorem isOpen_markedBall (r : ℝ) : IsOpen (markedBall r) :=
  isOpenEmbedding_fromInfinity.isOpenMap _ Metric.isOpen_ball

theorem isClosed_sharpSet (hr : 0 < r) : IsClosed (sharpSet Web.empty r) := by
  have h : Continuous fun p : ThreeSphere => linkPair r (p : Four) :=
    (contDiff_linkPair r).continuous.comp continuous_subtype_val
  rw [show sharpSet Web.empty r = {p : ThreeSphere | (linkPair r (p : Four)).1 = 0} ∪
    {p : ThreeSphere | (linkPair r (p : Four)).2 = 0} from ext fun p => mem_sharpSet_iff hr p]
  exact (isClosed_eq (continuous_fst.comp h) continuous_const).union
    (isClosed_eq (continuous_snd.comp h) continuous_const)

theorem isClosed_hopfArc (r : ℝ) : IsClosed (hopfArc r) := by
  have hc : ∀ k : Fin 3, Continuous fun x : Space => x k := fun k => PiLp.continuous_apply 2 _ k
  have hsub : hopfSegment r ⊆ Metric.closedBall 0 (|r|) := by
    rintro x ⟨h1, h2, h3, h4⟩
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_space, h1, h2,
      sq_abs]
    nlinarith
  have hcl : IsClosed (hopfSegment r) := (isClosed_eq (hc 1) continuous_const).inter
    ((isClosed_eq (hc 2) continuous_const).inter
      ((isClosed_le continuous_const (hc 0)).inter (isClosed_le (hc 0) continuous_const)))
  exact (((isCompact_closedBall (0 : Space) |r|).of_isClosed_subset hcl hsub).image
    continuous_fromInfinity).isClosed

theorem isOpen_offArc (hr : 0 < r) : IsOpen (offArc r) :=
  (isOpen_markedBall r).sdiff ((isClosed_sharpSet hr).union (isClosed_hopfArc r))

theorem isOpen_pieceSet (hr : 0 < r) (i : Bool × Bool) (m : Fin 5) : IsOpen (pieceSet r i m) := by
  have hc : Continuous (coverPoint r i) := (contMDiff_coverPoint hr i).continuous
  exact (((bandMap hr i).open_source).inter (GaugeAnalysis.isOpen_setOf_isFree _)).inter
    (((isOpen_offArc hr).preimage hc).inter ((isOpen_regionSet m).preimage
      ((contDiff_linkPair r).continuous.comp (contDiff_coe_coverPoint hr i).continuous)))

/-- Off the arc each pair lies in a region. -/
theorem exists_regionSet (hr : 0 < r) {p : ThreeSphere} (hp : p ∈ offArc r) :
    ∃ m, linkPair r p ∈ regionSet m := by
  obtain ⟨⟨y, -, rfl⟩, hS⟩ := hp
  rw [mem_union, not_or] at hS
  have hne := (mem_sharpSet_iff hr _).not.1 hS.1
  push Not at hne
  set v := linkPair r (fromInfinity y : Four) with hv
  have hdom : ∀ z : ℂ, z ≠ 0 → ¬ (z.im = 0 ∧ 0 < z.re) → -z ∈ Complex.slitPlane := fun z hz h => by
    by_cases hi : z.im = 0
    · exact Or.inl (by
        have hre : z.re ≠ 0 := fun e => hz (Complex.ext e hi)
        have := lt_of_le_of_ne (not_lt.1 fun e => h ⟨hi, e⟩) hre
        simpa using this)
    · exact Or.inr (by simpa using hi)
  by_cases ha : v.1.im = 0 ∧ 0 < v.1.re
  · have hb : ¬ (v.2.im = 0 ∧ 0 < v.2.re) := by
      rintro ⟨hb, hb'⟩
      refine hS.2 ((mem_hopfArc_iff hr hS.1).2 ⟨?_, ?_, ha.2, hb'⟩)
      · have hk : (0 : ℝ) < 2 / ((1 + 3 * r ^ 2 / 64) * (1 + ‖y‖ ^ 2)) := by positivity
        rw [hv, linkPair_fromInfinity] at hb
        simpa [hk.ne', show (1 : ℝ) + 3 * r ^ 2 / 64 ≠ 0 by positivity, Complex.smul_im,
          -Complex.real_smul] using hb
      · have hk : (0 : ℝ) < 2 / ((1 + 3 * r ^ 2 / 64) * (1 + ‖y‖ ^ 2)) := by positivity
        have ha' := ha.1
        rw [hv, linkPair_fromInfinity] at ha'
        simpa [hk.ne', show (1 : ℝ) + 3 * r ^ 2 / 64 ≠ 0 by positivity, Complex.smul_im,
          -Complex.real_smul] using ha'
    exact ⟨2, Or.inl ha.2, hdom _ hne.2 hb, by simp, by simp⟩
  · by_cases hb : v.2.im = 0 ∧ 0 < v.2.re
    · exact ⟨1, hdom _ hne.1 ha, Or.inl hb.2, by simp, by simp⟩
    · exact ⟨0, hdom _ hne.1 ha, hdom _ hne.2 hb, by simp, by simp⟩

/-- Along a change of charts the quotient of two quaternions of regions is locally constant. -/
theorem eventually_regionFrame_mul (hr : 0 < r) {U : Set E3} {ψ : E3 → E3}
    (hl : (flatAtlas hr).IsLift i j U ψ) {x : E3} (hx : x ∈ U) (hxp : x ∈ pieceSet r i m)
    (hxq : ψ x ∈ pieceSet r j n) :
    ∀ᶠ x' in 𝓝 x, regionFrame r n j (ψ x') * star (regionFrame r m i x') =
      regionFrame r n j (ψ x) * star (regionFrame r m i x) := by
  have hψ : ContinuousAt ψ x := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hx)
  have hv : ContinuousAt (fun x' => linkPair r (coverPoint r i x' : Four)) x :=
    ((contDiff_linkPair r).continuous.comp (contDiff_coe_coverPoint hr i).continuous).continuousAt
  set v := linkPair r (coverPoint r i x : Four) with hvdef
  have hchart : coverPoint r j (ψ x) = coverPoint r i x := hl.2.2.2.2 x hx
  have e1 : ∀ᶠ x' in 𝓝 x, v.1.im ≠ 0 →
      lowerHalf (linkPair r (coverPoint r i x' : Four)).1 = lowerHalf v.1 := by
    by_cases h : v.1.im = 0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (eventually_lowerHalf (continuous_fst.continuousAt.comp hv) h).mono fun _ e _ => e
  have e2 : ∀ᶠ x' in 𝓝 x, v.2.im ≠ 0 →
      lowerHalf (linkPair r (coverPoint r i x' : Four)).2 = lowerHalf v.2 := by
    by_cases h : v.2.im = 0
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (eventually_lowerHalf (continuous_snd.continuousAt.comp hv) h).mono fun _ e _ => e
  filter_upwards [e1, e2, hl.1.mem_nhds hx, eventually_rootSign hr hxp.1.2 hxp.2.2 false,
    eventually_rootSign hr hxp.1.2 hxp.2.2 true,
    hψ.eventually (eventually_rootSign hr hxq.1.2 hxq.2.2 false),
    hψ.eventually (eventually_rootSign hr hxq.1.2 hxq.2.2 true)] with x' ha hb hU' h1 h2 h3 h4
  have hchart' : coverPoint r j (ψ x') = coverPoint r i x' := hl.2.2.2.2 x' hU'
  have key : ∀ a b c d : ℍ[ℝ], a * b * star (c * d) = a * (b * star d) * star c := by
    intro a b c d
    rw [star_mul]
    simp only [mul_assoc]
  simp only [regionFrame, hchart', hchart, h1, h2, h3, h4, key]
  have hF := frameChange_eq (m := m) (n := n) (v := v) hxp.2.2
    (by rw [hvdef, ← hchart]; exact hxq.2.2) ha hb
  simp only [frameChange] at hF
  rw [hF]

/-- Quotients of unit quaternions compose. -/
theorem mul_star_comp {a b c : ℍ[ℝ]} (hb : ‖b‖ = 1) :
    c * star b * (b * star a) = c * star a := by
  rw [mul_assoc, ← mul_assoc (star b), (unit_mul_star hb).2, one_mul]

/-- The lift off the arc. -/
def arcLift (hr : 0 < r) :
    SpinLift (flatBundle hr) (markedBall r \ (sharpSet Web.empty r ∪ hopfArc r)) where
  pieces := {p | ∃ m, p.2 = pieceSet r p.1 m}
  isOpen_piece p hp := by
    obtain ⟨m, hm⟩ := hp
    rw [hm]
    exact ⟨isOpen_pieceSet hr _ m, fun x hx => ⟨hx.1, hx.2.1⟩⟩
  exists_piece p hp := by
    obtain ⟨i, x, hx, rfl⟩ := exists_coverPoint hr p
    obtain ⟨m, hm⟩ := exists_regionSet hr hp
    refine ⟨(i, pieceSet r i m), ⟨m, rfl⟩, x, ⟨⟨hx, ?_⟩, hp, hm⟩, rfl⟩
    by_contra hf
    exact hp.2 (Or.inl ((coverPoint_mem_sharpSet_iff hr x).2 hf))
  lift p q x y := regionFrame r (regionOf r q) q.1 y * star (regionFrame r (regionOf r p) p.1 x)
  liftsRotation p hp q hq x hx y hy h := by
    rw [pieceSet_regionOf hp] at hx
    rw [pieceSet_regionOf hq] at hy
    exact liftsRotation_regionFrame_mul hr hx.1.2 hy.1.2 hx.2.2 hy.2.2 h
  lift_comp _ _ q _ _ _ _ _ y _ _ _ _ _ := mul_star_comp (norm_regionFrame r _ _ _)
  continuousOn_lift p hp q hq U ψ hl := by
    rintro x ⟨⟨hxU, hxp⟩, hxq⟩
    rw [pieceSet_regionOf hp] at hxp
    rw [pieceSet_regionOf hq] at hxq
    exact (continuousAt_const.congr_of_eventuallyEq
      (eventually_regionFrame_mul hr hl hxU hxp hxq)).continuousWithinAt

end GaugeAnalysis.EmptyWebFlat

end
