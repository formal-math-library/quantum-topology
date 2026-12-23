/-
An arc of a triangle that turns in front of a side.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Turn.Legs
import Canon.Lemmas.FurtherTheory.TriangleFrame.Turn.WallFrames
import Canon.Lemmas.Skein.SLnCut.FoldModel
import Canon.Lemmas.Skein.SLnCut.NearTurn
import Canon.Lemmas.Skein.SLnCut.WallRelations

/-!
# An arc that turns in front of a side

The arc of a face that turns in front of the side `b` joins the two other sides.  Outside the
half-ball at this side it runs along two legs that end there.  So the relation at a wall gives its
class in the stated skein module.

## Main definitions

* `FurtherTheory.TriangleFrame.turnWeb`: the turning arc.
* `FurtherTheory.TriangleFrame.legsWeb`: the two legs, with conjugate states on the side.

## Main results

* `FurtherTheory.TriangleFrame.isSimpleArc_turnWeb`: the first is a simple arc.
* `FurtherTheory.TriangleFrame.mk_turnWeb`: its class is a weighted sum of the classes of the legs.
-/

open scoped Manifold ContDiff Topology
open Set Module Real Surface Skein Skein.WebPicture Skein.RiseArcs

noncomputable section

namespace FurtherTheory.TriangleFrame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  [IsManifold I ∞ D] {o : Manifold.Orientation I D} {F E : Type*} {τ : IdealTriangulation D F E}
  {f : F} {g : EuclideanSpace ℝ (Fin 2) → D} {h : D → EuclideanSpace ℝ (Fin 2)} {b : Fin 3} {n : ℕ}

/-! ### Pieces of curves in front of a side -/

/-- The change of parameter runs through the interval. -/
theorem image_affineTime_eq_uIcc (lo hi : ℝ) : affineTime lo hi '' Icc 0 1 = uIcc lo hi := by
  rw [← segment_eq_uIcc, segment_eq_image']
  rfl

/-- The derivative of a curve after a change of parameter. -/
theorem hasDerivAt_affineTime {c : ℝ → ModelVec} (hc : ContDiff ℝ ∞ c) (lo hi r : ℝ) :
    HasDerivAt (fun r => c (affineTime lo hi r)) ((hi - lo) • deriv c (affineTime lo hi r)) r := by
  have h1 : HasDerivAt (affineTime lo hi) (hi - lo) r := by
    unfold affineTime
    simpa using ((hasDerivAt_id r).mul_const (hi - lo)).const_add lo
  exact (hc.differentiable (by simp) _).hasDerivAt.scomp r h1

/-- The framed points of a piece of a curve given in coordinates. -/
theorem IsFaceChart.framedPoints_affine (hg : IsFaceChart o τ f g h) {c : ℝ → ModelVec}
    (hc : ContDiff ℝ ∞ c) {lo hi σ l : ℝ} (hl : 0 < l) (hσ : hi - lo = l * σ)
    (hm : ∀ t ∈ uIcc lo hi, spread b (c t).1 ∈ planeToTriangle ⁻¹' idealTriangle) :
    framedPoints (verticalCurve I (fun r => g (spread b (c (affineTime lo hi r)).1))
        fun r => (c (affineTime lo hi r)).2) (Icc 0 1) =
      ⋃ t ∈ uIcc lo hi, upFrames I g b (c t) (σ • deriv c t) := by
  rw [hg.framedPoints_eq (c := fun r => c (affineTime lo hi r)) (uniqueDiffOn_Icc one_pos)
    (fun r _ => (hasDerivAt_affineTime hc lo hi r).hasDerivWithinAt) fun r hr =>
      hm _ (image_affineTime_eq_uIcc lo hi ▸ mem_image_of_mem _ hr),
    ← image_affineTime_eq_uIcc, biUnion_image]
  refine iUnion₂_congr fun r _ => ?_
  rw [hσ, mul_smul, upFrames_smul _ _ hl]

/-- A piece of a curve given in coordinates is the projection of an arc between two sides. -/
theorem isSideArc_spread {k l : Fin 3} {c : ℝ → ModelVec} (hc : ContDiff ℝ ∞ c) {lo hi : ℝ}
    (hlh : lo ≠ hi) (hinj : Function.Injective fun t => (c t).1) (hreg : ∀ t, (deriv c t).1 ≠ 0)
    (hy : ∀ t, |(c t).1 1| ≤ 1 / 2) (hx : ∀ r ∈ Icc (0 : ℝ) 1,
      0 ≤ (c (affineTime lo hi r)).1 0 ∧ (c (affineTime lo hi r)).1 0 ≤ 51 / 2)
    (hx' : ∀ r ∈ Ioo (0 : ℝ) 1,
      0 < (c (affineTime lo hi r)).1 0 ∧ (c (affineTime lo hi r)).1 0 < 51 / 2)
    (h0 : planeToTriangle (spread b (c lo).1) (k + 2) = 0)
    (h1 : planeToTriangle (spread b (c hi).1) (l + 2) = 0) :
    IsSideArc k l fun r => spread b (c (affineTime lo hi r)).1 := by
  have ha : ContDiff ℝ ∞ (affineTime lo hi) := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hd1 : ∀ r, HasDerivAt (fun r => (c (affineTime lo hi r)).1)
      ((hi - lo) • deriv c (affineTime lo hi r)).1 r := fun r => by
    have h := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_affineTime hc lo hi r)
    exact h
  have hd : ∀ r, HasDerivAt (fun r => spread b (c (affineTime lo hi r)).1)
      (spreadLinear b ((hi - lo) • deriv c (affineTime lo hi r)).1) r := fun r =>
    HasFDerivAt.comp_hasDerivAt (l := spread b) r (hasFDerivAt_spread b _) (hd1 r)
  have hlin : Function.Injective (spreadLinear b) := fun v w e => by
    refine spread_injective b ?_
    rw [spread_eq]
    exact congrArg (· + spread b 0) e
  refine ⟨((contDiff_spread b).comp (contDiff_fst.comp (hc.comp ha))).contDiffOn,
    fun r _ r' _ e => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, fun r hr i => ?_⟩
  · have e1 := hinj (spread_injective b e)
    simpa [affineTime, sub_eq_zero, hlh.symm] using e1
  · rw [(hd r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one r hr)]
    intro e
    have e1 := hlin (e.trans (map_zero _).symm)
    exact (smul_ne_zero (sub_ne_zero.2 hlh.symm) (hreg _)) e1
  · obtain ⟨h2, h3⟩ := hx r hr
    have h4 := hy (affineTime lo hi r)
    exact spread_mem h2 (by linarith) (by linarith) (by linarith)
  · simpa [affineTime] using h0
  · simpa [affineTime] using h1
  · obtain ⟨h2, h3⟩ := hx' r hr
    obtain ⟨h4, h5⟩ := abs_le.1 (hy (affineTime lo hi r))
    obtain ⟨e0, e1, e2⟩ := planeToTriangle_spread b (c (affineTime lo hi r)).1
    have hcases : ∀ b i : Fin 3, i = b ∨ i = b + 1 ∨ i = b + 2 := by decide
    rcases hcases b i with rfl | rfl | rfl <;> linarith

/-- The coordinates of the derivative of a curve. -/
theorem deriv_apply {c : ℝ → ModelVec} (hc : ContDiff ℝ ∞ c) (t : ℝ) (i : Fin 2) :
    (deriv c t).1 i = deriv (fun t => (c t).1 i) t := by
  have h := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt
  exact h.deriv.symm

/-! ### The turn and the legs -/

/-- The second coordinate of the turn in front of the wall. -/
theorem capNearPoint_one (t : ℝ) : (capNearPoint t).1 1 = WallTangle.turnY (-1 / 2) (1 / 2) t := by
  show smoothTransition ((t + 1) / 2) - 1 / 2 = -1 / 2 + (1 / 2 - -1 / 2) * _
  ring

/-- The turn in front of the wall is regular. -/
theorem deriv_capNearPoint_ne_zero (t : ℝ) : (deriv capNearPoint t).1 ≠ 0 := fun h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [deriv_apply contDiff_capNearPoint, capNearPoint_one] at h0 h1
  rcases eq_or_ne t 0 with rfl | ht
  · have h2 := RibbonGraphB.deriv_smoothTransition_pos (x := ((0 : ℝ) + 1) / 2)
      ⟨by norm_num, by norm_num⟩
    rw [WallTangle.deriv_turnY, PiLp.zero_apply] at h1
    linarith
  · exact (SLnCut.mul_deriv_turnProfile_pos ht).ne' (mul_eq_zero_of_right _ h0)

/-- The turn in front of the wall is injective. -/
theorem capNearPoint_fst_injective : Function.Injective fun t => (capNearPoint t).1 := by
  intro s t e
  refine SLnCut.eq_of_turnX_turnY (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e) ?_
  simpa only [capNearPoint_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e

/-- The turn up to a given distance from the wall. -/
theorem turnProfile_le_iff {t x : ℝ} (hx : 1 ≤ x) : (WallTangle.turnProfile t ≤ 1 + x ↔ |t| ≤ x) ∧
    (WallTangle.turnProfile t < 1 + x ↔ |t| < x) := by
  have habs : WallTangle.turnProfile |t| = WallTangle.turnProfile t := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [SLnCut.turnProfile_neg]
  have h0 : x ∈ Ici (0 : ℝ) := zero_le_one.trans hx
  rw [← habs, ← WallTangle.turnProfile_of_ge hx]
  exact ⟨SLnCut.strictMonoOn_turnProfile.le_iff_le (abs_nonneg t) h0,
    SLnCut.strictMonoOn_turnProfile.lt_iff_lt (abs_nonneg t) h0⟩

/-- The projection of the arc that turns in front of the side `b`. -/
def turnPath (b : Fin 3) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  spread b (capNearPoint (affineTime (49 / 2) (-49 / 2) r)).1

/-- The turning arc joins the two other sides. -/
theorem isSideArc_turnPath (b : Fin 3) : IsSideArc (b + 2) (b + 1) (turnPath b) := by
  have h1 : (capNearPoint (49 / 2)).1 0 = 51 / 2 := by
    show WallTangle.turnProfile _ = _
    rw [WallTangle.turnProfile_of_ge (by norm_num)]
    norm_num
  have h2 : (capNearPoint (-49 / 2)).1 0 = 51 / 2 := by
    show WallTangle.turnProfile _ = _
    rw [WallTangle.turnProfile_of_le (by norm_num)]
    norm_num
  have h3 : (capNearPoint (49 / 2)).1 1 = 1 / 2 := by
    show smoothTransition _ - 1 / 2 = _
    rw [smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have h4 : (capNearPoint (-49 / 2)).1 1 = -1 / 2 := by
    show smoothTransition _ - 1 / 2 = _
    rw [smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  refine isSideArc_spread contDiff_capNearPoint (by norm_num) capNearPoint_fst_injective
    deriv_capNearPoint_ne_zero (fun t => ?_) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_
  · rw [capNearPoint_one]
    exact SLnCut.abs_turnY_le t
  · have h5 := SLnCut.one_le_turnProfile (affineTime (49 / 2) (-49 / 2) r)
    refine ⟨by show 0 ≤ WallTangle.turnProfile _; linarith, ?_⟩
    show WallTangle.turnProfile _ ≤ _
    rw [show (51 / 2 : ℝ) = 1 + 49 / 2 by norm_num, (turnProfile_le_iff (by norm_num)).1, abs_le]
    constructor <;> simp only [affineTime] <;> linarith [hr.1, hr.2]
  · have h5 := SLnCut.one_le_turnProfile (affineTime (49 / 2) (-49 / 2) r)
    refine ⟨by show 0 < WallTangle.turnProfile _; linarith, ?_⟩
    show WallTangle.turnProfile _ < _
    rw [show (51 / 2 : ℝ) = 1 + 49 / 2 by norm_num, (turnProfile_le_iff (by norm_num)).2, abs_lt]
    constructor <;> simp only [affineTime] <;> linarith [hr.1, hr.2]
  · rw [(by decide : ∀ b : Fin 3, b + 2 + 2 = b + 1) b, (planeToTriangle_spread b _).2.1, h1, h3]
    norm_num
  · rw [(by decide : ∀ b : Fin 3, b + 1 + 2 = b) b, (planeToTriangle_spread b _).1, h2, h4]
    norm_num

/-- The position of a leg on the wall, which is also its height there. -/
def legHeight : Fin 2 → ℝ :=
  ![1 / 2, -1 / 2]

/-- The distance from the wall at which a leg starts: the first comes to the wall. -/
def legStart : Fin 2 → ℝ :=
  ![51 / 2, 0]

/-- The distance from the wall at which a leg ends. -/
def legStop : Fin 2 → ℝ :=
  ![0, 51 / 2]

/-- The leg `j` in coordinates, at a given distance from the wall. -/
def legPoint (j : Fin 2) : ℝ → ModelVec :=
  wallStrandPoint (legHeight j) (legHeight j) (legHeight j)

/-- The plane coordinates of a leg. -/
theorem legPoint_fst (j : Fin 2) (t : ℝ) : (legPoint j t).1 = !₂[t, legHeight j] := by
  simp [legPoint, wallStrandPoint]

/-- The projection of the leg `j`. -/
def legPath (b : Fin 3) (j : Fin 2) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  spread b (legPoint j (affineTime (legStart j) (legStop j) r)).1

/-- The first leg comes to the side `b`, the second one leaves it. -/
theorem isSideArc_legPath (b : Fin 3) (j : Fin 2) :
    IsSideArc (![b + 2, b] j) (![b, b + 1] j) (legPath b j) := by
  have hc : ContDiff ℝ ∞ (legPoint j) := contDiff_wallStrandPoint _ _ _
  have hj : |legHeight j| = 1 / 2 := by
    fin_cases j <;> simp [legHeight, abs_div]
  refine isSideArc_spread hc (by fin_cases j <;> norm_num [legStart, legStop]) (fun s t e => ?_)
    (fun t e => ?_) (fun t => ?_) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_
  · simp only [legPoint_fst] at e
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    simp [deriv_apply hc, legPoint_fst] at h0
  · rw [legPoint_fst]
    exact hj.le
  · rw [legPoint_fst]
    fin_cases j <;> simp [affineTime, legStart, legStop] <;> constructor <;> linarith [hr.1, hr.2]
  · rw [legPoint_fst]
    fin_cases j <;> simp [affineTime, legStart, legStop] <;> constructor <;> linarith [hr.1, hr.2]
  · rw [legPoint_fst]
    fin_cases j
    · show planeToTriangle _ (b + 2 + 2) = 0
      rw [(by decide : ∀ b : Fin 3, b + 2 + 2 = b + 1) b, (planeToTriangle_spread b _).2.1]
      simp [legStart, legHeight]
      norm_num
    · show planeToTriangle _ (b + 2) = 0
      rw [(planeToTriangle_spread b _).2.2]
      simp [legStart]
  · rw [legPoint_fst]
    fin_cases j
    · show planeToTriangle _ (b + 2) = 0
      rw [(planeToTriangle_spread b _).2.2]
      simp [legStop]
    · show planeToTriangle _ (b + 1 + 2) = 0
      rw [(by decide : ∀ b : Fin 3, b + 1 + 2 = b) b, (planeToTriangle_spread b _).1]
      simp [legStop, legHeight]
      norm_num

/-! ### The webs -/

/-- The two legs of the turn. -/
theorem isLegs_legPath (b : Fin 3) : IsLegs b (legPath b) := by
  refine ⟨isSideArc_legPath b, fun r _ r' _ e => ?_⟩
  have h1 := spread_injective b e
  rw [legPoint_fst, legPoint_fst] at h1
  have h2 : (1 / 2 : ℝ) = -1 / 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  norm_num at h2

/-- The height of the leg `j`. -/
def legRise (j : Fin 2) (r : ℝ) : ℝ :=
  (legPoint j (affineTime (legStart j) (legStop j) r)).2

/-- The heights of the legs are smooth. -/
theorem contDiffOn_legRise (j : Fin 2) : ContDiffOn ℝ ∞ (legRise j) (Icc 0 1) :=
  (contDiff_snd.comp ((contDiff_wallStrandPoint _ _ _).comp
    (contDiff_const.add (contDiff_id.mul contDiff_const)))).contDiffOn

/-- The first leg ends above the beginning of the second. -/
theorem legRise_lt : legRise 1 0 < legRise 0 1 := by
  have h1 : smoothTransition (5 / 2 : ℝ) = 1 := smoothTransition.one_of_one_le (by norm_num)
  simp [legRise, legPoint, wallStrandPoint, legHeight, legStart, legStop, affineTime, h1]
  norm_num

/-- The turning arc at the height `0`. -/
theorem isSeparated_turnPath (hg : IsFaceChart o τ f g h) (b : Fin 3) :
    IsSeparated I (fun (_ : Fin 1) r => g (turnPath b r)) (fun _ _ => 0) fun _ _ => False where
  contDiffOn _ := contDiffOn_const
  above_or_above j j' hne := absurd (Subsingleton.elim j j') hne
  lt_of_above _ _ := False.elim
  end_ne p q hpq e := by
    have hP := isSideArc_turnPath b
    have h1 := hg.side_eq (hP.mem (endTime_mem _)) (hP.mem (endTime_mem _)) (hP.side_end p.2)
      (hP.side_end q.2) e
    have hne : ∀ b : Fin 3, b + 2 ≠ b + 1 := by decide
    obtain ⟨j, u⟩ := p
    obtain ⟨j', u'⟩ := q
    obtain rfl := Subsingleton.elim j j'
    cases u <;> cases u'
    exacts [absurd rfl hpq, absurd h1 (hne b), absurd h1.symm (hne b), absurd rfl hpq]

/-! ### The move -/

/-- The points of the half-ball in coordinates. -/
theorem modelPoint_mem_iff {p : ModelVec} (hp : 0 ≤ p.1 0) :
    modelPoint p ∈ standardHalfBall ↔ p.1 0 ≤ 3 ∧ |p.1 1| ≤ 3 ∧ |p.2| ≤ 3 := by
  have e : (modelPoint p).1.1 = p.1 := congrArg Prod.fst (coe_modelPoint hp)
  simp only [standardHalfBall, standardHalfDisc, mem_prod, mem_Icc, mem_ofPred_eq, e,
    Fin.forall_fin_two, abs_of_nonneg hp, and_assoc, abs_le (a := p.2)]
  rfl

/-- The part of the turn in the half-ball. -/
theorem capNearPoint_mem_iff {u : ℝ} :
    modelPoint (capNearPoint u) ∈ standardHalfBall ↔ |u| ≤ 2 := by
  have h1 := SLnCut.one_le_turnProfile u
  have h2 := capNearPoint_one u ▸ SLnCut.abs_turnY_le u
  have h3 := (turnProfile_le_iff (t := u) (x := 2) (by norm_num)).1
  rw [modelPoint_mem_iff (show 0 ≤ WallTangle.turnProfile u by linarith), ← h3]
  refine ⟨fun h => h.1.trans (by norm_num),
    fun h => ⟨h.trans (by norm_num), h2.trans (by norm_num), ?_⟩⟩
  show |(0 : ℝ)| ≤ 3
  norm_num

/-- The legs stay near their lines. -/
theorem abs_legPoint_le (j : Fin 2) (u : ℝ) :
    |(legPoint j u).1 1| ≤ 1 / 2 ∧ |(legPoint j u).2| ≤ 1 / 2 := by
  have hj : |legHeight j| = 1 / 2 := by
    fin_cases j <;> simp [legHeight, abs_div]
  refine ⟨by rw [legPoint_fst]; exact hj.le, ?_⟩
  show |legHeight j * smoothTransition (5 / 2 - u)| ≤ 1 / 2
  rw [abs_mul, hj, abs_of_nonneg (smoothTransition.nonneg _)]
  linarith [smoothTransition.le_one (5 / 2 - u)]

/-- The part of a leg in the half-ball. -/
theorem legPoint_mem_iff {j : Fin 2} {u : ℝ} (hu : 0 ≤ u) :
    modelPoint (legPoint j u) ∈ standardHalfBall ↔ u ≤ 3 := by
  have e : (legPoint j u).1 0 = u := by rw [legPoint_fst]; rfl
  obtain ⟨h1, h2⟩ := abs_legPoint_le j u
  rw [modelPoint_mem_iff (e.symm ▸ hu), e]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith, by linarith⟩⟩

/-- Beyond the half-ball the turn runs along the legs. -/
theorem capNearPoint_eq_legPoint {t : ℝ} (ht : 2 < t) :
    (capNearPoint t = legPoint 0 (1 + t) ∧ deriv capNearPoint t = deriv (legPoint 0) (1 + t)) ∧
      capNearPoint (-t) = legPoint 1 (1 + t) ∧
        deriv capNearPoint (-t) = -deriv (legPoint 1) (1 + t) := by
  have e0 : ∀ t, 2 < t → capNearPoint t = legPoint 0 (1 * t + 1) := fun t ht => by
    refine Prod.ext ?_ ?_
    · rw [legPoint_fst]
      ext i
      fin_cases i
      · show WallTangle.turnProfile t = 1 * t + 1
        rw [WallTangle.turnProfile_of_ge (by linarith)]
        ring
      · show smoothTransition ((t + 1) / 2) - 1 / 2 = 1 / 2
        rw [smoothTransition.one_of_one_le (by linarith)]
        norm_num
    · show 0 = legHeight 0 * smoothTransition (5 / 2 - (1 * t + 1))
      rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have e1 : ∀ t, t < -2 → capNearPoint t = legPoint 1 (-1 * t + 1) := fun t ht => by
    refine Prod.ext ?_ ?_
    · rw [legPoint_fst]
      ext i
      fin_cases i
      · show WallTangle.turnProfile t = -1 * t + 1
        rw [WallTangle.turnProfile_of_le (by linarith)]
        ring
      · show smoothTransition ((t + 1) / 2) - 1 / 2 = -1 / 2
        rw [smoothTransition.zero_of_nonpos (by linarith)]
        norm_num
    · show 0 = legHeight 1 * smoothTransition (5 / 2 - (-1 * t + 1))
      rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hc : ∀ t, HasDerivAt capNearPoint (deriv capNearPoint t) t := fun t =>
    (contDiff_capNearPoint.differentiable (by simp) t).hasDerivAt
  have hl : ∀ j t, HasDerivAt (legPoint j) (deriv (legPoint j) t) t := fun j t =>
    ((contDiff_wallStrandPoint _ _ _).differentiable (by simp) t).hasDerivAt
  have h0 := WallTangle.velocity_affine (hc t) (hl 0 (1 * t + 1))
    ((eventually_gt_nhds ht).mono e0)
  have h1 := WallTangle.velocity_affine (hc (-t)) (hl 1 (-1 * -t + 1))
    ((eventually_lt_nhds (show -t < -2 by linarith)).mono e1)
  have h2 := e0 t ht
  have h3 := e1 (-t) (by linarith)
  rw [show 1 * t + 1 = 1 + t by ring] at h0 h2
  rw [show -1 * -t + 1 = 1 + t by ring] at h1 h3
  exact ⟨⟨h2, by rw [h0, one_smul]⟩, h3, by rw [h1, neg_one_smul]⟩

/-- The web of the turning arc. -/
def turnWeb (hg : IsFaceChart o τ f g h) (b : Fin 3) (s t : Fin n) : FramedWeb I D n :=
  riseWeb (isArcs hg fun _ => isSideArc_turnPath b) (isSeparated_turnPath hg b)
    fun _ e => bif e then t else s

/-- **The turning arc is a simple arc** between the two other sides. -/
theorem isSimpleArc_turnWeb [FiniteDimensional ℝ V] (hg : IsFaceChart o τ f g h) (b : Fin 3)
    (s t : Fin n) : (turnWeb hg b s t).IsSimpleArc (τ.edgeSet (τ.side f (b + 2)))
      (τ.edgeSet (τ.side f (b + 1))) s t :=
  (isSideArc_turnPath b).isSimpleArc hg _ rfl _ _

/-- The web of the two legs, with conjugate states on the side `b`. -/
def legsWeb (hg : IsFaceChart o τ f g h) (b : Fin 3) (s t k : Fin n) : FramedWeb I D n :=
  riseWeb (isArcs hg (isLegs_legPath b).isSideArc)
    ((isLegs_legPath b).isSeparated hg contDiffOn_legRise legRise_lt)
    ![fun e => bif e then k.rev else s, fun e => bif e then t else k]

/-- The direction in which a leg is run through. -/
def legSign : Fin 2 → ℝ :=
  ![-1, 1]

/-- The turning arc lies in the triangle. -/
theorem spread_capNearPoint_mem (b : Fin 3) : ∀ u ∈ uIcc (49 / 2 : ℝ) (-49 / 2),
    spread b (capNearPoint u).1 ∈ planeToTriangle ⁻¹' idealTriangle := by
  rw [← image_affineTime_eq_uIcc]
  rintro _ ⟨r, hr, rfl⟩
  exact (isSideArc_turnPath b).mem hr

/-- The legs lie in the triangle. -/
theorem spread_legPoint_mem (b : Fin 3) (j : Fin 2) : ∀ u ∈ uIcc (legStart j) (legStop j),
    spread b (legPoint j u).1 ∈ planeToTriangle ⁻¹' idealTriangle := by
  rw [← image_affineTime_eq_uIcc]
  rintro _ ⟨r, hr, rfl⟩
  exact (isSideArc_legPath b j).mem hr

/-- The framed points of the turning arc. -/
theorem frames_turnWeb (hg : IsFaceChart o τ f g h) (b : Fin 3) (s t : Fin n) :
    (turnWeb hg b s t).frames = ⋃ u ∈ uIcc (49 / 2 : ℝ) (-49 / 2),
      upFrames I g b (capNearPoint u) ((-1 : ℝ) • deriv capNearPoint u) := by
  refine Eq.trans ?_ (hg.framedPoints_affine contDiff_capNearPoint (l := 49) (by norm_num)
    (by norm_num) (spread_capNearPoint_mem b))
  show (⋃ i : Fin 0, _) ∪ ⋃ _ : Fin 1, _ = _
  rw [iUnion_of_empty, empty_union, iUnion_const]
  rfl

/-- The framed points of the legs. -/
theorem frames_legsWeb (hg : IsFaceChart o τ f g h) (b : Fin 3) (s t k : Fin n) :
    (legsWeb hg b s t k).frames = ⋃ j, ⋃ u ∈ uIcc (legStart j) (legStop j),
      upFrames I g b (legPoint j u) (legSign j • deriv (legPoint j) u) := by
  show (⋃ i : Fin 0, _) ∪ ⋃ j : Fin 2, _ = _
  rw [iUnion_of_empty, empty_union]
  refine iUnion_congr fun j => hg.framedPoints_affine (contDiff_wallStrandPoint _ _ _) (l := 51 / 2)
    (by norm_num) ?_ (spread_legPoint_mem b j)
  fin_cases j <;> norm_num [legStart, legStop, legSign]

/-- The times of a leg. -/
theorem uIcc_leg (j : Fin 2) : uIcc (legStart j) (legStop j) = Icc 0 (51 / 2) := by
  fin_cases j
  · exact uIcc_of_ge (by norm_num [legStart, legStop])
  · exact uIcc_of_le (by norm_num [legStart, legStop])

/-- Outside the half-ball the turning arc runs along the legs. -/
theorem frames_sdiff (hg : IsFaceChart o τ f g h) (b : Fin 3) (s t s' t' k : Fin n) :
    (turnWeb hg b s t).frames \
        pairsOver (Prod.map (sideDisc g b) (id : ℝ → ℝ) '' standardHalfBall) =
      (legsWeb hg b s' t' k).frames \
        pairsOver (Prod.map (sideDisc g b) (id : ℝ → ℝ) '' standardHalfBall) := by
  rw [frames_turnWeb, frames_legsWeb]
  have hJ : uIcc (49 / 2 : ℝ) (-49 / 2) = Icc (-49 / 2) (49 / 2) := uIcc_of_ge (by norm_num)
  ext x
  refine and_congr_left fun hx => ?_
  have hx' : x.1 ∉ Prod.map (sideDisc g b) (id : ℝ → ℝ) '' standardHalfBall := hx
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u, hu, hxu⟩
    have h1 := SLnCut.one_le_turnProfile u
    rw [fst_of_mem_upFrames hxu, hg.mem_image_halfBall_iff
      (show 0 ≤ WallTangle.turnProfile u by linarith) (spread_capNearPoint_mem b u hu),
      capNearPoint_mem_iff, not_le] at hx'
    rw [hJ] at hu
    rcases lt_abs.1 hx' with h2 | h2
    · refine ⟨0, 1 + u, uIcc_leg 0 ▸ ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
      obtain ⟨⟨e, e'⟩, -⟩ := capNearPoint_eq_legPoint h2
      rwa [e, e'] at hxu
    · refine ⟨1, 1 + -u, uIcc_leg 1 ▸ ⟨by linarith, by linarith [hu.1]⟩, ?_⟩
      obtain ⟨-, e, e'⟩ := capNearPoint_eq_legPoint h2
      rw [neg_neg] at e e'
      rwa [e, e', neg_one_smul, neg_neg, ← one_smul ℝ (deriv _ _)] at hxu
  · rintro ⟨j, u, hu, hxu⟩
    have hu' := uIcc_leg j ▸ hu
    have e : (legPoint j u).1 0 = u := by rw [legPoint_fst]; rfl
    rw [fst_of_mem_upFrames hxu, hg.mem_image_halfBall_iff (e.symm ▸ hu'.1)
      (spread_legPoint_mem b j u hu), legPoint_mem_iff hu'.1, not_le] at hx'
    obtain ⟨⟨e0, e0'⟩, e1, e1'⟩ := capNearPoint_eq_legPoint (show 2 < u - 1 by linarith)
    rw [add_sub_cancel] at e0 e0' e1 e1'
    fin_cases j
    · refine ⟨u - 1, hJ ▸ ⟨by linarith, by linarith [hu'.2]⟩, ?_⟩
      rw [e0, e0']
      exact hxu
    · refine ⟨-(u - 1), hJ ▸ ⟨by linarith [hu'.2], by linarith⟩, ?_⟩
      rw [e1, e1', neg_one_smul, neg_neg, ← one_smul ℝ (deriv _ _)]
      exact hxu

/-- The ends of a web of arcs with their states; it has no vertices. -/
theorem riseWeb_ends {m : ℕ} {γ : Fin m → ℝ → D} {η : Fin m → ℝ → ℝ} {above : Fin m → Fin m → Prop}
    (hγ : IsArcs I γ) (h : IsSeparated I γ η above) (s : Fin m → Bool → Fin n) :
    (riseWeb hγ h s).vertices = ∅ ∧ ∀ l p, p ∈ (riseWeb hγ h s).states l ↔
      ∃ j e, p = (γ j (endTime e), η j (endTime e)) ∧ s j e = l := by
  have hb : ∀ j e, γ j (endTime e) ∈ I.boundary D := fun j e =>
    (hγ.mem_boundary_iff j _ (endTime_mem e)).2 (by cases e <;> simp [endTime])
  refine ⟨eq_empty_iff_forall_notMem.2 ?_, fun l p => ⟨?_, ?_⟩⟩
  · rintro p ⟨hp, x, rfl⟩
    rw [← I.compl_boundary] at hp
    exact hp (hb x.1 x.2)
  · rintro ⟨-, x, rfl, hx⟩
    exact ⟨x.1, x.2, rfl, hx⟩
  · rintro ⟨j, e, rfl, hx⟩
    exact ⟨hb j e, (j, e), rfl, hx⟩

/-- The ends of the turning arc. -/
theorem mem_states_turnWeb (hg : IsFaceChart o τ f g h) (b : Fin 3) (s t : Fin n) {l : Fin n}
    {p : D × ℝ} : p ∈ (turnWeb hg b s t).states l ↔
      ∃ j, p = (g (spread b (legPoint j (51 / 2)).1), (legPoint j (51 / 2)).2) ∧ ![s, t] j = l := by
  obtain ⟨⟨e, -⟩, e', -⟩ := capNearPoint_eq_legPoint (show (2 : ℝ) < 49 / 2 by norm_num)
  rw [show (1 : ℝ) + 49 / 2 = 51 / 2 by norm_num] at e e'
  refine ((riseWeb_ends _ _ _).2 l p).trans ?_
  simp [Fin.exists_fin_two, turnPath, affineTime, endTime, ← e, ← e', neg_div]
  rfl

/-- The ends of the legs. -/
theorem mem_states_legsWeb (hg : IsFaceChart o τ f g h) (b : Fin 3) (s t k : Fin n) {l : Fin n}
    {p : D × ℝ} : p ∈ (legsWeb hg b s t k).states l ↔
      (∃ j, p = (g (spread b (legPoint j (51 / 2)).1), (legPoint j (51 / 2)).2) ∧ ![s, t] j = l) ∨
        ∃ j, p = (g (spread b (legPoint j 0).1), (legPoint j 0).2) ∧ ![k.rev, k] j = l := by
  refine ((riseWeb_ends _ _ _).2 l p).trans ?_
  simp [Fin.exists_fin_two, legPath, legRise, affineTime, endTime, legStart, legStop]
  tauto

/-- **The turn relation**: an arc that turns in front of the side `b` is a weighted sum of two legs
that end on this side with conjugate states. -/
theorem mk_turnWeb [FiniteDimensional ℝ V] (hg : IsFaceChart o τ f g h) {R : Type*} [CommRing R]
    (v : Rˣ) (b : Fin 3) (s t : Fin n) :
    StatedSLnSkein.mk o R v (turnWeb hg b s t) =
      ∑ k : Fin n, (((SLnSkein.wallConst v k.rev)⁻¹ : Rˣ) : R) •
        StatedSLnSkein.mk o R v (legsWeb hg b s t k) := by
  have hend : ∀ j, (g (spread b (legPoint j (51 / 2)).1), (legPoint j (51 / 2)).2) ∉
      Prod.map (sideDisc g b) (id : ℝ → ℝ) '' standardHalfBall := fun j => by
    have e : (legPoint j (51 / 2)).1 0 = 51 / 2 := by rw [legPoint_fst]; rfl
    rw [hg.mem_image_halfBall_iff (by rw [e]; norm_num)
      (spread_legPoint_mem b j _ (uIcc_leg j ▸ ⟨by norm_num, le_rfl⟩)),
      legPoint_mem_iff (by norm_num)]
    norm_num
  have hwall : ∀ j, modelPoint (legPoint j 0) = wallPoint (legHeight j) ∧
      modelPoint (legPoint j 0) ∈ standardHalfBall ∧
      Prod.map (sideDisc g b) id (modelPoint (legPoint j 0)) =
        (g (spread b (legPoint j 0).1), (legPoint j 0).2) := fun j => by
    have e : (legPoint j 0).1 = !₂[0, legHeight j] := legPoint_fst j 0
    have hB := (legPoint_mem_iff (j := j) le_rfl).2 (by norm_num)
    refine ⟨Prod.ext (congrArg (𝓡∂ 2).symm e) ?_, hB, Prod.ext ?_ rfl⟩
    · show legHeight j * smoothTransition (5 / 2 - 0) = legHeight j
      rw [smoothTransition.one_of_one_le (by norm_num), mul_one]
    · show g (spread b (squeeze (modelPoint (legPoint j 0)).1.1)) = _
      rw [show (modelPoint (legPoint j 0)).1.1 = (legPoint j 0).1 from
        congrArg Prod.fst (coe_modelPoint (by rw [e]; exact le_rfl)), squeeze_eq]
      · rw [e]
        show (0 : ℝ) ≤ _
        norm_num
      · exact (abs_legPoint_le j 0).1.trans (by norm_num)
  have hagree : ∀ k, FramedWeb.AgreeOutside
      (Prod.map (sideDisc g b) (id : ℝ → ℝ) '' standardHalfBall) (turnWeb hg b s t)
        (legsWeb hg b s t k) := fun k => by
    refine ⟨frames_sdiff hg b s t s t k, ?_, fun l => ?_⟩
    · rw [turnWeb, legsWeb, (riseWeb_ends _ _ _).1, (riseWeb_ends _ _ _).1]
    · ext p
      refine and_congr_left fun hp => ?_
      rw [mem_states_turnWeb, mem_states_legsWeb, or_iff_left]
      rintro ⟨j, rfl, -⟩
      exact hp ⟨_, (hwall j).2⟩
  refine StatedSLnSkein.mk_capNearWall (b := false) ⟨sideDisc g b, id,
    hg.isOrientedHalfDisc_sideDisc b, ⟨contDiff_id, fun _ => by simp⟩, ?_, ?_, ?_⟩
  · rintro (_ | k)
    · refine ⟨?_, ?_, fun l => ?_⟩
      · show (turnWeb hg b s t).frames ∩ _ = tangentPairMap _ '' (capNearWall false ∩ _)
        rw [frames_turnWeb, hg.biUnion_upFrames_inter (subset_univ _)
          (fun u _ => zero_le_one.trans (SLnCut.one_le_turnProfile u)) (spread_capNearPoint_mem b)
          fun u _ hu => ?_, oriented_capNearWall, biUnion_univ]
        · rfl
        · have h1 := abs_le.1 (capNearPoint_mem_iff.1 hu)
          rw [uIcc_of_ge (by norm_num)]
          exact ⟨by linarith, by linarith⟩
      · show (turnWeb hg b s t).vertices ∩ _ = _ '' (∅ ∩ _)
        rw [turnWeb, (riseWeb_ends _ _ _).1, empty_inter, empty_inter, image_empty]
      · show (turnWeb hg b s t).states l ∩ _ = _ '' (∅ ∩ _)
        rw [empty_inter, image_empty]
        refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
        obtain ⟨j, rfl, -⟩ := (mem_states_turnWeb hg b s t).1 hp.1
        exact hend j hp.2
    · refine ⟨?_, ?_, fun l => ?_⟩
      · show (legsWeb hg b s t k).frames ∩ _ = tangentPairMap _ '' (twoAtWall true false ∩ _)
        have hw : twoAtWall true false = ⋃ j, ⋃ u ∈ Ici (0 : ℝ),
            upPairs (legPoint j u) (legSign j • deriv (legPoint j) u) := by
          rw [twoAtWall, oriented_wallStrand, oriented_wallStrand, union_comm]
          ext x
          simp [Fin.exists_fin_two, legPoint, legSign, legHeight]
        rw [frames_legsWeb, hw, iUnion_inter, iUnion_inter, image_iUnion]
        refine iUnion_congr fun j => hg.biUnion_upFrames_inter ?_ (fun u hu => ?_)
          (spread_legPoint_mem b j) fun u hu hB => ?_
        · rw [uIcc_leg]
          exact Icc_subset_Ici_self
        · rw [legPoint_fst]
          exact hu
        · rw [uIcc_leg]
          exact ⟨hu, ((legPoint_mem_iff hu).1 hB).trans (by norm_num)⟩
      · show (legsWeb hg b s t k).vertices ∩ _ = _ '' (∅ ∩ _)
        rw [legsWeb, (riseWeb_ends _ _ _).1, empty_inter, empty_inter, image_empty]
      · show (legsWeb hg b s t k).states l ∩ _ = _ '' (wallStates ![k, k.rev] l ∩ _)
        have hpos : strandPos 2 0 = legHeight 1 ∧ strandPos 2 1 = legHeight 0 := by
          norm_num [strandPos, legHeight]
        have hst : ∀ q, q ∈ wallStates ![k, k.rev] l ↔
            ∃ j, q = modelPoint (legPoint j 0) ∧ ![k.rev, k] j = l := fun q => by
          simp only [wallStates, mem_ofPred_eq, Fin.exists_fin_two, (hwall _).1, hpos.1, hpos.2]
          simp
          tauto
        ext p
        constructor
        · rintro ⟨hp, hpB⟩
          rcases (mem_states_legsWeb hg b s t k).1 hp with ⟨j, rfl, -⟩ | ⟨j, rfl, hj⟩
          · exact absurd hpB (hend j)
          · exact ⟨_, ⟨(hst _).2 ⟨j, rfl, hj⟩, (hwall j).2.1⟩, (hwall j).2.2⟩
        · rintro ⟨q, ⟨hq, hqB⟩, rfl⟩
          obtain ⟨j, rfl, hj⟩ := (hst q).1 hq
          exact ⟨(mem_states_legsWeb hg b s t k).2 (.inr ⟨j, (hwall j).2.2, hj⟩),
            mem_image_of_mem _ hqB⟩
  · rintro (_ | k) (_ | k')
    · exact ⟨rfl, rfl, fun _ => rfl⟩
    · exact hagree k'
    · obtain ⟨e1, e2, e3⟩ := hagree k
      exact ⟨e1.symm, e2.symm, fun l => (e3 l).symm⟩
    · obtain ⟨e1, e2, e3⟩ := hagree k
      obtain ⟨d1, d2, d3⟩ := hagree k'
      exact ⟨e1.symm.trans d1, e2.symm.trans d2, fun l => (e3 l).symm.trans (d3 l)⟩
  · have key : ∀ p : ModelVec, 0 ≤ p.1 0 → |p.1 1| ≤ 3 → |p.2| ≤ 3 →
        spread b p.1 ∈ planeToTriangle ⁻¹' idealTriangle →
        g (spread b p.1) ∈ I.boundary D →
        connectedComponentIn (I.boundary D) (g (spread b p.1)) =
          connectedComponentIn (I.boundary D) (sideDisc g b 0) →
        (g (spread b p.1), p.2) ∈ Prod.map (sideDisc g b) (id : ℝ → ℝ) '' standardHalfBall :=
      fun p h0 h1 h2 hm hb hc => by
        obtain ⟨i, hi⟩ := (hg.mem_boundary_iff hm).1 hb
        have hz : planeToTriangle (spread b (squeeze (0 : EuclideanHalfSpace 2).1)) (b + 2) =
            0 := by
          have h00 : ∀ l, (0 : EuclideanHalfSpace 2).1 l = 0 := fun _ => rfl
          rw [(planeToTriangle_spread b _).2.2, squeeze_eq (by rw [h00]; norm_num)
            (by rw [h00]; norm_num), h00, zero_div]
        obtain rfl := hg.side_eq hm (spread_squeeze_mem b le_rfl) hi hz hc
        rw [(planeToTriangle_spread i _).2.2] at hi
        rw [hg.mem_image_halfBall_iff h0 hm, modelPoint_mem_iff h0]
        exact ⟨by linarith, h1, h2⟩
    rintro (_ | k) p ⟨⟨x, hx, rfl⟩, hpB⟩ hb hc _ _ _ _ -
    · change x ∈ (turnWeb hg b s t).frames at hx
      rw [frames_turnWeb] at hx
      obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx
      rw [fst_of_mem_upFrames hx] at hpB hb hc
      refine hpB (key _ (zero_le_one.trans (SLnCut.one_le_turnProfile u)) ?_ ?_
        (spread_capNearPoint_mem b u hu) hb hc)
      · rw [capNearPoint_one]
        exact (SLnCut.abs_turnY_le u).trans (by norm_num)
      · show |(0 : ℝ)| ≤ 3
        norm_num
    · change x ∈ (legsWeb hg b s t k).frames at hx
      rw [frames_legsWeb] at hx
      obtain ⟨j, hx⟩ := mem_iUnion.1 hx
      obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx
      rw [fst_of_mem_upFrames hx] at hpB hb hc
      refine hpB (key _ ?_ ((abs_legPoint_le j u).1.trans (by norm_num))
        ((abs_legPoint_le j u).2.trans (by norm_num)) (spread_legPoint_mem b j u hu) hb hc)
      rw [legPoint_fst]
      exact (uIcc_leg j ▸ hu).1

end FurtherTheory.TriangleFrame
