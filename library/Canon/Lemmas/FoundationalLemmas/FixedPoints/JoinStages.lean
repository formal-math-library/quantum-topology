import Canon.Lemmas.MilnorJoin.ClosedEmbedding
import Canon.Topology.CWComplex.Classical.Neighborhood
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UrysohnsLemma

/-!
# The finite stages of Milnor's join in Euclidean coordinates

The stage `n` of the infinite join of a compact space `G` consists of the points whose weights
vanish from the index `n` on; it is compact.  Its slice is the set of points of the stage `n + 1`
whose last group coordinate is the unit, so it is the cone on the stage `n`, and every point of
the stage `n + 1` is a translate of one of the slice.  When `G` is a Euclidean neighbourhood
retract, the weights `tᵢ` and the products `tᵢ gᵢ` embed the stage `n + 1` in a finite dimensional
space, where both the slice and the stage `n` are neighbourhood retracts.

## Main definitions

* `FoundationalLemmas.FixedPoints.stage`, `FoundationalLemmas.FixedPoints.slice`.

## Main results

* `FoundationalLemmas.FixedPoints.isCompact_stage`.
* `FoundationalLemmas.FixedPoints.exists_slice_retractions`: the coordinates and the retractions.
-/

open Set Topology Function MilnorJoin

noncomputable section

namespace FoundationalLemmas.FixedPoints

variable (G : Type*) [One G]

/-- The points of the join whose weights vanish from the index `n` on. -/
def stage (n : ℕ) : Set (Point G) := {x | ∀ i, n ≤ i → x.weight i = 0}

/-- The points of the stage `n + 1` whose last group coordinate is the unit. -/
def slice (n : ℕ) : Set (Point G) := stage G (n + 1) ∩ {x | x.coord n = 1}

variable {G}

/-- A smaller stage lies in a larger one. -/
theorem stage_mono {m n : ℕ} (h : m ≤ n) : stage G m ⊆ stage G n :=
  fun _ hx i hi => hx i (h.trans hi)

/-- A point of the slice lies in the stage before exactly when its last weight vanishes. -/
theorem mem_stage_iff_weight {n : ℕ} {x : Point G} (hx : x ∈ stage G (n + 1)) :
    x ∈ stage G n ↔ x.weight n = 0 := by
  refine ⟨fun h => h n le_rfl, fun h i hi => ?_⟩
  rcases eq_or_lt_of_le hi with rfl | hi
  exacts [h, hx i hi]

/-- The stage before lies in the slice. -/
theorem stage_subset_slice (n : ℕ) : stage G n ⊆ slice G n :=
  fun x hx => ⟨stage_mono (Nat.le_succ n) hx, x.coord_eq_one n (hx n le_rfl)⟩

/-- The weights of a point of the stage `n` sum to one over the indices below `n`. -/
theorem sum_weight_of_mem_stage {n : ℕ} {x : Point G} (hx : x ∈ stage G n) :
    ∑ i : Fin n, x.weight i = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => x.weight i), sum_range_weight x hx]

/-- A point of the stage `n + 1` is determined by its weights and by its coordinates below
`n + 1`. -/
theorem eq_of_mem_stage {n : ℕ} {x y : Point G} (hx : x ∈ stage G n) (hy : y ∈ stage G n)
    (hw : ∀ i : Fin n, x.weight i = y.weight i)
    (hc : ∀ i : Fin n, x.weight i ≠ 0 → x.coord i = y.coord i) : x = y := by
  have hw' : x.weight = y.weight := funext fun i => by
    by_cases hi : i < n
    · exact hw ⟨i, hi⟩
    · rw [hx i (not_lt.1 hi), hy i (not_lt.1 hi)]
  refine Point.ext hw' (funext fun i => ?_)
  by_cases h0 : x.weight i = 0
  · rw [x.coord_eq_one i h0, y.coord_eq_one i (congrFun hw' i ▸ h0)]
  · exact hc ⟨i, not_le.1 fun hi => h0 (hx i hi)⟩ h0

variable [TopologicalSpace G]

/-- The stages are closed. -/
theorem isClosed_stage (n : ℕ) : IsClosed (stage G n) := by
  simp only [stage, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_weight i) continuous_const

/-- The slices are closed when the points of `G` are. -/
theorem isClosed_slice [T1Space G] (n : ℕ) : IsClosed (slice G n) := by
  refine (isClosed_stage (n + 1)).inter (isOpen_compl_iff.1 ?_)
  convert isOpen_coord_mem (G := G) n (isClosed_singleton (x := (1 : G))).isOpen_compl using 1
  ext x
  simp only [mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]
  exact ⟨fun h => ⟨fun h0 => h (x.coord_eq_one n h0), h⟩, fun h => h.2⟩

open Classical in
/-- The stages of the join of a compact space are compact. -/
theorem isCompact_stage [CompactSpace G] (n : ℕ) : IsCompact (stage G n) := by
  let wt : stdSimplex ℝ (Fin n) → ℕ → ℝ := fun w i => if h : i < n then w.1 ⟨i, h⟩ else 0
  let mkPt : (Fin n → G) × stdSimplex ℝ (Fin n) → Point G := fun p =>
    ofBound (wt p.2)
      (fun i => if h : i < n then (if wt p.2 i = 0 then 1 else p.1 ⟨i, h⟩) else 1) n
      (fun i => by
        simp only [wt]
        split
        exacts [p.2.2.1 _, le_rfl])
      (fun i hi => dif_neg (not_lt.2 hi))
      (by
        rw [← Fin.sum_univ_eq_sum_range (fun i => wt p.2 i) n, ← p.2.2.2]
        exact Finset.sum_congr rfl fun i _ => by simp [wt])
      (fun i hi => by simp [hi])
  have hmk : Continuous mkPt := by
    refine continuous_iff.2 fun i => ⟨?_, ?_⟩
    · change Continuous fun p : (Fin n → G) × stdSimplex ℝ (Fin n) => wt p.2 i
      by_cases h : i < n
      · simp only [wt, dif_pos h]
        exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
      · simp only [wt, dif_neg h]
        exact continuous_const
    · by_cases h : i < n
      · refine ((continuous_apply (⟨i, h⟩ : Fin n)).comp continuous_fst).continuousOn.congr ?_
        intro p hp
        have hp' : wt p.2 i ≠ 0 := hp
        change (dite _ _ _) = p.1 ⟨i, h⟩
        rw [dif_pos h, if_neg hp']
      · intro p hp
        exact absurd (dif_neg h) hp
  suffices range mkPt = stage G n from this ▸ isCompact_range hmk
  refine Subset.antisymm (range_subset_iff.2 fun p i hi => dif_neg (not_lt.2 hi)) fun x hx => ?_
  refine ⟨(fun i => x.coord i, ⟨fun i => x.weight i, fun i => x.weight_nonneg i,
    sum_weight_of_mem_stage hx⟩), ?_⟩
  refine eq_of_mem_stage (fun i hi => dif_neg (not_lt.2 hi)) hx (fun i => dif_pos i.2) ?_
  intro i hi
  have hi' : x.weight i ≠ 0 := fun h => hi (by
    change dite _ _ _ = (0 : ℝ)
    rw [dif_pos i.2]
    exact h)
  change dite _ _ _ = x.coord i
  rw [dif_pos i.2, if_neg]
  simpa [wt] using hi'

/-! ### Euclidean coordinates -/

variable {d : ℕ}

/-- The coordinates of a point of the stage `n + 1`: the weights, and the weights times the
Euclidean coordinates of the group coordinates. -/
def stageCoords (e : G → EuclideanSpace ℝ (Fin d)) (n : ℕ) (x : Point G) :
    Fin (n + 1) × Option (Fin d) → ℝ :=
  fun j => match j.2 with
    | none => x.weight j.1
    | some l => x.weight j.1 * e (x.coord j.1) l

/-- A weight times a bounded function of its coordinate is continuous. -/
theorem continuous_weight_mul {f : G → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ g, ‖f g‖ ≤ C)
    (i : ℕ) : Continuous fun x : Point G => x.weight i * f (x.coord i) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : x.weight i = 0
  · unfold ContinuousAt
    simp only [h, zero_mul]
    refine squeeze_zero_norm (fun y => ?_)
      (show Filter.Tendsto (fun y : Point G => |y.weight i| * C) (𝓝 x) (𝓝 0) by
        have : Continuous fun y : Point G => |y.weight i| * C :=
          (continuous_weight i).abs.mul continuous_const
        simpa [h] using this.tendsto x)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · exact (continuous_weight i).continuousAt.mul (hf.continuousAt.comp
      ((continuousOn_coord i).continuousAt ((isOpen_weight_ne_zero i).mem_nhds h)))

/-- The coordinates are continuous. -/
theorem continuous_stageCoords [CompactSpace G] {e : G → EuclideanSpace ℝ (Fin d)}
    (he : Continuous e) (n : ℕ) : Continuous (stageCoords e n) := by
  refine continuous_pi fun j => ?_
  obtain ⟨i, _ | l⟩ := j
  · exact continuous_weight i.1
  · have hl : Continuous fun g => e g l := by fun_prop
    obtain ⟨C, hC⟩ := (isCompact_range hl).isBounded.exists_norm_le
    exact continuous_weight_mul hl (fun g => hC _ (mem_range_self g)) i.1

omit [TopologicalSpace G] in
/-- The coordinates separate the points of the stage `n + 1`. -/
theorem injOn_stageCoords {e : G → EuclideanSpace ℝ (Fin d)} (he : Injective e) (n : ℕ) :
    InjOn (stageCoords e n) (stage G (n + 1)) := by
  intro x hx y hy h
  have hw : ∀ i : Fin (n + 1), x.weight i = y.weight i := fun i => congrFun h (i, none)
  refine eq_of_mem_stage hx hy hw fun i hi => he (PiLp.ext fun l => ?_)
  have := congrFun h (i, some l)
  simp only [stageCoords] at this
  exact mul_left_cancel₀ hi (by rw [this, hw i])

section Retraction

variable (e : G → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (n : ℕ)

/-- The Euclidean group coordinate read off from the coordinates. -/
def readCoord (p : Fin (n + 1) × Option (Fin d) → ℝ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun l => p (i, some l) / p (i, none)

/-- The weight read off from the coordinates, cut off away from the image of `G`; the last
weight is multiplied by `c`. -/
def readWeight (p : Fin (n + 1) × Option (Fin d) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if i.1 = n then c * max (p (i, none)) 0 else max (p (i, none)) 0 * lam (readCoord n p i)

/-- The read weights are continuous. -/
theorem continuous_readWeight (hlam : Continuous lam) (hb : ∀ v, lam v ∈ Icc (0 : ℝ) 1)
    (i : Fin (n + 1)) : Continuous fun p => readWeight lam c n p i := by
  by_cases hi : i.1 = n
  · simp only [readWeight, if_pos hi]
    fun_prop
  simp only [readWeight, if_neg hi]
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases h : p (i, none) = 0
  · unfold ContinuousAt
    simp only [h, max_self, zero_mul]
    refine squeeze_zero_norm (fun q => ?_)
      (show Filter.Tendsto (fun q : Fin (n + 1) × Option (Fin d) → ℝ => |q (i, none)|) (𝓝 p)
        (𝓝 0) by
        have : Continuous fun q : Fin (n + 1) × Option (Fin d) → ℝ => |q (i, none)| := by fun_prop
        simpa [h] using this.tendsto p)
    rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (hb _).1]
    calc max (q (i, none)) 0 * lam (readCoord n q i) ≤ max (q (i, none)) 0 * 1 :=
          mul_le_mul_of_nonneg_left (hb _).2 (le_max_right _ _)
      _ ≤ |q (i, none)| := by
          rw [mul_one]; exact max_le (le_abs_self _) (abs_nonneg _)
  · refine ((continuous_apply (i, (none : Option (Fin d)))).max continuous_const).continuousAt.mul
      (hlam.continuousAt.comp ?_)
    exact (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun l =>
      (continuous_apply (i, some l)).continuousAt.div
        (continuous_apply (i, (none : Option (Fin d)))).continuousAt h)

/-- The read weights are nonnegative. -/
theorem readWeight_nonneg (hc : 0 ≤ c) (hb : ∀ v, lam v ∈ Icc (0 : ℝ) 1)
    (p : Fin (n + 1) × Option (Fin d) → ℝ) (i : Fin (n + 1)) : 0 ≤ readWeight lam c n p i := by
  unfold readWeight
  split
  exacts [mul_nonneg hc (le_max_right _ _), mul_nonneg (le_max_right _ _) (hb _).1]

omit [TopologicalSpace G] in
/-- A point of the slice is read back with its weights. -/
theorem readWeight_stageCoords (hlam1 : ∀ g, lam (e g) = 1) {x : Point G}
    (hxc : c * x.weight n = x.weight n) (i : Fin (n + 1)) :
    readWeight lam c n (stageCoords e n x) i = x.weight i := by
  have h0 := x.weight_nonneg i
  by_cases hi : i.1 = n
  · simp only [readWeight, if_pos hi, stageCoords, max_eq_left h0]
    rw [hi, hxc]
  · simp only [readWeight, if_neg hi]
    change max (x.weight i) 0 * _ = _
    rw [max_eq_left h0]
    by_cases h : x.weight i = 0
    · rw [h, zero_mul]
    · have : readCoord n (stageCoords e n x) i = e (x.coord i) := PiLp.ext fun l => by
        simp [readCoord, stageCoords, mul_div_cancel_left₀ _ h]
      rw [this, hlam1, mul_one]

open Classical in
/-- The slice part of the stage `n + 1`, cut by `c`, is a retract of an open set in coordinates. -/
theorem exists_retraction_slice (hc : 0 ≤ c) (he : Continuous (stageCoords e n))
    {U : Set (EuclideanSpace ℝ (Fin d))}
    {r : EuclideanSpace ℝ (Fin d) → G} (hr : ContinuousOn r U) (hre : ∀ g, r (e g) = g)
    (hlam : Continuous lam) (hb : ∀ v, lam v ∈ Icc (0 : ℝ) 1) (hlam0 : ∀ v ∉ U, lam v = 0)
    (hlam1 : ∀ g, lam (e g) = 1) :
    ∃ W : Set (Fin (n + 1) × Option (Fin d) → ℝ), IsOpen W ∧
      stageCoords e n '' {x ∈ slice G n | c * x.weight n = x.weight n} ⊆ W ∧
      ∃ R : (Fin (n + 1) × Option (Fin d) → ℝ) → Fin (n + 1) × Option (Fin d) → ℝ,
        ContinuousOn R W ∧
        MapsTo R W (stageCoords e n '' {x ∈ slice G n | c ≠ 0 ∨ x.weight n = 0}) ∧
        EqOn R id (stageCoords e n '' {x ∈ slice G n | c * x.weight n = x.weight n}) := by
  let s := readWeight lam c n (d := d)
  let S : (Fin (n + 1) × Option (Fin d) → ℝ) → ℝ := fun p => ∑ i, s p i
  have hs : ∀ i, Continuous fun p => s p i := fun i => continuous_readWeight lam c n hlam hb i
  have hS : Continuous S := continuous_finsetSum _ fun i _ => hs i
  let W := {p | 0 < S p}
  let wt : W → ℕ → ℝ := fun p i => if h : i < n + 1 then s p.1 ⟨i, h⟩ / S p.1 else 0
  let pt : W → Point G := fun p =>
    ofBound (wt p)
      (fun i => if h : i < n + 1 ∧ wt p i ≠ 0 then
        (if i = n then 1 else r (readCoord n p.1 ⟨i, h.1⟩)) else 1) (n + 1)
      (fun i => by
        simp only [wt]
        split
        exacts [div_nonneg (readWeight_nonneg lam c n hc hb _ _) p.2.le, le_rfl])
      (fun i hi => dif_neg (not_lt.2 hi))
      (by
        rw [← Fin.sum_univ_eq_sum_range (fun i => wt p i) (n + 1)]
        calc ∑ i : Fin (n + 1), wt p i = ∑ i, s p.1 i / S p.1 :=
              Finset.sum_congr rfl fun i _ => dif_pos i.2
          _ = 1 := by rw [← Finset.sum_div]; exact div_self p.2.ne')
      (fun i hi => dif_neg fun h => h.2 hi)
  have hpt : Continuous pt := by
    refine continuous_iff.2 fun i => ?_
    by_cases h : i < n + 1
    · refine ⟨?_, ?_⟩
      · change Continuous fun p : W => wt p i
        simp only [wt, dif_pos h]
        exact ((hs _).comp continuous_subtype_val).div (hS.comp continuous_subtype_val)
          fun p => p.2.ne'
      · have hcoord : ∀ p : W, wt p i ≠ 0 →
            (pt p).coord i = if i = n then 1 else r (readCoord n p.1 ⟨i, h⟩) :=
          fun p hp => dif_pos ⟨h, hp⟩
        by_cases hin : i = n
        · exact continuousOn_const.congr fun p hp => (hcoord p hp).trans (if_pos hin)
        refine ContinuousOn.congr ?_ fun p hp => (hcoord p hp).trans (if_neg hin)
        have hkey : ∀ p : W, wt p i ≠ 0 →
            p.1 (⟨i, h⟩, none) ≠ 0 ∧ readCoord n p.1 ⟨i, h⟩ ∈ U := by
          intro p hp
          simp only [wt, dif_pos h, div_ne_zero_iff] at hp
          have hp' := hp.1
          simp only [s, readWeight, if_neg hin] at hp'
          exact ⟨fun h0 => hp' (by rw [h0, max_self, zero_mul]),
            by_contra fun hU' => hp' (by rw [hlam0 _ hU', mul_zero])⟩
        refine hr.comp ?_ fun p hp => (hkey p hp).2
        refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun l => ?_)
        exact ((continuous_apply _).comp continuous_subtype_val).continuousOn.div
          ((continuous_apply _).comp continuous_subtype_val).continuousOn fun p hp => (hkey p hp).1
    · refine ⟨?_, fun p hp => absurd (dif_neg h) hp⟩
      change Continuous fun p : W => wt p i
      simp only [wt, dif_neg h]
      exact continuous_const
  have hmem : ∀ p : W, pt p ∈ slice G n ∧ (c ≠ 0 ∨ (pt p).weight n = 0) := by
    refine fun p => ⟨⟨fun i hi => dif_neg (not_lt.2 hi), ?_⟩, ?_⟩
    · change dite _ _ _ = (1 : G)
      split
      · exact if_pos rfl
      · rfl
    · refine (Classical.em (c = 0)).symm.imp id fun hc0 => ?_
      change wt p n = 0
      simp [wt, s, readWeight, hc0]
  have hfix : ∀ x ∈ {x ∈ slice G n | c * x.weight n = x.weight n},
      ∃ h : stageCoords e n x ∈ W, pt ⟨_, h⟩ = x := by
    rintro x ⟨hx, hxc⟩
    have hsx : ∀ i, s (stageCoords e n x) i = x.weight i :=
      readWeight_stageCoords e lam c n hlam1 hxc
    have hSx : S (stageCoords e n x) = 1 := by
      simp only [S, hsx]
      exact sum_weight_of_mem_stage hx.1
    refine ⟨show 0 < S _ by rw [hSx]; exact zero_lt_one, ?_⟩
    have hw : ∀ i : Fin (n + 1), wt ⟨stageCoords e n x, show 0 < S _ by
        rw [hSx]; exact zero_lt_one⟩ i = x.weight i := fun i => by
      refine (dif_pos i.2).trans ?_
      change s _ i / S _ = _
      rw [hsx, hSx, div_one]
    refine eq_of_mem_stage (hmem _).1.1 hx.1 hw fun i hi => ?_
    refine (dif_pos ⟨i.2, hi⟩).trans ?_
    split
    · next hin => rw [hin]; exact hx.2.symm
    · have hxi : x.weight i ≠ 0 := fun h => hi ((hw i).trans h)
      have : readCoord n (stageCoords e n x) i = e (x.coord i) := PiLp.ext fun l => by
        simp [readCoord, stageCoords, mul_div_cancel_left₀ _ hxi]
      rw [show (⟨(i : ℕ), i.2⟩ : Fin (n + 1)) = i from rfl, this, hre]
  refine ⟨W, isOpen_lt continuous_const hS, ?_,
    fun p => if h : p ∈ W then stageCoords e n (pt ⟨p, h⟩) else 0, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hfix x hx).1
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (he.comp hpt).congr fun p => ?_
    simp only [comp_apply, Set.domRestrict_apply, dif_pos p.2, Subtype.coe_eta]
  · intro p hp
    simp only [dif_pos hp]
    exact mem_image_of_mem _ (hmem _)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h, hx'⟩ := hfix x hx
    simp only [dif_pos h, hx', id_eq]

end Retraction

variable [CompactSpace G]

/-- For a compact Euclidean neighbourhood retract `G` the stage `n + 1` has coordinates in a finite
dimensional space in which the slice and the stage `n` are neighbourhood retracts. -/
theorem exists_slice_retractions (hG : IsEuclideanNeighborhoodRetract G) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (φ : Point G → ι → ℝ), Continuous φ ∧
      InjOn φ (stage G (n + 1)) ∧
      (∃ W, IsOpen W ∧ φ '' slice G n ⊆ W ∧
        ∃ R, ContinuousOn R W ∧ MapsTo R W (φ '' slice G n) ∧ EqOn R id (φ '' slice G n)) ∧
      ∃ W, IsOpen W ∧ φ '' stage G n ⊆ W ∧
        ∃ R, ContinuousOn R W ∧ MapsTo R W (φ '' stage G n) ∧ EqOn R id (φ '' stage G n) := by
  classical
  obtain ⟨d, e, he, U, hU, heU, r, hr, hrm, hrid⟩ := hG
  let r' : EuclideanSpace ℝ (Fin d) → G := fun v =>
    if h : ∃ g, e g = r v then h.choose else 1
  have hr'1 : ∀ v ∈ U, e (r' v) = r v := fun v hv => by
    have hex : ∃ g, e g = r v := hrm hv
    simp only [r', dif_pos hex]
    exact hex.choose_spec
  have hr' : ContinuousOn r' U := he.isInducing.continuousOn_iff.2 (hr.congr hr'1)
  have hre : ∀ g, r' (e g) = g := fun g => he.injective
    ((hr'1 _ (heU (mem_range_self g))).trans (hrid _ (mem_range_self g)))
  obtain ⟨lam, hlam1, hlam0, -, hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_range he.continuous) hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 heU)
  have hφ := continuous_stageCoords he.continuous n
  have key := fun c hc => exists_retraction_slice e lam c n hc hφ hr' hre lam.continuous hb
    (fun v hv => hlam0 hv) (fun g => hlam1 (mem_range_self g))
  refine ⟨Fin (n + 1) × Option (Fin d), inferInstance, stageCoords e n, hφ,
    injOn_stageCoords he.injective n, ?_, ?_⟩
  · obtain ⟨W, hW, hsub, R, hR, hRm, hRid⟩ := key 1 zero_le_one
    simp only [one_mul, and_true, ne_eq, one_ne_zero, not_false_eq_true, true_or] at hsub hRm hRid
    exact ⟨W, hW, hsub, R, hR, hRm, hRid⟩
  · obtain ⟨W, hW, hsub, R, hR, hRm, hRid⟩ := key 0 le_rfl
    have h1 : {x ∈ slice G n | (0 : ℝ) * x.weight n = x.weight n} = stage G n := by
      ext x
      exact ⟨fun h => (mem_stage_iff_weight h.1.1).2 (by simpa using h.2.symm),
        fun h => ⟨stage_subset_slice n h, by simp [h n le_rfl]⟩⟩
    have h2 : {x ∈ slice G n | (0 : ℝ) ≠ 0 ∨ x.weight n = 0} = stage G n := by
      ext x
      exact ⟨fun h => (mem_stage_iff_weight h.1.1).2 (h.2.resolve_left (· rfl)),
        fun h => ⟨stage_subset_slice n h, Or.inr (h n le_rfl)⟩⟩
    rw [h1] at hsub hRid
    rw [h2] at hRm
    exact ⟨W, hW, hsub, R, hR, hRm, hRid⟩

end FoundationalLemmas.FixedPoints
