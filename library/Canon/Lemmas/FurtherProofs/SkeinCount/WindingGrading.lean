/-
The skein of the annulus is graded by the winding numbers of links.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Winding
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Homfly.PlaneValue.Circle
import Canon.Lemmas.Homfly.Writhe.Crossing
import Canon.Lemmas.Homfly.Writhe.Twist
import Canon.Lemmas.FurtherProofs.SkeinCount.MeridianWrithe

/-!
# The grading of the skein of the annulus by winding numbers

A large circle through the axis is linked with a framed link in the thickened annulus as often as
the link winds around the axis. So the winding number of a link is half the difference of two
writhes, and as the writhe changes under the relations of the skein in the same way with the circle
and without it, all links of a relation have the same winding number.

## Main results

* `SkeinCount.exists_hasWinding`: every link has a winding number.
* `SkeinCount.hasWinding_iff_of_isotopic` and the same for the links of each relation.
* `SkeinCount.windingProj`: the projection of the skein to the part of one winding number.
-/

noncomputable section

namespace SkeinCount

open Set Function Homfly Skein MeasureTheory
open Complex (I)
open scoped ContDiff Real Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed curves of `T` and the circle of radius `r` through the axis. -/
def addMeridian (r : ℝ) (T : FramedCurves) : FramedCurves :=
  ⟨0, T.2.1 + 1, Fin.elim0, Fin.snoc T.2.2.2 (meridian r, Writhe.meridianField)⟩

/-- The heights of the closed curves of `T` have squares below `r`. -/
def IsLow (r : ℝ) (T : FramedCurves) : Prop :=
  ∀ j t, (T.2.2.2 j).1 t 2 ^ 2 < r

variable {r : ℝ} {T T' : FramedCurves}

/-- The curves of the link with the circle. -/
theorem addMeridian_curve (r : ℝ) (T : FramedCurves) :
    (fun j => ((addMeridian r T).2.2.2 j).1) = Fin.snoc (fun j => (T.2.2.2 j).1) (meridian r) := by
  funext j
  induction j using Fin.lastCases <;> simp [addMeridian]

/-- The fields of the link with the circle. -/
theorem addMeridian_field (r : ℝ) (T : FramedCurves) :
    (fun j => ((addMeridian r T).2.2.2 j).2) =
      Fin.snoc (fun j => (T.2.2.2 j).2) Writhe.meridianField := by
  funext j
  induction j using Fin.lastCases <;> simp [addMeridian]

/-- The writhe of the link with the circle. -/
private theorem writhe_addMeridian_eq (r : ℝ) (T : FramedCurves) : (addMeridian r T).writhe =
    Writhe.writhe (Fin.snoc (fun j => (T.2.2.2 j).1) (meridian r))
      (Fin.snoc (fun j => (T.2.2.2 j).2) Writhe.meridianField) := by
  rw [← addMeridian_curve, ← addMeridian_field]
  rfl

/-- The curves of a link of small height with the circle are framed. -/
theorem isFramed_addMeridian (hT : IsSurfaceTangle Annulus.region ∅ ∅ T) (hr : 2 ≤ r)
    (h : IsLow r T) : Writhe.IsFramed (Fin.snoc (fun j => (T.2.2.2 j).1) (meridian r))
      (Fin.snoc (fun j => (T.2.2.2 j).2) Writhe.meridianField) :=
  hT.isFramed.snoc_meridian (by linarith) fun j s t =>
    meridian_ne hr (hT.2.2.2.2.2.2.1 j s) (h j s) t

/-- A link of small height with the circle is a framed link over the plane. -/
theorem isSurfaceTangle_addMeridian (hT : IsSurfaceTangle Annulus.region ∅ ∅ T) (hr : 2 ≤ r)
    (h : IsLow r T) : IsSurfaceTangle univ ∅ ∅ (addMeridian r T) := by
  refine isSurfaceTangle_univ (addMeridian r T).2.2.2 ?_
  rw [addMeridian_curve, addMeridian_field]
  exact isFramed_addMeridian hT hr h

/-- The framed points of the link with the circle. -/
theorem points_addMeridian (hT : IsSurfaceTangle Annulus.region ∅ ∅ T) (hr : 2 ≤ r)
    (h : IsLow r T) : (addMeridian r T).points =
      T.points ∪ framedPointsOn (meridian r) Writhe.meridianField univ := by
  ext q
  rw [(isSurfaceTangle_addMeridian hT hr h).mem_points_iff, mem_union, hT.mem_points_iff,
    addMeridian]
  simp only [Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, framedPointsOn, mem_ofPred_eq,
    mem_univ, true_and]

/-- The winding numbers of the components of a framed link in the thickened annulus. -/
private theorem exists_winding (hT : IsSurfaceTangle Annulus.region ∅ ∅ T) (j : Fin T.2.1) :
    ∃ k : ℤ, ∫ t in (0 : ℝ)..1, deriv (fun t => shadow ((T.2.2.2 j).1 t)) t /
      shadow ((T.2.2.2 j).1 t) = 2 * π * I * k := by
  obtain ⟨-, k, -, -, -, hk⟩ := exists_log (contDiff_shadow.comp (hT.2.1 j).1)
    (fun t => congrArg shadow ((hT.2.1 j).2.2.1 t)) fun t h => by
      have := (Annulus.mem_thickening_region.1 (hT.2.2.2.2.2.2.1 j t)).1
      rw [show shadow _ = 0 from h, norm_zero] at this
      linarith
  exact ⟨k, hk⟩

/-- Every framed link in the thickened annulus has a winding number. -/
theorem exists_hasWinding (D : ClosedLink Annulus.region) : ∃ k, HasWinding D k := by
  choose k hk using exists_winding D.2
  refine ⟨∑ j, k j, ?_⟩
  rw [HasWinding, Finset.sum_congr rfl fun j _ => hk j]
  push_cast
  rw [Finset.mul_sum]

/-- **The writhe of a link with a circle through the axis** sees the winding number of the link. -/
theorem HasWinding.writhe_addMeridian {D : ClosedLink Annulus.region} {k : ℤ} (hk : HasWinding D k)
    (hr : 2 ≤ r) (h : IsLow r D.1) : (addMeridian r D.1).writhe = D.1.writhe - 2 * k := by
  choose l hl using exists_winding D.2
  have hsum : ∑ j, l j = k := by
    rw [HasWinding, Finset.sum_congr rfl fun j _ => hl j, ← Finset.mul_sum] at hk
    exact_mod_cast mul_left_cancel₀ (by simp [Real.pi_ne_zero]) hk
  have h1 := Writhe.writhe_snoc D.2.isFramed (isFramed_addMeridian D.2 hr h) (l := fun j => -l j)
    (fun j => by
      rw [gaussLinking_meridian (D.2.2.1 j).1 (D.2.2.1 j).2.2.1 (D.2.2.2.2.2.2.2.1 j) hr (h j)
        (hl j)]
      push_cast
      ring)
    fun ε => Writhe.gaussLinking_meridianField r (-ε) ε
  rw [writhe_addMeridian_eq, h1, Finset.sum_neg_distrib, hsum, mul_neg, ← sub_eq_add_neg]
  rfl

/-- A link has one winding number. -/
theorem HasWinding.unique {D : ClosedLink Annulus.region} {k l : ℤ} (hk : HasWinding D k)
    (hl : HasWinding D l) : k = l := by
  have h := hk.symm.trans hl
  exact_mod_cast mul_left_cancel₀ (by simp [Real.pi_ne_zero]) h

/-- Links whose writhes change equally by the circle have the same winding numbers. -/
private theorem hasWinding_iff {D D' : ClosedLink Annulus.region} (hr : 2 ≤ r) (h : IsLow r D.1)
    (h' : IsLow r D'.1) (e : (addMeridian r D.1).writhe - D.1.writhe =
      (addMeridian r D'.1).writhe - D'.1.writhe) (k : ℤ) : HasWinding D k ↔ HasWinding D' k := by
  obtain ⟨l, hl⟩ := exists_hasWinding D
  obtain ⟨l', hl'⟩ := exists_hasWinding D'
  obtain rfl : l = l' := by
    rw [hl.writhe_addMeridian hr h, hl'.writhe_addMeridian hr h'] at e
    omega
  exact ⟨fun h => h.unique hl ▸ hl', fun h => h.unique hl' ▸ hl⟩

/-- The heights of a link are bounded. -/
private theorem eventually_isLow (hT : IsSurfaceTangle Annulus.region ∅ ∅ T) :
    ∀ᶠ r in Filter.atTop, IsLow r T := by
  refine Filter.eventually_all.2 fun j => ?_
  have hc : Continuous fun t => (T.2.2.2 j).1 t 2 ^ 2 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (hT.2.1 j).1.continuous).pow 2
  have hp : Periodic (fun t => (T.2.2.2 j).1 t 2 ^ 2) 1 := fun t => by
    simp only [(hT.2.1 j).2.2.1 t]
  obtain ⟨B, hB⟩ := (hp.compact_of_continuous one_ne_zero hc).bddAbove
  filter_upwards [Filter.eventually_gt_atTop B] with r hr t using (hB ⟨t, rfl⟩).trans_lt hr

variable {φ : R3 → R3} {P : Set (R3 × R3 × R3)}

/-- The heights of a cube are bounded. -/
private theorem eventually_cube (hφ : IsChartIn (thickening Annulus.region) φ) :
    ∀ᶠ r in Filter.atTop, ∀ p ∈ φ '' standardBall, p 2 ^ 2 < r := by
  obtain ⟨B, hB⟩ := ((isCompact_standardBall.image hφ.1.1.continuous).image
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.pow 2)).bddAbove
  filter_upwards [Filter.eventually_gt_atTop B] with r hr p hp using (hB ⟨p, hp, rfl⟩).trans_lt hr

/-- The circle does not meet a cube of small height. -/
private theorem disjoint_meridian (hφ : IsChartIn (thickening Annulus.region) φ) (hr : 2 ≤ r)
    (h : ∀ p ∈ φ '' standardBall, p 2 ^ 2 < r) :
    Disjoint (framedPointsOn (meridian r) Writhe.meridianField univ)
      (Prod.fst ⁻¹' (φ '' standardBall)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨t, -, a, e, b, -, -, rfl⟩ hp
  exact meridian_ne hr (hφ.2 hp) (h _ hp) t rfl

/-- The pictures in the cube stay when the circle is added. -/
private theorem showsPicture_addMeridian (hT : IsSurfaceTangle Annulus.region ∅ ∅ T) (hr : 2 ≤ r)
    (hT' : IsLow r T) (hφ : IsChartIn (thickening Annulus.region) φ)
    (h : ∀ p ∈ φ '' standardBall, p 2 ^ 2 < r) (hP : ShowsPicture φ P T) :
    ShowsPicture φ P (addMeridian r T) := by
  rw [ShowsPicture, points_addMeridian hT hr hT', union_inter_distrib_right,
    (disjoint_meridian hφ hr h).inter_eq, union_empty]
  exact hP

/-- Links that agree outside the cube do so with the circle. -/
private theorem agreeOff_addMeridian (hT : IsSurfaceTangle Annulus.region ∅ ∅ T)
    (hT' : IsSurfaceTangle Annulus.region ∅ ∅ T') (hr : 2 ≤ r) (h : IsLow r T) (h' : IsLow r T')
    (ha : AgreeOff φ T T') : AgreeOff φ (addMeridian r T) (addMeridian r T') := by
  rw [AgreeOff, points_addMeridian hT hr h, points_addMeridian hT' hr h', union_sdiff_distrib, ha,
    union_sdiff_distrib]

variable {D D' : ClosedLink Annulus.region}

/-- A change in a cube which always changes the writhe by the same number keeps the winding
number. -/
private theorem hasWinding_iff_of_pictures {P P' : Set (R3 × R3 × R3)} {m : ℤ}
    (hw : ∀ (F : Set ℂ) (T T' : ClosedLink F), ShowsPicture φ P T → ShowsPicture φ P' T' →
      AgreeOff φ T T' → T.1.writhe - T'.1.writhe = m)
    (hφ : IsChartIn (thickening Annulus.region) φ) (h : ShowsPicture φ P D)
    (h' : ShowsPicture φ P' D') (ha : AgreeOff φ D D') (k : ℤ) :
    HasWinding D k ↔ HasWinding D' k := by
  obtain ⟨r, hr, hD, hD', hB⟩ := ((Filter.eventually_ge_atTop 2).and ((eventually_isLow D.2).and
    ((eventually_isLow D'.2).and (eventually_cube hφ)))).exists
  refine hasWinding_iff hr hD hD' ?_ k
  have h1 := hw _ D D' h h' ha
  have h2 : (addMeridian r D.1).writhe - (addMeridian r D'.1).writhe = m :=
    hw univ ⟨_, isSurfaceTangle_addMeridian D.2 hr hD⟩ ⟨_, isSurfaceTangle_addMeridian D'.2 hr hD'⟩
      (showsPicture_addMeridian D.2 hr hD hφ hB h) (showsPicture_addMeridian D'.2 hr hD' hφ hB h')
      (agreeOff_addMeridian D.2 D'.2 hr hD hD' ha)
  omega

/-- **Isotopic links have the same winding number.** -/
theorem hasWinding_iff_of_isotopic (h : FramedCurves.Isotopic _ D D') (k : ℤ) :
    HasWinding D k ↔ HasWinding D' k := by
  have hw := writhe_eq_of_isotopic h
  obtain ⟨m, n, a, af, c, cf, -, hc, hadm, h0, h1⟩ := h
  set T : ℝ → FramedCurves := fun u => ⟨m, n, fun i => (a u i, af u i), fun j => (c u j, cf u j)⟩
    with hT
  have hlow : ∀ᶠ r in Filter.atTop, ∀ u ∈ Icc (0 : ℝ) 1, IsLow r (T u) := by
    have h2 : ∀ j : Fin n, ∀ᶠ r in Filter.atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, c u j t 2 ^ 2 < r := by
      intro j
      obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (f := fun p : ℝ × ℝ => c p.1 j p.2 2 ^ 2)
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (hc j).1.continuous).pow 2).continuousOn).bddAbove
      filter_upwards [Filter.eventually_gt_atTop B] with r hr u hu t
      have hp : Periodic (c u j) 1 := ((hadm u hu).2.1 j).2.2.1
      rw [show c u j t = c u j (Int.fract t) by
        rw [Int.fract]; simpa using (hp.sub_int_mul_eq (x := t) ⌊t⌋).symm]
      exact (hB ⟨(u, Int.fract t), ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩).trans_lt
        hr
    filter_upwards [Filter.eventually_all.2 h2] with r hr u hu j t using hr j u hu t
  obtain ⟨r, hr, hD, hD', hu⟩ := ((Filter.eventually_ge_atTop 2).and ((eventually_isLow D.2).and
    ((eventually_isLow D'.2).and hlow))).exists
  refine hasWinding_iff hr hD hD' ?_ k
  have e : ∀ u ∈ Icc (0 : ℝ) 1, ∀ D : ClosedLink Annulus.region, IsLow r D.1 →
      (T u).points = D.1.points → (addMeridian r (T u)).writhe = (addMeridian r D.1).writhe :=
    fun u hu' D hD he => (isSurfaceTangle_addMeridian (hadm u hu') hr (hu u hu')).writhe_eq
      (isSurfaceTangle_addMeridian D.2 hr hD) (by
        rw [points_addMeridian (hadm u hu') hr (hu u hu'), points_addMeridian D.2 hr hD, he])
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hf := isFramed_addMeridian D.2 hr hD
  have hm := hf.contDiff (Fin.last _)
  have hm' := hf.contDiff_field (Fin.last _)
  rw [Fin.snoc_last] at hm hm'
  rw [hw, ← e 0 h01.1 D hD h0, ← e 1 h01.2 D' hD' h1, writhe_addMeridian_eq, writhe_addMeridian_eq]
  refine congrArg (· - _) (Writhe.writhe_eq_of_family (C := fun u => Fin.snoc (c u) (meridian r))
    (V := fun u => Fin.snoc (cf u) Writhe.meridianField) (fun i => ?_) (fun i => ?_)
    fun u hu' => isFramed_addMeridian (hadm u hu') hr (hu u hu'))
  · induction i using Fin.lastCases with
    | last => simpa [comp_def] using hm.comp contDiff_snd
    | cast i => simpa using (hc i).1
  · induction i using Fin.lastCases with
    | last => simpa [comp_def] using hm'.comp contDiff_snd
    | cast i => simpa using (hc i).2

/-- Links of the same class have the same winding number. -/
theorem hasWinding_iff_of_mk_eq (h : Quot.mk (FramedCurves.Isotopic
    (IsSurfaceTangle Annulus.region ∅ ∅)) D = Quot.mk _ D') (k : ℤ) :
    HasWinding D k ↔ HasWinding D' k := by
  have e := Quot.eqvGen_exact h
  clear h
  induction e with
  | rel _ _ h => exact hasWinding_iff_of_isotopic h k
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The links of the crossing relation have one winding number.** -/
theorem hasWinding_iff_of_crossing {Dp Dm D₀ : ClosedLink Annulus.region}
    (hφ : IsChartIn (thickening Annulus.region) φ) (hp : ShowsPicture φ positiveCrossing Dp)
    (hm : ShowsPicture φ negativeCrossing Dm) (h₀ : ShowsPicture φ orientedSmoothing D₀)
    (ham : AgreeOff φ Dp Dm) (ha₀ : AgreeOff φ Dp D₀) (k : ℤ) :
    (HasWinding Dp k ↔ HasWinding D₀ k) ∧ (HasWinding Dm k ↔ HasWinding D₀ k) :=
  ⟨hasWinding_iff_of_pictures (fun _ T T' => writhe_sub_of_positiveCrossing hφ.1 T.2 T'.2) hφ hp h₀
    ha₀ k, hasWinding_iff_of_pictures (fun _ T T' => writhe_sub_of_negativeCrossing hφ.1 T.2 T'.2)
    hφ hm h₀ (ham.symm.trans ha₀) k⟩

/-- **A turn of the framing keeps the winding number.** -/
theorem hasWinding_iff_of_twistedStrand (hφ : IsChartIn (thickening Annulus.region) φ)
    (h : ShowsPicture φ (twistedStrand 1) D) (h' : ShowsPicture φ (twistedStrand 0) D')
    (ha : AgreeOff φ D D') (k : ℤ) : HasWinding D k ↔ HasWinding D' k :=
  hasWinding_iff_of_pictures (fun _ T T' => writhe_sub_of_twistedStrand hφ.1 T.2 T'.2) hφ h h' ha k

/-- **A trivial circle keeps the winding number.** -/
theorem hasWinding_iff_of_trivialCircle (hφ : IsChartIn (thickening Annulus.region) φ)
    (h : ShowsPicture φ ∅ D) (h' : ShowsPicture φ trivialCircle D') (ha : AgreeOff φ D D') (k : ℤ) :
    HasWinding D k ↔ HasWinding D' k :=
  hasWinding_iff_of_pictures (m := 0) (fun _ _ _ h h' ha =>
    sub_eq_zero.2 (writhe_eq_of_trivialCircle hφ.1 h h' ha).symm) hφ h h' ha k

/-! ### The projections -/

section Projection

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) (k : ℤ)

open scoped Classical in
/-- The class of a link, if it winds `k` times around the axis, and `0` otherwise. -/
private def partOf : Quot (FramedCurves.Isotopic (IsSurfaceTangle Annulus.region ∅ ∅)) →
    ClosedSkein Annulus.region x v z :=
  Quot.lift (fun D => if HasWinding D k then ClosedSkein.mk x v z D else 0) fun D D' h => by
    rw [hasWinding_iff_of_isotopic h k, ClosedSkein.mk, ClosedSkein.mk, Quot.sound h]

/-- The class of a multiple of a link. -/
private theorem proj_single (D : ClosedLink Annulus.region) (c : R) :
    ClosedSkein.proj _ x v z (Finsupp.single (Quot.mk _ D) c) = c • ClosedSkein.mk x v z D := by
  rw [ClosedSkein.mk, ← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul,
    mul_one]
  rfl

/-- The relations hold in the skein. -/
private theorem proj_relator {w : Quot (FramedCurves.Isotopic
    (IsSurfaceTangle Annulus.region ∅ ∅)) →₀ R} (hw : w ∈ skeinRelators (thickening Annulus.region)
      _ x v z ∪ circleRelators Annulus.region v z) : ClosedSkein.proj _ x v z w = 0 := by
  rw [← map_zero (ClosedSkein.proj Annulus.region x v z)]
  exact ClosedSkein.proj_eq_proj_iff.2 (Submodule.subset_span (by rwa [sub_zero]))

/-- **The projection of the skein of the annulus to the links that wind `k` times around the
axis.** -/
def windingProj : ClosedSkein Annulus.region x v z →ₗ[R] ClosedSkein Annulus.region x v z :=
  Submodule.liftQ _ (Finsupp.linearCombination R (partOf x v z k)) (Submodule.span_le.2 (by
    intro w hw
    have h0 := proj_relator x v z hw
    obtain (⟨φ, Tp, Tm, Tz, hφ, hp, hm, h₀, ham, ha₀, rfl⟩ | ⟨φ, T, T', hφ, h, h', ha, rfl⟩) |
      ⟨φ, T, T', hφ, h, h', ha, rfl⟩ := hw <;>
      simp only [map_sub, proj_single, SetLike.mem_coe, LinearMap.mem_ker,
        Finsupp.linearCombination_single, partOf] at h0 ⊢
    · rw [(hasWinding_iff_of_crossing hφ hp hm h₀ ham ha₀ k).1,
        (hasWinding_iff_of_crossing hφ hp hm h₀ ham ha₀ k).2]
      split_ifs
      exacts [h0, by simp]
    · rw [hasWinding_iff_of_twistedStrand hφ h h' ha k]
      split_ifs
      exacts [h0, by simp]
    · rw [hasWinding_iff_of_trivialCircle hφ h h' ha k]
      split_ifs
      exacts [h0, by simp]))

variable {k} {D : ClosedLink Annulus.region}

/-- The projection keeps the links that wind `k` times. -/
theorem windingProj_mk (h : HasWinding D k) :
    windingProj x v z k (ClosedSkein.mk x v z D) = ClosedSkein.mk x v z D := by
  show Finsupp.linearCombination R (partOf x v z k) (Finsupp.single (Quot.mk _ D) 1) = _
  rw [Finsupp.linearCombination_single, one_smul, partOf]
  exact if_pos h

/-- The projection removes the links with another winding number. -/
theorem windingProj_mk_of_ne {l : ℤ} (h : HasWinding D l) (hl : l ≠ k) :
    windingProj x v z k (ClosedSkein.mk x v z D) = 0 := by
  show Finsupp.linearCombination R (partOf x v z k) (Finsupp.single (Quot.mk _ D) 1) = _
  rw [Finsupp.linearCombination_single, one_smul, partOf]
  exact if_neg fun h' => hl (h.unique h')

end Projection

end SkeinCount
