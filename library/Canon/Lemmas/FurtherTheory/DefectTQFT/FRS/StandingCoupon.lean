/-
A coupon that stands in the connecting manifold of the disc.
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.FRS.ConnectingGraph

/-!
# A standing coupon

Over a piece of the diameter of the flat disc a square stands across the middle slice of the
connecting manifold.  A ribbon comes up to its lower edge from the lower sheet of the double, and
another one goes on from its upper edge to the upper sheet.

## Main definitions

* `FurtherTheory.StandingCoupon.foot`: the projection of the square to the disc.
* `FurtherTheory.StandingCoupon.network`: the coupon coloured by a morphism, with its two ribbons.
-/

open CategoryTheory MonoidalCategory Set Module DefectTQFT DefectTQFT.FRS DefectTQFT.FlatDisc
open FurtherTheory.ConnectingGraph
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FurtherTheory.StandingCoupon

/-- The foot of the coupon in coordinates. -/
def footMap (q : ℝ × ℝ) : ℝ × ℝ := (q.1 / 4 - 1 / 8, 0)

/-- The projection of the coupon to the disc, a piece of the diameter. -/
def foot (q : ℝ × ℝ) : Carrier := flatPt (footMap q)

theorem contDiff_footMap : ContDiff ℝ ∞ footMap := by
  unfold footMap
  fun_prop

theorem mapsTo_footMap : MapsTo footMap unitSquare disc := fun q hq => by
  obtain ⟨⟨h0, h1⟩, -⟩ := hq
  show (q.1 / 4 - 1 / 8) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
  nlinarith

theorem contMDiffOn_foot : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ foot unitSquare :=
  mfderivWithin_flatPt_comp_mem contDiff_footMap mapsTo_footMap

theorem foot_interior {q : ℝ × ℝ} (hq : q ∈ unitSquare) : foot q ∈ (𝓡∂ 2).interior Carrier := by
  rw [mem_interior_iff, foot, flatCoord_flatPt (mapsTo_footMap hq)]
  obtain ⟨⟨h0, h1⟩, -⟩ := hq
  show (q.1 / 4 - 1 / 8) ^ 2 + (0 : ℝ) ^ 2 < 1
  nlinarith

theorem foot_eq {q q' : ℝ × ℝ} (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare)
    (h : foot q = foot q') : q.1 = q'.1 := by
  have := congrArg Prod.fst (flatPt_injOn (mapsTo_footMap hq) (mapsTo_footMap hq') h)
  simp only [footMap] at this
  linarith

theorem flatDeriv_foot {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    flatDeriv (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) foot unitSquare q v) = (v.1 / 4, 0) := by
  refine (flatDeriv_comp contDiff_footMap mapsTo_footMap hq (uniqueDiff_square hq) v).trans ?_
  have h : HasFDerivAt footMap (((4⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) q := by
    refine HasFDerivAt.prodMk ?_ (hasFDerivAt_const _ _)
    have := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)).const_smul (4⁻¹ : ℝ)
    refine (this.sub_const (1 / 8)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp [div_eq_inv_mul]
  rw [h.fderiv]
  simp [div_eq_inv_mul]

theorem squareDeriv_foot_up {q : ℝ × ℝ} (hq : q ∈ unitSquare) : squareDeriv foot q (0, 1) = 0 :=
  eq_zero_of_flatDeriv ((flatDeriv_foot hq _).trans (by simp))

theorem squareDeriv_foot_ne_zero {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    squareDeriv foot q (1, 0) ≠ 0 := fun h => by
  have h1 := flatDeriv_foot hq (1, 0)
  rw [show mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) foot unitSquare q (1, 0) = 0 from h] at h1
  have h2 := congrArg Prod.fst
    ((map_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord (foot q))).symm.trans h1)
  exact absurd (show (0 : ℝ) = 1 / 4 from h2) (by norm_num)

theorem spaceSquareDeriv_foot (c : ℝ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    spaceSquareDeriv foot (fun q => c * (2 * q.2 - 1)) q (1, 0) = (squareDeriv foot q (1, 0), 0) ∧
      spaceSquareDeriv foot (fun q => c * (2 * q.2 - 1)) q (0, 1) = (0, 2 * c) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => c * (2 * q.2 - 1))
      (c • (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul 2).sub_const 1).const_mul c
  rw [spaceSquareDeriv, spaceSquareDeriv, h.hasFDerivWithinAt.fderivWithin (uniqueDiff_square hq),
    squareDeriv_foot_up hq]
  exact ⟨Prod.ext rfl (by simp), Prod.ext rfl (by simp [mul_comm])⟩

/-- The middle of the foot. -/
def centre : Carrier := foot (1 / 2, 0)

/-- The vertical line over the centre, from the height `a` to the height `b`. -/
def line (a b s : ℝ) : Carrier × ℝ := (centre, a + (b - a) * s)

theorem contMDiff_line (a b : ℝ) : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (line a b) :=
  contMDiff_const.prodMk (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff

theorem curveVelocity_line (a b : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (line a b) s = (0, b - a) := by
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (line a b) (Icc 0 1) s
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (b - a))) :=
    (hasMFDerivWithinAt_const centre (Icc 0 1) s).prodMk
      (((((hasDerivAt_id s).const_mul (b - a)).const_add a).hasDerivWithinAt.congr_deriv
        (mul_one _)).hasFDerivWithinAt.hasMFDerivWithinAt)
  rw [curveVelocity, hd.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn s hs)]
  exact Prod.ext rfl (one_mul _)

theorem continuous_framing (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun s => (⟨line a b s, (u, 0)⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Carrier × ℝ)) :=
  (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := Carrier)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := 0)).continuous.comp
    ((continuous_const (y := (⟨centre, u⟩ : TangentBundle (𝓡∂ 2) Carrier))).prodMk
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        (continuous_const (y := (0 : ℝ))))))

section Ends

variable {c R : ℝ}

/-- The lower ends of the two ribbons. -/
def lower (c R : ℝ) : Fin 2 → ℝ := ![-R, c]

/-- The upper ends of the two ribbons. -/
def upper (c R : ℝ) : Fin 2 → ℝ := ![-c, R]

theorem lower_lt_upper (h : c < R) (r : Fin 2) : lower c R r < upper c R r := by
  fin_cases r <;> simpa [lower, upper] using h

/-- The ribbons reach the heights `±R` at their free ends only. -/
theorem line_sq (hc : 0 < c) (h : c < R) (r : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (line (lower c R r) (upper c R r) s).2 ^ 2 ≤ R ^ 2 ∧
      ((line (lower c R r) (upper c R r) s).2 ^ 2 = R ^ 2 ↔ s = level (decide (r = 1))) := by
  obtain ⟨h0, h1⟩ := hs
  have key (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : (R - (R - c) * t) ^ 2 ≤ R ^ 2 ∧
      ((R - (R - c) * t) ^ 2 = R ^ 2 ↔ t = 0) := by
    have e1 : (R - (R - c) * t) ^ 2 = R ^ 2 - (R - c) * t * (R + c + (R - c) * (1 - t)) := by ring
    have e2 : 0 ≤ (R - c) * t := mul_nonneg (by linarith) ht
    have e3 : 0 < R + c + (R - c) * (1 - t) := by
      have := mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 ht1)
      linarith
    rw [e1]
    refine ⟨by nlinarith, fun h' => ?_, fun h' => by rw [h']; ring⟩
    have := (mul_eq_zero.1 (sub_eq_self.1 h')).resolve_right e3.ne'
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  fin_cases r
  · have e : (line (lower c R 0) (upper c R 0) s).2 ^ 2 = (R - (R - c) * s) ^ 2 := by
      simp [line, lower, upper]
      ring
    simpa [e, level] using key s h0 h1
  · have := key (1 - s) (by linarith) (by linarith)
    rw [sub_eq_zero, eq_comm (a := (1 : ℝ))] at this
    have e : (line (lower c R 1) (upper c R 1) s).2 ^ 2 = (R - (R - c) * (1 - s)) ^ 2 := by
      simp [line, lower, upper]
      ring
    simpa [e, level] using this

/-- The first ribbon is below the coupon and the second one above it, and each of them comes to the
height of its edge at its attached end only. -/
theorem line_side (h : c < R) (r : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    c ≤ (if r = 1 then 1 else -1) * (line (lower c R r) (upper c R r) s).2 ∧
      ((if r = 1 then 1 else -1) * (line (lower c R r) (upper c R r) s).2 = c ↔
        s = level (decide (r = 0))) := by
  obtain ⟨h0, h1⟩ := hs
  have hcR : 0 < R - c := sub_pos.2 h
  fin_cases r
  · have e : -(line (lower c R 0) (upper c R 0) s).2 = c + (R - c) * (1 - s) := by
      simp [line, lower, upper]
      ring
    have := mul_nonneg hcR.le (sub_nonneg.2 h1)
    simp [e, hcR.ne', level, this, sub_eq_zero, eq_comm (a := s)]
  · have e : (line (lower c R 1) (upper c R 1) s).2 = c + (R - c) * s := by
      simp [line, lower, upper]
    have := mul_nonneg hcR.le h0
    simp [e, hcR.ne', level, this]

/-- The ribbons are attached to the standing coupon. -/
theorem isAttachedOver_line {o : Manifold.Orientation (𝓡∂ 2) Carrier} (hc : 0 < c) (hcR : c < R)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ∀ y ∈ Icc (0 : ℝ) 1,
      IsPositivePair o centre u (squareDeriv foot (1 / 2, y) (1, 0))) (r : Fin 2) :
    IsAttachedOver o (line (lower c R r) (upper c R r)) (fun _ => (u, 0)) foot
      (fun q => c * (2 * q.2 - 1)) (decide (r = 0)) (decide (r = 1)) (1 / 2) := by
  have hy : level (decide (r = 1)) ∈ Icc (0 : ℝ) 1 := by fin_cases r <;> simp [level]
  have hs : level (decide (r = 0)) ∈ Icc (0 : ℝ) 1 := by fin_cases r <;> simp [level]
  have hq : ((1 / 2 : ℝ), level (decide (r = 1))) ∈ unitSquare := ⟨by norm_num, hy⟩
  obtain ⟨e1, e2⟩ := spaceSquareDeriv_foot c hq
  refine ⟨Prod.ext rfl ?_, ⟨0, (R - c) / (2 * c), div_pos (sub_pos.2 hcR) (by positivity), ?_⟩, ?_⟩
  · fin_cases r <;> simp [line, lower, upper, level]
    ring
  · rw [e1, e2, curveVelocity_line _ _ hs]
    refine Prod.ext (by simp) ?_
    fin_cases r <;> simp [lower, upper, outward] <;> field_simp
    ring
  · rw [e1, e2]
    exact isPositiveTriple_side (hu _ hy) (by positivity)

end Ends

/-- The graph of a coupon with one ribbon at each base, both running upwards. -/
abbrev graph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := if top then [(1, false)] else [(0, true)]
  legs_nodup := by decide
  legs_disjoint := by unfold List.Disjoint; decide
  annular_not_leg _ _ _ _ h := by simp at h

theorem isFree_iff {r : Fin 2} {e : Bool} : graph.IsFree (r, e) ↔ e = decide (r = 1) := by
  revert r e
  unfold RibbonGraphB.IsFree
  decide

section Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M : Mod C A}

/-- The coupon coloured by `f`, standing between the heights `-c` and `c`, with a ribbon up to it
from the lower sheet of the double and one from it to the upper sheet. -/
def network (D : Double (bareSheet (k := k) M)) {U V : C} (f : U ⟶ V) {c R : ℝ} (hc : 0 < c)
    (hcR : c < R) (hR : R ^ 2 = D.height centre) (hD : ∀ q ∈ unitSquare, c ^ 2 < D.height (foot q))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ∀ y ∈ Icc (0 : ℝ) 1, IsPositivePair
      (bareSheet (k := k) M).orientation centre u (squareDeriv foot (1 / 2, y) (1, 0))) :
    Network (bareSheet (k := k) M) (some D) where
  graph := graph
  colouring := ⟨![U, V], fun _ => f⟩
  kind _ q := c * (2 * q.2 - 1)
  strand r := line (lower c R r) (upper c R r)
  framing _ _ := (u, 0)
  plaque _ := foot
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn r := (contMDiff_line _ _).contMDiffOn
  framing_continuousOn r := (continuous_framing _ _ u).continuousOn
  framing_independent r s hs := by
    refine ⟨?_, (line_sq hc hcR r hs).1.trans_eq hR, ?_⟩
    · have hu0 : u ≠ 0 := (linearIndependent_of_isPositivePair (hu 0 (by simp))).ne_zero 0
      erw [curveVelocity_line _ _ hs]
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj (show (a • (0 : EuclideanSpace ℝ (Fin 2)) + b • u,
        a * (upper c R r - lower c R r) + b * 0) = (0, 0) from hab)
      exact ⟨by simpa [(sub_pos.2 (lower_lt_upper hcR r)).ne'] using h2, by simpa [hu0] using h1⟩
    · refine (hR ▸ (line_sq hc hcR r hs).2 : _).trans ?_
      exact ⟨fun h => ⟨_, h, isFree_iff.2 rfl⟩, fun ⟨e, he, hf⟩ => isFree_iff.1 hf ▸ he⟩
  plaque_contMDiffOn _ := contMDiffOn_foot
  plaque_interior _ _ hq := foot_interior hq
  plaque_positive _ q hq := by
    refine ⟨ContDiff.contDiffWithinAt (by fun_prop), ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := spaceSquareDeriv_foot c hq
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have h0 := (show a • spaceSquareDeriv foot (fun q => c * (2 * q.2 - 1)) q (1, 0) +
        b • spaceSquareDeriv foot (fun q => c * (2 * q.2 - 1)) q (0, 1) = 0 from hab)
      rw [e1, e2] at h0
      obtain ⟨h1, h2⟩ := Prod.mk.inj (show (a • squareDeriv foot q (1, 0) +
        b • (0 : EuclideanSpace ℝ (Fin 2)), a * 0 + b * (2 * c)) = (0, 0) from h0)
      rw [smul_zero, add_zero] at h1
      exact ⟨(smul_eq_zero.1 h1).resolve_right (squareDeriv_foot_ne_zero hq),
        by simpa [hc.ne'] using h2⟩
    · refine lt_of_le_of_lt ?_ (hD q hq)
      obtain ⟨-, h0, h1⟩ := hq
      show (c * (2 * q.2 - 1)) ^ 2 ≤ c ^ 2
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg c) (by nlinarith)
  plaque_injective c₁ c₂ q hq q' hq' e := by
    refine ⟨Subsingleton.elim (α := Fin 1) c₁ c₂, Prod.ext (foot_eq hq hq' e.1) ?_⟩
    have := mul_left_cancel₀ hc.ne' e.2
    linarith
  strand_injective r r' s hs s' hs' e := by
    have h2 := congrArg Prod.snd e
    have k1 := (line_side hcR r hs).1
    have k2 := (line_side hcR r' hs').1
    obtain rfl : r = r' := by
      rw [h2] at k1
      revert k1 k2
      generalize (line (lower c R r') (upper c R r') s').2 = t
      fin_cases r <;> fin_cases r' <;> simp <;> intros <;> linarith
    exact ⟨rfl, mul_left_cancel₀ (sub_pos.2 (lower_lt_upper hcR r)).ne' (add_left_cancel h2)⟩
  strand_plaque r c₁ s hs q hq e := by
    have h2 : (line (lower c R r) (upper c R r) s).2 = c * (2 * q.2 - 1) := congrArg Prod.snd e
    obtain ⟨k1, k2⟩ := line_side hcR r hs
    obtain ⟨-, h0, h1⟩ := hq
    rw [h2] at k1 k2
    have h3 := mul_nonneg hc.le h0
    have h4 := mul_nonneg hc.le (sub_nonneg.2 h1)
    fin_cases r <;> simp at k1 k2
    · have h5 := (mul_eq_zero.1 (show c * q.2 = 0 by linarith)).resolve_left hc.ne'
      exact ⟨true, false, by simp, k2.1 (by rw [h5]; ring), h5⟩
    · have h5 := (mul_eq_zero.1 (show c * (1 - q.2) = 0 by linarith)).resolve_left hc.ne'
      have h6 : q.2 = 1 := (sub_eq_zero.1 h5).symm
      exact ⟨false, true, by simp, k2.1 (by rw [h6]; ring), h6⟩
  legs_attached c₁ top := by
    have key := isAttachedOver_line hc hcR hu
    cases top
    · exact ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num, .cons (key 0) .nil⟩
    · exact ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num, .cons (key 1) .nil⟩

omit [RightRigidCategory C] in
/-- There is room for the coupon in every double. -/
theorem exists_bound (D : Double (bareSheet (k := k) M)) : ∃ c > (0 : ℝ), c < √(D.height centre) ∧
    ∀ q ∈ unitSquare, c ^ 2 < D.height (foot q) := by
  have hcont : ContinuousOn (fun q => D.height (foot q)) unitSquare :=
    D.isBoundaryDefining.contMDiff.continuous.comp_continuousOn contMDiffOn_foot.continuousOn
  have h00 : ((1 / 2 : ℝ), (0 : ℝ)) ∈ unitSquare := by norm_num [unitSquare]
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨_, h00⟩ hcont
  have h0 : 0 < D.height (foot q₀) := by
    have h1 := foot_interior hq₀
    rw [← ModelWithCorners.compl_boundary] at h1
    exact (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h2 =>
      h1 ((D.isBoundaryDefining.eq_zero_iff _).1 h2)
  have h3 (q) (hq : q ∈ unitSquare) : (√(D.height (foot q₀)) / 2) ^ 2 < D.height (foot q) := by
    refine lt_of_lt_of_le ?_ (hmin hq)
    rw [div_pow, Real.sq_sqrt h0.le]
    linarith
  exact ⟨√(D.height (foot q₀)) / 2, by positivity, Real.lt_sqrt_of_sq_lt (h3 _ h00), h3⟩

/-- There is a direction on the front side of the coupon. -/
theorem exists_front : ∃ u : EuclideanSpace ℝ (Fin 2), ∀ y ∈ Icc (0 : ℝ) 1,
    IsPositivePair BordismB.planarDisc.orientation centre u
      (squareDeriv foot (1 / 2, y) (1, 0)) := by
  have h {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ((1 / 2 : ℝ), y) ∈ unitSquare := ⟨by norm_num, hy⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨u, hu, -⟩ := exists_isPositivePair BordismB.planarDisc.orientation centre
    (squareDeriv_foot_ne_zero (h h0))
  have key {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
      IsPositivePair BordismB.planarDisc.orientation centre u
        (squareDeriv foot (1 / 2, y) (1, 0)) ↔
      (flatDeriv u).1 * 0 - (flatDeriv u).2 * (1 / 4) < 0 := by
    refine (isPositivePair_iff _ _).trans ?_
    rw [show flatDeriv (x := centre) (squareDeriv foot (1 / 2, y) (1, 0)) = (1 / 4, 0) from
      flatDeriv_foot (h hy) (1, 0)]
  exact ⟨u, fun y hy => (key hy).2 ((key h0).1 hu)⟩

end Network

end FurtherTheory.StandingCoupon
