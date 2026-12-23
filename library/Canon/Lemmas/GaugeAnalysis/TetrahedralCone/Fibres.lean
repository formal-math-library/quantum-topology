/-
The fibres of the quotient map of four-space are the orbits of the even sign changes.
-/
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Facet
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Seam

/-!
# The fibres

The quotient map is open, onto, and carries two points to one exactly if they differ by an even sign
change.  On the points with positive coordinates it is a proper local homeomorphism onto a
half-space, hence a covering map, hence bijective.

## Main results

* `GaugeAnalysis.TetrahedralCone.isSquareNear_fold`: normal coordinates at all singular points.
* `GaugeAnalysis.TetrahedralCone.fold_eq_iff`, `surjective_fold`: the orbit space.
-/

open Finset Function Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open scoped Manifold ContDiff Topology

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

variable {x y : Coord 4} {i j : Fin 4}

/-- A point up to the signs and the order of its coordinates. -/
theorem exists_eq_move (x : Coord 4) (σ : Equiv.Perm (Fin 4)) : ∃ s : Fin 4 → ℤˣ,
    x = move s σ.symm (WithLp.toLp 2 fun k => |x (σ k)|) := by
  refine ⟨fun k => if 0 ≤ x k then 1 else -1, coord_ext fun k => ?_⟩
  by_cases h : 0 ≤ x k
  · simp [h, abs_of_nonneg]
  · simp [h, abs_of_neg (not_le.1 h)]

theorem exists_perm : ∀ {i j : Fin 4}, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 2 = i ∧ σ 3 = j := by
  decide

/-- **Normal coordinates** at the singular points other than the origin. -/
theorem isSquareNear_fold (hx : x ≠ 0) (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) :
    IsSquareNear fold x := by
  have key (σ : Equiv.Perm (Fin 4)) (h : IsSquareNear fold (WithLp.toLp 2 fun k => |x (σ k)|)) :
      IsSquareNear fold x := by
    obtain ⟨s, hs⟩ := exists_eq_move x σ
    rw [hs]
    exact h.of_move (move s σ.symm) (fun v k => rfl) (turn _ σ.symm).toContinuousLinearEquiv
      (fold_move s σ.symm)
  obtain ⟨σ, rfl, rfl⟩ := exists_perm hij
  by_cases h0 : x (σ 0) = 0
  · have h1 : x (σ 1) ≠ 0 := fun h1 => hx (coord_ext fun k => by
      obtain ⟨l, rfl⟩ := σ.surjective k
      fin_cases l <;> assumption)
    refine key (σ * Equiv.swap 0 1) (isSquareNear_seam (by simpa using h1) (coord_ext fun k => ?_))
    rw [spaceProj_apply]
    fin_cases k
    · simpa using h0
    · simpa [Equiv.swap_apply_of_ne_of_ne] using hi
    · simpa [Equiv.swap_apply_of_ne_of_ne] using hj
  · by_cases h1 : x (σ 1) = 0
    · refine key σ (isSquareNear_seam (by simpa using h0) (coord_ext fun k => ?_))
      rw [spaceProj_apply]
      fin_cases k
      · simpa using h1
      · simpa using hi
      · simpa using hj
    · exact key σ (isSquareNear_facet (by simpa using h0) (by simpa using h1) (by simpa using hi)
        (by simpa using hj))

/-- The map is a local diffeomorphism at points with at most one coordinate equal to zero. -/
theorem isLocalDiffeomorphAt_fold (hx : ∀ i j, x i = 0 → x j = 0 → i = j) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ fold x := by
  obtain ⟨h0, h1⟩ := bijective_fderiv_fold hx
  exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (by filter_upwards [isOpen_offAxes.mem_nhds h0] with v hv using contDiffAt_fold hv)
    (differentiableAt_fold h0).hasFDerivAt h1

/-- The map is continuous and open away from the origin. -/
theorem map_nhds_fold (hx : x ≠ 0) : map fold (𝓝 x) = 𝓝 (fold x) := by
  by_cases h : ∀ i j, x i = 0 → x j = 0 → i = j
  · exact (isLocalDiffeomorphAt_fold h).map_nhds_eq'
  · push Not at h
    obtain ⟨i, j, hi, hj, hij⟩ := h
    exact (isSquareNear_fold hx hij hi hj).map_nhds

theorem fold_zero : fold 0 = 0 := norm_eq_zero.1 (by rw [norm_fold]; simp)

theorem continuous_fold : Continuous fold := continuous_iff_continuousAt.2 fun x => by
  rcases eq_or_ne x 0 with rfl | hx
  · have h : Continuous fun y : Coord 4 => ‖y‖ ^ 2 := continuous_norm.pow 2
    rw [ContinuousAt, fold_zero]
    exact squeeze_zero_norm (fun y => (norm_fold y).le) (by simpa using h.tendsto 0)
  · exact (map_nhds_fold hx).le

/-- The height of the image is a positive multiple of the product of the coordinates. -/
theorem exists_fold_zero_eq (x : Coord 4) : ∃ c : ℝ, 0 < c ∧ fold x 0 = c * ∏ k, x k := by
  have h : fold x 0 = ‖x‖ ^ 2 / ‖blend x‖ * (4 * √2 * height x) := rfl
  by_cases hx : x ∈ offAxes
  · have h0 := ne_zero_of_offAxes hx
    have h1 := pairSum_squares_pos hx
    have h2 := norm_pos_iff.2 (blend_ne_zero h0)
    refine ⟨‖x‖ ^ 2 / ‖blend x‖ * (4 * √2) / √(pairSum (squares x)), by positivity, ?_⟩
    rw [h, height]
    ring
  · have h0 : ∏ k, x k = 0 := by
      by_contra h0
      exact hx ⟨0, 1, by decide, fun h => h0 (prod_eq_zero (mem_univ 0) h),
        fun h => h0 (prod_eq_zero (mem_univ 1) h)⟩
    exact ⟨1, one_pos, by rw [h, height, h0]; simp⟩

/-- The points with positive coordinates. -/
abbrev Orthant : Type := {x : Coord 4 // ∀ k, 0 < x k}

/-- The points with positive height. -/
abbrev HalfSpace : Type := {z : Coord 4 // 0 < z 0}

theorem fold_pos (x : Orthant) : 0 < fold x.1 0 := by
  obtain ⟨c, hc, h⟩ := exists_fold_zero_eq x.1
  rw [h]
  exact mul_pos hc (prod_pos fun k _ => x.2 k)

/-- The quotient map on the points with positive coordinates. -/
def foldOrthant (x : Orthant) : HalfSpace := ⟨fold x.1, fold_pos x⟩

theorem isOpen_orthant : IsOpen {x : Coord 4 | ∀ k, 0 < x k} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ k)

theorem isOpen_halfSpace : IsOpen {z : Coord 4 | 0 < z 0} :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)

theorem isLocalHomeomorph_foldOrthant : IsLocalHomeomorph foldOrthant := by
  have h1 : IsLocalHomeomorphOn fold {x : Coord 4 | ∀ k, 0 < x k} :=
    IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓘(ℝ, Coord 4)) (J := 𝓘(ℝ, Coord 4)) (n := ∞)
      fun x => isLocalDiffeomorphAt_fold fun i j hi => absurd hi (x.2 i).ne'
  refine IsLocalHomeomorph.of_comp (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 ?_)
    isOpen_halfSpace.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    ((continuous_fold.comp continuous_subtype_val).subtype_mk _)
  exact h1.comp isOpen_orthant.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
    fun x _ => x.2

theorem isCompact_preimage {K : Set HalfSpace} (hK : IsCompact K) :
    IsCompact (foldOrthant ⁻¹' K) := by
  have hK' : IsCompact (Subtype.val '' K : Set (Coord 4)) := hK.image continuous_subtype_val
  obtain ⟨C, hC⟩ := hK'.isBounded.exists_norm_le
  have hc : IsClosed {x : Coord 4 | ∀ k, 0 ≤ x k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (PiLp.continuous_apply 2 _ k)
  have h1 : IsCompact ({x : Coord 4 | ∀ k, 0 ≤ x k} ∩ fold ⁻¹' (Subtype.val '' K)) :=
    Metric.isCompact_of_isClosed_isBounded (hc.inter (hK'.isClosed.preimage continuous_fold))
      (isBounded_iff_forall_norm_le.2 ⟨√C, fun x hx => Real.le_sqrt_of_sq_le (by
        rw [← norm_fold]
        exact hC _ hx.2)⟩)
  have h2 := Topology.IsInducing.subtypeVal.isCompact_preimage'
    (f := (Subtype.val : Orthant → Coord 4)) h1 fun x ⟨hx, z, hz, hzx⟩ => by
      obtain ⟨c, hc, h⟩ := exists_fold_zero_eq x
      have hp : 0 < ∏ k, x k := pos_of_mul_pos_right (h ▸ hzx ▸ z.2) hc.le
      exact ⟨⟨x, fun k => (hx k).lt_of_ne' fun hk => hp.ne' (prod_eq_zero (mem_univ k) hk)⟩, rfl⟩
  exact h2.of_isClosed_subset (hK.isClosed.preimage isLocalHomeomorph_foldOrthant.continuous)
    fun x hx => ⟨fun k => (x.2 k).le, foldOrthant x, hx, rfl⟩

/-- The quotient map is bijective on the points with positive coordinates. -/
theorem bijective_foldOrthant : Bijective foldOrthant := by
  have hloc := isLocalHomeomorph_foldOrthant
  have : LocallyCompactSpace HalfSpace := isOpen_halfSpace.locallyCompactSpace
  have hcl : IsClosedMap foldOrthant := (isProperMap_iff_isCompact_preimage.2
    ⟨hloc.continuous, fun _ => isCompact_preimage⟩).isClosedMap
  have hfin : ∀ x ∈ Set.univ, (foldOrthant ⁻¹' {x}).Finite := fun x _ =>
    (isCompact_preimage isCompact_singleton).finite (.of_openPartialHomeomorph foldOrthant
      subset_rfl fun e _ => by
        obtain ⟨φ, h, e'⟩ := hloc e
        exact ⟨φ, h, e'.symm⟩)
  have hc : IsCoveringMap foldOrthant := isCoveringMap_iff_isCoveringMapOn_univ.2
    (hcl.isCoveringMapOn_of_isLocalHomeomorphOn hfin
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hloc).mono (Set.subset_univ _)))
  have h1 : Convex ℝ {x : Coord 4 | ∀ k, 0 < x k} := convex_iff_forall_pos.2
    fun x hx y hy a b ha hb _ k => add_pos (mul_pos ha (hx k)) (mul_pos hb (hy k))
  have h2 : Convex ℝ {z : Coord 4 | 0 < z 0} := convex_iff_forall_pos.2
    fun x hx y hy a b ha hb _ => add_pos (mul_pos ha hx) (mul_pos hb hy)
  have h3 : (WithLp.toLp 2 1 : Coord 4) ∈ {x : Coord 4 | ∀ k, 0 < x k} := fun _ => one_pos
  have : ContractibleSpace Orthant := h1.contractibleSpace ⟨_, h3⟩
  have : ContractibleSpace HalfSpace := h2.contractibleSpace ⟨_, h3 0⟩
  exact ⟨hc.injective_of_simplyConnectedSpace, hc.surjective_of_pathConnectedSpace⟩

/-- The map is onto: away from the origin its range is open and closed. -/
theorem surjective_fold : Surjective fold := by
  have hp : IsProperMap fold := isProperMap_iff_tendsto_cocompact.2 ⟨continuous_fold, by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_fold]
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop⟩
  have h1 : IsOpen (fold '' {0}ᶜ) := isOpen_iff_mem_nhds.2 fun z ⟨x, hx, hz⟩ => by
    rw [← hz, ← map_nhds_fold hx]
    exact image_mem_map (isOpen_compl_singleton.mem_nhds hx)
  have h2 : IsPreconnected ({0}ᶜ : Set (Coord 4)) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      norm_num) 0).isPreconnected
  have h3 : ({0}ᶜ : Set (Coord 4)) ⊆ fold '' {0}ᶜ := by
    refine h2.subset_of_closure_inter_subset h1 ?_ ?_
    · obtain ⟨x, hx⟩ := exists_ne (0 : Coord 4)
      exact ⟨fold x, fold_ne_zero hx, x, hx, rfl⟩
    · rintro z ⟨hz, hz0⟩
      obtain ⟨x, rfl⟩ := closure_minimal (Set.image_subset_range _ _)
        hp.isClosedMap.isClosed_range hz
      refine ⟨x, ?_, rfl⟩
      rintro rfl
      exact hz0 fold_zero
  intro z
  by_cases hz : z = 0
  · exact ⟨0, hz ▸ fold_zero⟩
  · obtain ⟨x, -, hx⟩ := h3 hz
    exact ⟨x, hx⟩

theorem isOpenMap_fold : IsOpenMap fold := isOpenMap_iff_nhds_le.2 fun x => by
  rcases eq_or_ne x 0 with rfl | hx
  · intro S hS
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hS)
    refine Metric.mem_nhds_iff.2 ⟨r ^ 2, pow_pos hr 2, fun z hz => ?_⟩
    obtain ⟨x, rfl⟩ := surjective_fold z
    refine h (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hr.le ?_))
    rw [fold_zero, mem_ball_zero_iff, norm_fold] at hz
    exact hz
  · exact (map_nhds_fold hx).ge

/-- The map is in normal coordinates at the origin. -/
theorem isSquareNear_fold_zero : IsSquareNear fold 0 := by
  have hs (r : ℝ) (v : Coord 4) : stretch univ r v = r • v := coord_ext fun k => by simp [stretch]
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ id (0 : Coord 4) :=
    (Diffeomorph.refl 𝓘(ℝ, Coord 4) (Coord 4) ∞).isLocalDiffeomorph 0
  refine ⟨id, id, fold, rfl, hd, hd, ?_, continuous_fold, isOpenMap_fold, .of_forall fun v => rfl⟩
  rw [show ({k | (0 : Coord 4) k = 0} : Finset (Fin 4)) = univ by simp]
  exact ⟨fun v => by simp [hs], fun r hr v => by rw [hs, hs, fold_smul hr], fun v => by
    simp [hs, norm_fold], fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem turn_one (z : Coord 4) : turn 1 (Equiv.refl _) z = z := by
  conv_lhs => rw [← place_levels z, turn_place]
  simp [place_levels]

/-- The point with the absolute values of the coordinates. -/
def absPoint (x : Coord 4) : Coord 4 := WithLp.toLp 2 fun k => |x k|

theorem cast_prod (s : Fin 4 → ℤˣ) :
    (((∏ k, s k : ℤˣ) : ℤ) : ℝ) = ∏ k, ((s k : ℤ) : ℝ) := by
  rw [show ((∏ k, s k : ℤˣ) : ℤ) = ∏ k, (s k : ℤ) from map_prod (Units.coeHom ℤ) s univ,
    Int.cast_prod]

/-- A point comes from its absolute value by sign changes, an even number of them if the product of
the coordinates is not negative. -/
theorem exists_eq_signAct (x : Coord 4) : ∃ s : Fin 4 → ℤˣ, x = signAct s (absPoint x) ∧
    ∏ k, s k = if ∏ k, x k < 0 then -1 else 1 := by
  let s₀ : Fin 4 → ℤˣ := fun k => if 0 ≤ x k then 1 else -1
  have h0 (k : Fin 4) : x k = ((s₀ k : ℤ) : ℝ) * |x k| := by
    by_cases h : 0 ≤ x k
    · simp [s₀, h, abs_of_nonneg]
    · simp [s₀, h, abs_of_neg (not_le.1 h)]
  by_cases hz : ∃ m, x m = 0
  · obtain ⟨m, hm⟩ := hz
    refine ⟨s₀ * Pi.mulSingle m (∏ k, s₀ k), coord_ext fun k => ?_, ?_⟩
    · rcases eq_or_ne k m with rfl | hk
      · simp [absPoint, hm]
      · simp [absPoint, hk, ← h0]
    · rw [if_neg (by rw [prod_eq_zero (mem_univ m) hm]; exact lt_irrefl 0)]
      simp [prod_mul_distrib, Int.units_mul_self]
  · push Not at hz
    refine ⟨s₀, coord_ext h0, ?_⟩
    have h1 : ∏ k, x k = (((∏ k, s₀ k : ℤˣ) : ℤ) : ℝ) * ∏ k, |x k| := by
      rw [cast_prod, ← prod_mul_distrib]
      exact prod_congr rfl fun k _ => h0 k
    have h2 : 0 < ∏ k, |x k| := prod_pos fun k _ => abs_pos.2 (hz k)
    rcases Int.units_eq_one_or (∏ k, s₀ k) with h | h
    · rw [h, h1, h]
      simp [h2.le]
    · rw [h, h1, h]
      simp [h2]

theorem fold_signAct (s : Fin 4 → ℤˣ) (x : Coord 4) :
    fold (signAct s x) = turn (∏ k, s k) (Equiv.refl _) (fold x) := fold_move s (Equiv.refl _) x

theorem signAct_signAct (s t : Fin 4 → ℤˣ) (x : Coord 4) :
    signAct s (signAct t x) = signAct (s * t) x := coord_ext fun k => by simp [mul_assoc]

theorem signAct_self (s : Fin 4 → ℤˣ) (x : Coord 4) : signAct s (signAct s x) = x :=
  coord_ext fun k => by
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]

theorem dist_absPoint_le (hx : ∀ k, 0 ≤ x k) (u : Coord 4) : dist (absPoint u) x ≤ dist u x := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun k _ => ?_
  have h1 : (absPoint u - x) k = |u k| - x k := rfl
  have h2 : (u - x) k = u k - x k := rfl
  rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (u k)) (hx k), sq_abs (u k)]

/-- A point over one with positive height comes from a point with positive coordinates. -/
theorem fold_absPoint (hx : 0 < fold x 0) :
    (∀ k, 0 < absPoint x k) ∧ fold (absPoint x) = fold x := by
  obtain ⟨c, hc, h⟩ := exists_fold_zero_eq x
  have hp : 0 < ∏ k, x k := pos_of_mul_pos_right (h ▸ hx) hc.le
  obtain ⟨s, hs, hs'⟩ := exists_eq_signAct x
  refine ⟨fun k => abs_pos.2 fun hk => hp.ne' (prod_eq_zero (mem_univ k) hk), ?_⟩
  conv_rhs => rw [hs, fold_signAct, hs', if_neg hp.not_gt, turn_one]

/-- The map is injective on the points without negative coordinates: it is open there, so the images
of two points have common points with positive height near them. -/
theorem injOn_fold (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) (h : fold x = fold y) : x = y := by
  by_cases hx0 : x = 0
  · subst hx0
    exact by_contra fun hy => fold_ne_zero (Ne.symm hy) (h ▸ fold_zero)
  by_cases hy0 : y = 0
  · subst hy0
    exact absurd (h.trans fold_zero) (fold_ne_zero hx0)
  by_contra hne
  have hδ : 0 < dist x y / 2 := half_pos (dist_pos.2 hne)
  have h1 : fold '' Metric.ball x (dist x y / 2) ∈ 𝓝 (fold x) := by
    rw [← map_nhds_fold hx0]
    exact image_mem_map (Metric.ball_mem_nhds x hδ)
  have h2 : fold '' Metric.ball y (dist x y / 2) ∈ 𝓝 (fold x) := by
    rw [h, ← map_nhds_fold hy0]
    exact image_mem_map (Metric.ball_mem_nhds y hδ)
  have h3 : fold x ∈ closure {z : Coord 4 | 0 < z 0} := by
    obtain ⟨c, hc, h3⟩ := exists_fold_zero_eq x
    rw [closure_open_halfSpace]
    change 0 ≤ fold x 0
    rw [h3]
    exact mul_nonneg hc.le (prod_nonneg fun k _ => hx k)
  obtain ⟨z, ⟨⟨u, hu, rfl⟩, ⟨w, hw, hwu⟩⟩, hz⟩ := mem_closure_iff_nhds.1 h3 _ (inter_mem h1 h2)
  obtain ⟨hu1, hu2⟩ := fold_absPoint hz
  obtain ⟨hw1, hw2⟩ := fold_absPoint (x := w) (by rw [hwu]; exact hz)
  have h4 : absPoint u = absPoint w := congrArg Subtype.val
    (bijective_foldOrthant.1 (a₁ := ⟨_, hu1⟩) (a₂ := ⟨_, hw1⟩)
      (Subtype.ext (by simp only [foldOrthant, hu2, hw2, hwu])))
  have h5 := (dist_absPoint_le hx u).trans_lt hu
  have h6 := (dist_absPoint_le hy w).trans_lt hw
  rw [← h4] at h6
  linarith [dist_triangle_left x y (absPoint u)]

/-- **The orbit space.** -/
theorem fold_eq_iff (x y : Coord 4) :
    fold x = fold y ↔ ∃ s ∈ signGroup (univ : Finset (Fin 4)), y = signAct s x := by
  constructor
  · intro h
    obtain ⟨s, hs, hs'⟩ := exists_eq_signAct x
    obtain ⟨t, ht, ht'⟩ := exists_eq_signAct y
    have hst : ∏ k, s k = ∏ k, t k := by
      obtain ⟨c, hc, h1⟩ := exists_fold_zero_eq x
      obtain ⟨d, hd, h2⟩ := exists_fold_zero_eq y
      have e : ∏ k, x k < 0 ↔ ∏ k, y k < 0 := by
        rw [← not_le, ← not_le, ← mul_nonneg_iff_of_pos_left hc, ← h1, h, h2,
          mul_nonneg_iff_of_pos_left hd]
      simp only [hs', ht', e]
    have hx : absPoint x = signAct s x := by
      conv_rhs => rw [hs, signAct_self]
    have hy : absPoint y = signAct t y := by
      conv_rhs => rw [ht, signAct_self]
    have h1 : absPoint x = absPoint y := injOn_fold (fun k => abs_nonneg _) (fun k => abs_nonneg _)
      (by rw [hx, hy, fold_signAct, fold_signAct, hst, h])
    refine ⟨t * s, ⟨fun k hk => absurd (mem_univ k) hk, ?_⟩, ?_⟩
    · simp [prod_mul_distrib, hst, Int.units_mul_self]
    · rw [← signAct_signAct, ← hx, h1, ← ht]
  · rintro ⟨s, hs, rfl⟩
    rw [fold_signAct, hs.2, turn_one]

end GaugeAnalysis.TetrahedralCone
