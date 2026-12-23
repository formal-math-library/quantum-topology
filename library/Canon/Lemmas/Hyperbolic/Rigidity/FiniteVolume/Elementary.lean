/-
Fixed boundary points in free discrete groups of isometries of the upper half-space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryMap
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.CuspStabiliser
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent

/-!
# Fixed boundary points in free discrete groups

An isometry of finite order fixes a point, because a sum of hyperbolic cosines of distances to
finitely many points is a multiple of the one to their centre. In a free discrete group every
nontrivial element therefore fixes a boundary point, and the nontrivial elements that fix a given
boundary point have the same fixed boundary points: one, or two with a cyclic stabiliser.

The groups enter through their two properties (free, finitely many short elements), so that the
results apply before anything is known about the volume.

## Main results

* `Hyperbolic.HalfSpaceModel.exists_fixed_of_pow_eq_one`: finite order gives a fixed point.
* `Hyperbolic.HalfSpaceModel.fixedBoundary_nonempty`, `fixedBoundary_eq_of_mem`,
  `fixedBoundary_eq_of_commute`, `exists_forall_mem_zpowers`: the fixed boundary points.
* `Hyperbolic.HalfSpaceModel.fixedBoundary_eq_of_isNilpotent`: in a virtually nilpotent subgroup all
  nontrivial elements fix the same boundary points.
-/

open Filter OnePoint Topology Real
open scoped RealInnerProductSpace

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- A sum of the hyperbolic cosines of the distances to finitely many points is a positive
multiple of the one to a single point, their centre. -/
theorem exists_sum_cosh_dist_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (y : ι → HalfSpaceModel n) :
    ∃ c : ℝ, 0 < c ∧ ∃ y₀, ∀ x, ∑ i ∈ s, cosh (dist x (y i)) = c * cosh (dist x y₀) := by
  set w : ι → ℝ := fun i => (2 * (y i).height)⁻¹ with hw
  have hw0 : ∀ i, 0 < w i := fun i => inv_pos.2 (mul_pos two_pos (height_pos' _))
  set W := ∑ i ∈ s, w i with hW
  have hW0 : 0 < W := Finset.sum_pos (fun i _ => hw0 i) hs
  set a₀ := W⁻¹ • ∑ i ∈ s, w i • horiz (y i) with ha₀
  set C := ∑ i ∈ s, w i * (‖a₀ - horiz (y i)‖ ^ 2 + (y i).height ^ 2) with hC
  have hC0 : 0 < C := Finset.sum_pos (fun i _ => mul_pos (hw0 i)
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (height_pos' _) 2))) hs
  have ht : 0 < √(C / W) := Real.sqrt_pos.2 (div_pos hC0 hW0)
  have htC : W * √(C / W) ^ 2 = C := by
    rw [sq_sqrt (div_pos hC0 hW0).le, mul_div_cancel₀ _ hW0.ne']
  refine ⟨2 * W * √(C / W), by positivity, mk' a₀ _ ht, fun x => ?_⟩
  have hmean : ∑ i ∈ s, w i • (a₀ - horiz (y i)) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← hW]
    rw [ha₀, smul_inv_smul₀ hW0.ne', sub_self]
  have hcross : ∑ i ∈ s, w i * ⟪horiz x - a₀, a₀ - horiz (y i)⟫ = 0 := by
    simp only [← real_inner_smul_right, ← inner_sum, hmean, inner_zero_right]
  have hterm : ∀ i, cosh (dist x (y i)) = w i * x.height +
      (w i * (‖a₀ - horiz (y i)‖ ^ 2 + (y i).height ^ 2) + w i * ‖horiz x - a₀‖ ^ 2 +
        2 * (w i * ⟪horiz x - a₀, a₀ - horiz (y i)⟫)) / x.height := by
    intro i
    have := height_pos' x
    have := height_pos' (y i)
    rw [cosh_dist_horiz, ← sub_add_sub_cancel (horiz x) a₀ (horiz (y i)), norm_add_sq_real, hw]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← hC, ← Finset.sum_mul,
    ← Finset.mul_sum s _ (2 : ℝ), hcross, ← hW, cosh_dist_horiz, horiz_mk', height_mk']
  have := height_pos' x
  field_simp
  linear_combination (-1 : ℝ) * htC

/-- An isometry of finite order fixes a point. -/
theorem exists_fixed_of_pow_eq_one (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) {k : ℕ}
    (hk : k ≠ 0) (h : g ^ k = 1) : ∃ x, g x = x := by
  set f : ℕ → HalfSpaceModel n := fun j => (g ^ j) (mk' 0 1 one_pos)
  obtain ⟨c, hc, y₀, hy₀⟩ := exists_sum_cosh_dist_eq (Finset.nonempty_range_iff.2 hk) f
  refine ⟨y₀, dist_eq_zero.1 ?_⟩
  have hshift : ∑ j ∈ Finset.range k, cosh (dist (g y₀) (f (j + 1))) =
      ∑ j ∈ Finset.range k, cosh (dist (g y₀) (f j)) := by
    have h1 := Finset.sum_range_succ' (fun j => cosh (dist (g y₀) (f j))) k
    rw [Finset.sum_range_succ, show f k = f 0 by simp [f, h]] at h1
    exact (add_right_cancel h1).symm
  have h1 : ∀ j, cosh (dist (g y₀) (f (j + 1))) = cosh (dist y₀ (f j)) := fun j => by
    simp only [f, pow_succ', IsometryEquiv.mul_apply, g.isometry.dist_eq]
  simp only [h1, hy₀, dist_self, cosh_zero] at hshift
  have h2 : cosh (dist (g y₀) y₀) = 1 := (mul_left_cancel₀ hc.ne' hshift).symm
  by_contra hne
  exact (one_lt_cosh.2 hne).ne' h2

/-- Points at bounded distance from points tending to a boundary point tend to the same point. -/
theorem tendsto_boundaryNhds_of_dist_le {α : Type*} {l : Filter α} {x y : α → HalfSpaceModel n}
    {ξ : OnePoint (EuclideanSpace ℝ (Fin n))} {D : ℝ} (hx : Tendsto x l (boundaryNhds ξ))
    (hD : ∀ t, dist (x t) (y t) ≤ D) : Tendsto y l (boundaryNhds ξ) := by
  have hle : ∀ u t, rad u (y t) ≤ exp D * rad u (x t) ∧ rad u (x t) ≤ exp D * rad u (y t) :=
    fun u t => ⟨(rad_le_exp_dist_mul u (y t) (x t)).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 (hD t)) (rad_pos _ _).le),
      (rad_le_exp_dist_mul u (x t) (y t)).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 (dist_comm (x t) (y t) ▸ hD t)) (rad_pos _ _).le)⟩
  induction ξ using OnePoint.rec with
  | infty =>
    rw [tendsto_boundaryNhds_infty] at hx ⊢
    refine tendsto_atTop_mono (fun t => ?_) (hx.const_mul_atTop (exp_pos (-D)))
    have h := (hle 0 t).2
    rw [rad_zero, rad_zero] at h
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos D)]
    exact h
  | coe a =>
    rw [tendsto_boundaryNhds_coe] at hx ⊢
    have h0 : Tendsto (fun t => rad a (x t)) l (𝓝 0) := by
      have := (((hx.1.sub_const a).norm.pow 2).add (hx.2.pow 2)).sqrt
      simpa [← rad_sq, sqrt_sq (rad_pos _ _).le] using this
    have h1 : Tendsto (fun t => rad a (y t)) l (𝓝 0) :=
      squeeze_zero (fun t => (rad_pos _ _).le) (fun t => (hle a t).1)
        (by simpa using h0.const_mul (exp D))
    exact ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _)
      (fun t => norm_horiz_sub_le_rad a (y t)) h1),
      squeeze_zero (fun t => (height_pos' _).le) (fun t => height_le_rad a (y t)) h1⟩

/-- A sequence of points going to infinity has a limit boundary point along some ultrafilter. -/
theorem exists_tendsto_boundaryNhds_of_dist {x : ℕ → HalfSpaceModel n} (x₀ : HalfSpaceModel n)
    (hx : Tendsto (fun k => dist (x k) x₀) atTop atTop) :
    ∃ (U : Ultrafilter ℕ) (ξ : OnePoint (EuclideanSpace ℝ (Fin n))),
      Tendsto x U (boundaryNhds ξ) := by
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨p, -, hp⟩ := isCompact_univ.ultrafilter_le_nhds
    (U.map fun k => ((x k).1 : OnePoint (EuclideanSpace ℝ (Fin (n + 1))))) (by simp)
  change Tendsto (fun k => ((x k).1 : OnePoint (EuclideanSpace ℝ (Fin (n + 1))))) U (𝓝 p) at hp
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨U, ∞, ?_⟩
    rw [boundaryNhds, OnePoint.map_infty, tendsto_comap_iff]
    exact hp
  | coe v =>
    have hv : Tendsto (fun k => (x k).1) U (𝓝 v) :=
      OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hp
    have hlast : Tendsto (fun k => (x k).height) U (𝓝 (v (Fin.last n))) :=
      ((EuclideanSpace.proj (Fin.last n)).continuous.tendsto v).comp hv
    have h0 : v (Fin.last n) = 0 := by
      refine le_antisymm (le_of_not_gt fun hpos => ?_)
        (ge_of_tendsto' hlast fun k => (height_pos' _).le)
      set z : HalfSpaceModel n := ⟨v, hpos⟩
      have hc : Tendsto (fun k => cosh (dist (x k) z)) U
          (𝓝 (1 + ‖v - v‖ ^ 2 / (2 * v (Fin.last n) * v (Fin.last n)))) := by
        simp only [cosh_dist]
        exact tendsto_const_nhds.add (((hv.sub_const v).norm.pow 2).div
          ((hlast.const_mul 2).mul_const _) (by positivity))
      refine not_tendsto_nhds_of_tendsto_atTop ?_ _ hc
      refine tendsto_atTop_mono' _ ?_
        (tendsto_atTop_add_const_right _ (-dist z x₀) (hx.mono_left hU))
      filter_upwards with k
      linarith [dist_triangle (x k) z x₀, le_cosh_self (dist (x k) z)]
    refine ⟨U, ((WithLp.toLp 2 fun i : Fin n => v i.castSucc : EuclideanSpace ℝ (Fin n)) :
      OnePoint _), ?_⟩
    have hjoin : joinCoord (WithLp.toLp 2 fun i : Fin n => v i.castSucc) 0 = v := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [h0]
    rw [boundaryNhds_coe, tendsto_comap_iff, hjoin]
    exact hv

/-- Only the identity of a free group of isometries has finite order. -/
theorem pow_ne_one {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (hfree : ∀ g ∈ Γ, ∀ x, g x = x → g = 1) {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (hg : g ∈ Γ) (hg1 : g ≠ 1) {k : ℕ} (hk : k ≠ 0) : g ^ k ≠ 1 := fun h => by
  obtain ⟨x, hx⟩ := exists_fixed_of_pow_eq_one g hk h
  exact hg1 (hfree g hg x hx)

variable {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  (hfree : ∀ g ∈ Γ, ∀ x, g x = x → g = 1)
  (hfin : ∀ (x : HalfSpaceModel n) (R : ℝ), {g | g ∈ Γ ∧ dist (g x) x ≤ R}.Finite)
  {g h a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}

include hfree hfin

/-- A nontrivial element of a free discrete group fixes a boundary point. -/
theorem fixedBoundary_nonempty (hg : g ∈ Γ) (hg1 : g ≠ 1) : (fixedBoundary g).Nonempty := by
  have hinj : Function.Injective fun k : ℕ => g ^ k := by
    intro k l hkl
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;>
      refine pow_ne_one hfree hg hg1 (Nat.sub_ne_zero_of_lt hlt) ?_ <;>
      simp only at hkl <;> simp [pow_sub _ hlt.le, hkl]
  set o : HalfSpaceModel n := mk' 0 1 one_pos
  have hx : Tendsto (fun k => dist ((g ^ k) o) o) atTop atTop := by
    rw [← Nat.cofinite_eq_atTop, tendsto_atTop]
    intro R
    refine eventually_cofinite.2 (((hfin o R).preimage hinj.injOn).subset fun k hk => ?_)
    exact ⟨Γ.pow_mem hg k, (le_of_not_ge hk)⟩
  obtain ⟨U, ξ, hξ⟩ := exists_tendsto_boundaryNhds_of_dist o hx
  refine ⟨ξ, boundaryMap_eq_of_tendsto g hξ
    (tendsto_boundaryNhds_of_dist_le (D := dist o (g o)) hξ fun k => le_of_eq ?_)⟩
  rw [← IsometryEquiv.mul_apply, ← pow_succ', pow_succ, IsometryEquiv.mul_apply,
    (g ^ k).isometry.dist_eq]

omit hfree hfin in
/-- Some isometry takes a given boundary point to `∞`. -/
theorem exists_cuspPoint_eq (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    ∃ a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, cuspPoint a = ξ := by
  induction ξ using OnePoint.rec with
  | infty => exact ⟨1, by rw [cuspPoint]; exact boundaryMap_one _⟩
  | coe u =>
    refine ⟨(horizTranslation (-u)).trans inversion, ?_⟩
    apply (boundaryMap_bijective ((horizTranslation (-u)).trans inversion)).injective
    rw [boundaryMap_cuspPoint, boundaryMap_trans, boundaryMap_horizTranslation_coe,
      add_neg_cancel, boundaryMap_inversion_zero]

omit hfree hfin in
/-- The boundary fixed points of the conjugate are the images of the fixed points. -/
theorem mem_fixedBoundary_iff_of_conj {T : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (hT : ∀ x, a (g x) = T (a x)) (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    ξ ∈ fixedBoundary g ↔ boundaryMap a ξ ∈ fixedBoundary T := by
  rw [mem_fixedBoundary, mem_fixedBoundary, ← (boundaryMap_bijective a).injective.eq_iff,
    ← boundaryMap_trans, ← boundaryMap_trans,
    show g.trans a = a.trans T from IsometryEquiv.ext hT]

omit hfree hfin in
/-- A similarity that is not a Euclidean isometry has a translated normal form. -/
theorem exists_similarity_zero {s : ℝ} {hs : 0 < s} (hs1 : s ≠ 1)
    {L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hT : ∀ x, a (g x) = similarity s hs L v (a x)) :
    ∃ a' : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, cuspPoint a' = cuspPoint a ∧
      ∀ x, a' (g x) = similarity s hs L 0 (a' x) := by
  set A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.id - s • L.toLinearEquiv.toLinearMap
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun u hu => norm_eq_zero.1 ?_
    have h1 : u = s • L u := by simpa [A, sub_eq_zero] using hu
    have h2 : ‖u‖ = s * ‖u‖ := by
      conv_lhs => rw [h1]
      rw [norm_smul, L.norm_map, norm_of_nonneg hs.le]
    by_contra h
    exact hs1 (mul_right_cancel₀ h (h2.symm.trans (one_mul _).symm))
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hA v
  have hu' : u = s • L u + v := by
    rw [← hu]
    simp [A]
  refine ⟨a.trans (horizTranslation (-u)), ?_, fun x => ?_⟩
  · apply (boundaryMap_bijective (a.trans (horizTranslation (-u)))).injective
    rw [boundaryMap_cuspPoint, boundaryMap_trans, boundaryMap_cuspPoint,
      boundaryMap_horizTranslation_infty]
  · simp only [IsometryEquiv.trans_apply, hT]
    refine ext_horiz ?_ (by simp [height_horizTranslation])
    simp only [horiz_horizTranslation, horiz_similarity, map_add, map_neg, smul_add, smul_neg,
      add_zero]
    nth_rw 1 [hu']
    abel

omit hfree hfin in
/-- A similarity centred at `0` that is not a Euclidean isometry fixes exactly `∞` and `0`. -/
theorem fixedBoundary_eq_pair {s : ℝ} {hs : 0 < s} (hs1 : s ≠ 1)
    {L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT : ∀ x, a (g x) = similarity s hs L 0 (a x)) :
    fixedBoundary g =
      {cuspPoint a, boundaryMap a.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _)} := by
  have hzero : boundaryMap a (boundaryMap a.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _)) =
      ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _) := by
    simpa using boundaryMap_symm_apply a.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _)
  ext ξ
  rw [mem_fixedBoundary_iff_of_conj hT, Set.mem_insert_iff, Set.mem_singleton_iff,
    ← (boundaryMap_bijective a).injective.eq_iff (a := ξ) (b := cuspPoint a),
    ← (boundaryMap_bijective a).injective.eq_iff
      (a := ξ) (b := boundaryMap a.symm _), boundaryMap_cuspPoint, hzero, mem_fixedBoundary]
  induction boundaryMap a ξ using OnePoint.rec with
  | infty => simp
  | coe u =>
    simp only [boundaryMap_similarity_coe, add_zero, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty,
      false_or]
    refine ⟨fun h => norm_eq_zero.1 ?_, fun h => by simp [h]⟩
    have h2 := congrArg (‖·‖) h
    simp only [norm_smul, L.norm_map, norm_of_nonneg hs.le] at h2
    by_contra h3
    exact hs1 (mul_right_cancel₀ h3 (h2.trans (one_mul _).symm))

omit hfin in
/-- The normal forms of a nontrivial element that fixes a boundary point: a Euclidean isometry
fixing only that point, or a similarity centred at `0` fixing two points. -/
theorem exists_normal_form (hg : g ∈ cuspStab Γ a) (hg1 : g ≠ 1) :
    ((∃ (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (v : EuclideanSpace ℝ (Fin n)), ∀ x, a (g x) = similarity 1 one_pos L v (a x)) ∧
      fixedBoundary g = {cuspPoint a}) ∨
    ∃ (a' : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (s : ℝ) (hs : 0 < s)
      (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      s ≠ 1 ∧ cuspPoint a' = cuspPoint a ∧ (∀ x, a' (g x) = similarity s hs L 0 (a' x)) ∧
      fixedBoundary g =
        {cuspPoint a, boundaryMap a'.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _)} := by
  obtain ⟨s, hs, L, v, hT⟩ := exists_similarity_of_boundaryMap_cuspPoint (mem_cuspStab.1 hg).2
  rcases eq_or_ne s 1 with rfl | hs1
  · exact .inl ⟨⟨L, v, hT⟩,
      fixedBoundary_eq_singleton_of_similarity hT fun x hx => hg1 (hfree g hg.1 x hx)⟩
  · obtain ⟨a', ha', hT'⟩ := exists_similarity_zero hs1 hT
    exact .inr ⟨a', s, hs, L, hs1, ha', hT', ha' ▸ fixedBoundary_eq_pair hs1 hT'⟩

omit hfree in
/-- If a group with finitely many short elements contains a similarity centred at `0` with factor
less than one, its elements fixing `∞` are centred at `0` as well. -/
theorem translation_part_eq_zero {s t : ℝ} {hs : 0 < s} {ht : 0 < t} (hs1 : s < 1)
    {L M : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n)} (hg : g ∈ Γ) (hh : h ∈ Γ)
    (hT : ∀ x, a (g x) = similarity s hs L 0 (a x))
    (hU : ∀ x, a (h x) = similarity t ht M c (a x)) : c = 0 := by
  set o : HalfSpaceModel n := mk' 0 1 one_pos
  have hpow : ∀ (k : ℕ) x, ‖horiz (a ((g ^ k) x))‖ = s ^ k * ‖horiz (a x)‖ ∧
      (a ((g ^ k) x)).height = s ^ k * (a x).height := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', IsometryEquiv.mul_apply, hT]
      simp only [horiz_similarity, add_zero, height_similarity, norm_smul, L.norm_map,
        norm_of_nonneg hs.le, ih.1, ih.2]
      constructor <;> ring
  set y : ℕ → HalfSpaceModel n := fun k => (g ^ k).symm (a.symm o) with hy
  have hy0 : ∀ k, horiz (a (y k)) = 0 ∧ (a (y k)).height = (s ^ k)⁻¹ := fun k => by
    obtain ⟨h1, h2⟩ := hpow k (y k)
    have hgy : a ((g ^ k) (y k)) = o := by simp [hy]
    rw [hgy] at h1 h2
    simp only [o, horiz_mk', norm_zero, height_mk'] at h1 h2
    refine ⟨norm_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left (pow_pos hs k).ne'), ?_⟩
    exact eq_inv_of_mul_eq_one_right h2.symm
  set f : ℕ → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
    fun k => g ^ k * h * (g ^ k)⁻¹ with hf
  have hval : ∀ k, ‖horiz (a (f k (a.symm o)))‖ = s ^ k * ‖c‖ ∧
      (a (f k (a.symm o))).height = t := fun k => by
    obtain ⟨h1, h2⟩ := hpow k (h (y k))
    obtain ⟨h3, h4⟩ := hy0 k
    rw [hU, horiz_similarity, h3, map_zero, smul_zero, zero_add] at h1
    rw [hU, height_similarity, h4, mul_comm t, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs k).ne',
      one_mul] at h2
    exact ⟨h1, h2⟩
  by_contra hc
  have hinj : Function.Injective f := fun k l hkl => by
    refine pow_right_injective₀ hs hs1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 hc) ?_)
    rw [← (hval k).1, ← (hval l).1, hkl]
  set D := 1 + (‖c‖ ^ 2 + (t - 1) ^ 2) / (2 * t * 1)
  refine Set.infinite_range_of_injective hinj ((hfin (a.symm o) D).subset ?_)
  rintro _ ⟨k, rfl⟩
  refine ⟨mul_mem (mul_mem (pow_mem hg k) hh) (inv_mem (pow_mem hg k)), ?_⟩
  refine (le_cosh_self _).trans ?_
  rw [← a.isometry.dist_eq, IsometryEquiv.apply_symm_apply, cosh_dist_horiz, (hval k).2]
  simp only [o, horiz_mk', height_mk', sub_zero, (hval k).1]
  have : (s ^ k * ‖c‖) ^ 2 ≤ ‖c‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs1.le)) 2
  show 1 + ((s ^ k * ‖c‖) ^ 2 + (t - 1) ^ 2) / (2 * t * 1) ≤ D
  simp only [D]
  gcongr

/-- An element fixing one end of the axis of a similarity with factor other than one has the same
two fixed boundary points. -/
theorem fixedBoundary_eq_pair_of_mem {s : ℝ} {hs : 0 < s} (hs1 : s ≠ 1)
    {L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} (hg : g ∈ Γ)
    (hT : ∀ x, a (g x) = similarity s hs L 0 (a x)) (hh : h ∈ cuspStab Γ a) (hh1 : h ≠ 1) :
    fixedBoundary h =
      {cuspPoint a, boundaryMap a.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _)} := by
  obtain ⟨t, ht, M, c, hU⟩ := exists_similarity_of_boundaryMap_cuspPoint (mem_cuspStab.1 hh).2
  obtain rfl : c = 0 := by
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · exact translation_part_eq_zero hfin hlt hg hh.1 hT hU
    · refine translation_part_eq_zero hfin (inv_lt_one_of_one_lt₀ hgt) (g := g.symm)
        (hs := inv_pos.2 hs) (L := L.symm) (Γ.inv_mem hg) hh.1 (fun x => ?_) hU
      have h1 := hT (g.symm x)
      rw [IsometryEquiv.apply_symm_apply] at h1
      rw [h1]
      exact ext_horiz (by simp [hs.ne']) (by simp [hs.ne'])
  refine fixedBoundary_eq_pair (fun ht1 => hh1 (hfree h hh.1 (a.symm (mk' 0 1 one_pos)) ?_)) hU
  apply a.injective
  rw [hU, IsometryEquiv.apply_symm_apply]
  exact ext_horiz (by simp) (by simp [ht1])

/-- Nontrivial elements of a free discrete group with a common fixed boundary point have the same
fixed boundary points. -/
theorem fixedBoundary_eq_of_mem (hg : g ∈ Γ) (hh : h ∈ Γ) (hg1 : g ≠ 1) (hh1 : h ≠ 1)
    {ξ : OnePoint (EuclideanSpace ℝ (Fin n))} (hgξ : ξ ∈ fixedBoundary g)
    (hhξ : ξ ∈ fixedBoundary h) : fixedBoundary g = fixedBoundary h := by
  obtain ⟨a, rfl⟩ := exists_cuspPoint_eq ξ
  rcases exists_normal_form hfree (g := g) (a := a) ⟨hg, hgξ⟩ hg1 with
    ⟨-, h1⟩ | ⟨a', s, hs, L, hs1, ha', hT, h1⟩
  · rcases exists_normal_form hfree (g := h) (a := a) ⟨hh, hhξ⟩ hh1 with
      ⟨-, h2⟩ | ⟨a', s, hs, L, hs1, ha', hT, h2⟩
    · rw [h1, h2]
    · rw [h2, fixedBoundary_eq_pair_of_mem hfree hfin hs1 hh hT ⟨hg, ha' ▸ hgξ⟩ hg1, ha']
  · rw [h1, fixedBoundary_eq_pair_of_mem hfree hfin hs1 hg hT ⟨hh, ha' ▸ hhξ⟩ hh1, ha']

/-- A nontrivial element of a free discrete group fixes one or two boundary points. -/
theorem fixedBoundary_subsingleton_or_pair (hg : g ∈ Γ) (hg1 : g ≠ 1) :
    (fixedBoundary g).Subsingleton ∨ ∃ ξ η, ξ ≠ η ∧ fixedBoundary g = {ξ, η} := by
  obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hfree hfin hg hg1
  obtain ⟨a, rfl⟩ := exists_cuspPoint_eq ξ
  rcases exists_normal_form hfree (g := g) (a := a) ⟨hg, hξ⟩ hg1 with
    ⟨-, h1⟩ | ⟨a', s, hs, L, -, ha', -, h1⟩
  · exact .inl (h1 ▸ Set.subsingleton_singleton)
  · refine .inr ⟨_, _, fun he => ?_, h1⟩
    have h3 := congrArg (boundaryMap a') he
    rw [← ha', boundaryMap_cuspPoint] at h3
    exact OnePoint.infty_ne_coe _ (h3.trans (boundaryMap_symm_apply a'.symm _))

/-- A power of a nontrivial element fixes the same boundary points. -/
theorem fixedBoundary_pow_eq (hg : g ∈ Γ) (hg1 : g ≠ 1) {k : ℕ} (hk : k ≠ 0) :
    fixedBoundary (g ^ k) = fixedBoundary g := by
  obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hfree hfin hg hg1
  refine fixedBoundary_eq_of_mem hfree hfin (Γ.pow_mem hg k) hg (pow_ne_one hfree hg hg1 hk) hg1
    (ξ := ξ) ?_ hξ
  clear hk
  induction k with
  | zero => exact boundaryMap_one ξ
  | succ k ih => rw [mem_fixedBoundary, pow_succ', boundaryMap_mul, ih, hξ]

/-- Commuting nontrivial elements of a free discrete group fix the same boundary points. -/
theorem fixedBoundary_eq_of_commute (hg : g ∈ Γ) (hh : h ∈ Γ) (hg1 : g ≠ 1) (hh1 : h ≠ 1)
    (hc : Commute g h) : fixedBoundary g = fixedBoundary h := by
  have hmaps : ∀ ξ ∈ fixedBoundary g, boundaryMap h ξ ∈ fixedBoundary g := fun ξ hξ => by
    rw [mem_fixedBoundary, ← boundaryMap_mul, hc.eq, boundaryMap_mul, hξ]
  rcases fixedBoundary_subsingleton_or_pair hfree hfin hg hg1 with hs | ⟨ξ, η, -, he⟩
  · obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hfree hfin hg hg1
    exact fixedBoundary_eq_of_mem hfree hfin hg hh hg1 hh1 hξ (hs (hmaps ξ hξ) hξ)
  have hξ : ξ ∈ fixedBoundary g := he ▸ Set.mem_insert _ _
  have hη : η ∈ fixedBoundary g := he ▸ Set.mem_insert_of_mem _ rfl
  have hm := hmaps ξ hξ
  have hm' := hmaps η hη
  rw [he, Set.mem_insert_iff, Set.mem_singleton_iff] at hm hm'
  rcases hm with hm | hm
  · exact fixedBoundary_eq_of_mem hfree hfin hg hh hg1 hh1 hξ hm
  rcases hm' with hm' | hm'
  · rw [← fixedBoundary_pow_eq hfree hfin hh hh1 two_ne_zero]
    refine fixedBoundary_eq_of_mem hfree hfin hg (Γ.pow_mem hh 2) hg1
      (pow_ne_one hfree hh hh1 two_ne_zero) hξ ?_
    rw [mem_fixedBoundary, sq, boundaryMap_mul, hm, hm']
  · exact fixedBoundary_eq_of_mem hfree hfin hg hh hg1 hh1 hη hm'

/-- In a subgroup with a nilpotent subgroup of finite index all nontrivial elements fix the same
boundary points. -/
theorem fixedBoundary_eq_of_isNilpotent {H N : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (hH : H ≤ Γ) (hN : N ≤ H) (hindex : (N.subgroupOf H).FiniteIndex) (hnil : Group.IsNilpotent N)
    (hg : g ∈ H) (hh : h ∈ H) (hg1 : g ≠ 1) (hh1 : h ≠ 1) :
    fixedBoundary g = fixedBoundary h := by
  have hpow : ∀ x ∈ H, ∃ k : ℕ, k ≠ 0 ∧ x ^ k ∈ N := fun x hx => by
    obtain ⟨k, hk, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hindex.index_ne_zero ⟨x, hx⟩
    exact ⟨k, hk.ne', by simpa [Subgroup.mem_subgroupOf] using hmem⟩
  obtain ⟨k, hk, hgk⟩ := hpow g hg
  obtain ⟨l, hl, hhl⟩ := hpow h hh
  have hgk1 := pow_ne_one hfree (hH hg) hg1 hk
  have : Nontrivial N := ⟨⟨⟨_, hgk⟩, 1, fun h0 => hgk1 (congrArg Subtype.val h0)⟩⟩
  obtain ⟨⟨z, hz⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1
    (Group.IsNilpotent.center_ne_bot (G := N))
  have hzΓ : (z : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ∈ Γ := hH (hN z.2)
  have hz1' : (z : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) ≠ 1 := fun h0 =>
    hz1 (Subtype.ext (Subtype.ext h0))
  have key : ∀ x ∈ H, x ≠ 1 → ∀ k : ℕ, k ≠ 0 → x ^ k ∈ N →
      fixedBoundary x = fixedBoundary (z : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) := by
    intro x hx hx1 k hk hxk
    rw [← fixedBoundary_pow_eq hfree hfin (hH hx) hx1 hk]
    refine fixedBoundary_eq_of_commute hfree hfin (Γ.pow_mem (hH hx) k) hzΓ
      (pow_ne_one hfree (hH hx) hx1 hk) hz1' ?_
    exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨_, hxk⟩)
  rw [key g hg hg1 k hk hgk, key h hh hh1 l hl hhl]

/-- The elements of a free discrete group fixing two given boundary points form a cyclic group. -/
theorem exists_forall_mem_zpowers {ξ η : OnePoint (EuclideanSpace ℝ (Fin n))} (hne : ξ ≠ η) :
    ∃ p ∈ Γ, ∀ g ∈ Γ, ξ ∈ fixedBoundary g → η ∈ fixedBoundary g → g ∈ Subgroup.zpowers p := by
  by_cases hex : ∀ g ∈ Γ, ξ ∈ fixedBoundary g → η ∈ fixedBoundary g → g = 1
  · exact ⟨1, Γ.one_mem, fun g hg h1 h2 => by simp [hex g hg h1 h2]⟩
  push Not at hex
  obtain ⟨g₀, hg₀, hξ₀, hη₀, hg₀1⟩ := hex
  obtain ⟨a, rfl⟩ := exists_cuspPoint_eq ξ
  rcases exists_normal_form hfree (g := g₀) (a := a) ⟨hg₀, hξ₀⟩ hg₀1 with
    ⟨-, h1⟩ | ⟨a', s, hs, L, hs1, ha', hT, h1⟩
  · exact absurd (h1 ▸ hη₀ : η ∈ ({cuspPoint a} : Set _)).symm hne
  obtain rfl : η = boundaryMap a'.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _) :=
    (h1 ▸ hη₀ : η ∈ ({cuspPoint a, _} : Set _)).resolve_left hne.symm
  obtain ⟨b, hb⟩ := exists_cuspPoint_eq
    (boundaryMap a'.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _))
  set P := cuspStab Γ a' ⊓ cuspStab Γ b
  set x₀ : HalfSpaceModel n := a'.symm (mk' 0 1 one_pos) with hx₀
  have hax₀ : a' x₀ = mk' 0 1 one_pos := a'.apply_symm_apply _
  have hform : ∀ g ∈ P, ∃ (t : ℝ) (ht : 0 < t)
      (M : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ x, a' (g x) = similarity t ht M 0 (a' x) := fun g hg => by
    obtain ⟨t, ht, M, c, hU⟩ := exists_similarity_of_boundaryMap_cuspPoint (mem_cuspStab.1 hg.1).2
    have h2 : boundaryMap g (cuspPoint b) = cuspPoint b := hg.2.2
    rw [hb] at h2
    have h3 := (mem_fixedBoundary_iff_of_conj hU _).1 h2
    rw [show boundaryMap a' (boundaryMap a'.symm _) = _ from boundaryMap_symm_apply a'.symm _,
      mem_fixedBoundary, boundaryMap_similarity_coe, map_zero, smul_zero, zero_add,
      OnePoint.coe_eq_coe] at h3
    exact ⟨t, ht, M, by simpa [h3] using hU⟩
  set φ : (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) → ℝ :=
    fun g => log (a' (g x₀)).height with hφ
  have hadd : ∀ g ∈ P, ∀ k, φ (g * k) = φ g + φ k := fun g hg k => by
    obtain ⟨t, ht, M, hU⟩ := hform g hg
    simp only [hφ, IsometryEquiv.mul_apply, hU, height_similarity, hax₀, height_mk', mul_one]
    exact log_mul ht.ne' (height_pos' _).ne'
  have hzero : ∀ g ∈ P, φ g = 0 → g = 1 := fun g hg h0 => by
    obtain ⟨t, ht, M, hU⟩ := hform g hg
    refine hfree g hg.1.1 x₀ (a'.injective ?_)
    simp only [hφ, hU, height_similarity, hax₀, height_mk', mul_one] at h0
    obtain rfl := eq_one_of_pos_of_log_eq_zero ht h0
    rw [hU, hax₀]
    exact ext_horiz (by simp) (by simp)
  have hdist : ∀ g ∈ P, dist (g x₀) x₀ = |φ g| := fun g hg => by
    obtain ⟨t, ht, M, hU⟩ := hform g hg
    rw [← a'.isometry.dist_eq, hU, hax₀,
      show similarity t ht M 0 (mk' 0 1 one_pos) = mk' 0 t ht from
        ext_horiz (by simp) (by simp), dist_vertical, log_one, sub_zero]
    simp [hφ, hU, hax₀]
  have hinv : ∀ g ∈ P, φ g⁻¹ = -φ g := fun g hg => by
    have h2 := hadd g hg g⁻¹
    rw [mul_inv_cancel, show φ 1 = 0 by simp [hφ, hax₀]] at h2
    linarith
  have hmem : ∀ g ∈ Γ, cuspPoint a ∈ fixedBoundary g →
      boundaryMap a'.symm ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _) ∈ fixedBoundary g →
      g ∈ P := fun g hg h2 h3 => ⟨⟨hg, by rwa [ha']⟩, ⟨hg, by rwa [hb]⟩⟩
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ P, 0 < φ q := by
    have h0 := hmem g₀ hg₀ hξ₀ hη₀
    rcases lt_or_gt_of_ne fun h2 => hg₀1 (hzero g₀ h0 h2) with h2 | h2
    · exact ⟨g₀⁻¹, P.inv_mem h0, by rw [hinv g₀ h0]; linarith⟩
    · exact ⟨g₀, h0, h2⟩
  obtain ⟨p, ⟨hp, hp0, -⟩, hmin⟩ := Set.exists_min_image {g | g ∈ P ∧ 0 < φ g ∧ φ g ≤ φ q} φ
    ((hfin x₀ (φ q)).subset fun g ⟨hg, h2, h3⟩ =>
      ⟨hg.1.1, by rwa [hdist g hg, abs_of_pos h2]⟩) ⟨q, hq, hq0, le_rfl⟩
  have hzpow : ∀ m : ℤ, φ (p ^ m) = m * φ p := fun m => by
    induction m using Int.induction_on with
    | zero => simp [hφ, hax₀]
    | succ i hi => rw [add_comm, zpow_add, zpow_one, hadd p hp, hi]; push_cast; ring
    | pred i hi =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, hadd _ (P.inv_mem hp), hinv p hp, hi]
      push_cast
      ring
  refine ⟨p, hp.1.1, fun g hg h2 h3 => ⟨⌊φ g / φ p⌋, ?_⟩⟩
  have hd : p ^ (-⌊φ g / φ p⌋) * g ∈ P := P.mul_mem (P.zpow_mem hp _) (hmem g hg h2 h3)
  have hval : φ (p ^ (-⌊φ g / φ p⌋) * g) = φ g - ⌊φ g / φ p⌋ * φ p := by
    rw [hadd _ (P.zpow_mem hp _), hzpow]
    push_cast
    ring
  have hlo : (⌊φ g / φ p⌋ : ℝ) * φ p ≤ φ g := (le_div_iff₀ hp0).1 (Int.floor_le _)
  have hhi : φ g < ((⌊φ g / φ p⌋ : ℝ) + 1) * φ p := (div_lt_iff₀ hp0).1 (Int.lt_floor_add_one _)
  have hzero' : φ (p ^ (-⌊φ g / φ p⌋) * g) = 0 := by
    by_contra hne'
    have hpos : 0 < φ (p ^ (-⌊φ g / φ p⌋) * g) :=
      lt_of_le_of_ne (by rw [hval]; linarith) (Ne.symm hne')
    have hle : φ p ≤ φ q := hmin q ⟨hq, hq0, le_rfl⟩
    have := hmin _ ⟨hd, hpos, by rw [hval]; linarith⟩
    linarith
  have h4 := hzero _ hd hzero'
  rw [zpow_neg, inv_mul_eq_one] at h4
  exact h4

end Hyperbolic.HalfSpaceModel
