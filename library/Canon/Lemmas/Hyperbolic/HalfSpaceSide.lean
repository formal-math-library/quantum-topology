/-
The side of a vertical hyperplane of hyperbolic space: its distance and its completion.
-/
import Canon.Hyperbolic.ManifoldCompletion
import Canon.Lemmas.Hyperbolic.HalfSpaceGeodesic
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.PathDistance
import Canon.Lemmas.Hyperbolic.SpaceStructure

/-!
# The side of a vertical hyperplane of hyperbolic space

In the upper half-space `Uⁿ⁺¹` the points whose `i`-th coordinate is greater than `c`, for a
coordinate `i` other than the height, form one side of a vertical hyperplane, which is a totally
geodesic hyperplane of hyperbolic space.  This open side is a hyperbolic manifold, and its
distance, the infimum of the lengths of the paths that stay in it, is the distance of hyperbolic
space: the side is convex.  Its metric completion is therefore the closed side, a hyperbolic
manifold with geodesic boundary.

## Main definitions and results

* `Hyperbolic.HalfSpaceModel.sideOf i c`, `Hyperbolic.HalfSpaceModel.closedSideOf i c`: the open
  and the closed side `c < xᵢ` and `c ≤ xᵢ`.
* `Hyperbolic.HalfSpaceModel.fold`: the map that reflects the points with `xᵢ < c` in the
  hyperplane `xᵢ = c` and fixes the other points; it does not increase distances
  (`Hyperbolic.HalfSpaceModel.dist_fold_le`).
* `Hyperbolic.HalfSpaceModel.pathEDist_openStructure_sideOf`: the distance of the open side, as
  a hyperbolic manifold, is the distance of hyperbolic space.
* `Hyperbolic.HalfSpaceModel.completeSpace_closedSideOf`,
  `Hyperbolic.HalfSpaceModel.closure_sideOf`,
  `Hyperbolic.HalfSpaceModel.denseRange_inclusion_sideOf`: the closed side is complete, and the
  open side is dense in it.
-/

open Set Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The open side `c < xᵢ` of the hyperplane `xᵢ = c` in the upper half-space. -/
def sideOf (i : Fin (n + 1)) (c : ℝ) : Set (HalfSpaceModel n) :=
  {x | c < x.1 i}

/-- The closed side `c ≤ xᵢ` of the hyperplane `xᵢ = c` in the upper half-space. -/
def closedSideOf (i : Fin (n + 1)) (c : ℝ) : Set (HalfSpaceModel n) :=
  {x | c ≤ x.1 i}

/-- A point lies in the open side exactly when its `i`-th coordinate is greater than `c`. -/
theorem mem_sideOf {i : Fin (n + 1)} {c : ℝ} {x : HalfSpaceModel n} :
    x ∈ sideOf i c ↔ c < x.1 i :=
  Iff.rfl

/-- A point lies in the closed side exactly when its `i`-th coordinate is at least `c`. -/
theorem mem_closedSideOf {i : Fin (n + 1)} {c : ℝ} {x : HalfSpaceModel n} :
    x ∈ closedSideOf i c ↔ c ≤ x.1 i :=
  Iff.rfl

/-- Each coordinate is a continuous function on the upper half-space. -/
theorem continuous_coord (i : Fin (n + 1)) : Continuous fun x : HalfSpaceModel n => x.1 i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

/-- The open side of a hyperplane is open. -/
theorem isOpen_sideOf (i : Fin (n + 1)) (c : ℝ) : IsOpen (sideOf (n := n) i c) :=
  isOpen_lt continuous_const (continuous_coord i)

/-- The closed side of a hyperplane is closed. -/
theorem isClosed_closedSideOf (i : Fin (n + 1)) (c : ℝ) : IsClosed (closedSideOf (n := n) i c) :=
  isClosed_le continuous_const (continuous_coord i)

/-- The open side lies in the closed side. -/
theorem sideOf_subset_closedSideOf (i : Fin (n + 1)) (c : ℝ) :
    sideOf (n := n) i c ⊆ closedSideOf i c :=
  fun _ hx => mem_closedSideOf.2 (le_of_lt (mem_sideOf.1 hx))

/-- The closed side of a hyperplane, with the hyperbolic distance, is a complete metric space:
it is a closed subset of hyperbolic space, whose closed balls are compact. -/
theorem completeSpace_closedSideOf (i : Fin (n + 1)) (c : ℝ) :
    CompleteSpace (closedSideOf (n := n) i c) :=
  (isClosed_closedSideOf i c).completeSpace_coe

/-! ### Folding along a hyperplane -/

/-- Folding `ℝⁿ⁺¹` along the hyperplane `xᵢ = c`: the `i`-th coordinate `a` of a vector is
replaced by `c + |a - c|`, and the other coordinates are kept. -/
def foldVec (i : Fin (n + 1)) (c : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  v + (c + |v i - c| - v i) • EuclideanSpace.single i (1 : ℝ)

/-- The `i`-th coordinate of the folded vector. -/
theorem foldVec_apply_self (i : Fin (n + 1)) (c : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    foldVec i c v i = c + |v i - c| := by
  simp [foldVec]

/-- The other coordinates of the folded vector. -/
theorem foldVec_apply_of_ne {i j : Fin (n + 1)} (h : j ≠ i) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : foldVec i c v j = v j := by
  simp [foldVec, h]

/-- Folding does not increase Euclidean distances. -/
theorem norm_foldVec_sub_le (i : Fin (n + 1)) (c : ℝ) (v w : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖foldVec i c v - foldVec i c w‖ ≤ ‖v - w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [PiLp.sub_apply, PiLp.sub_apply]
  by_cases h : j = i
  · subst h
    rw [foldVec_apply_self, foldVec_apply_self]
    have h1 : c + |v j - c| - (c + |w j - c|) = |v j - c| - |w j - c| := by ring
    have h2 : |(|v j - c| - |w j - c|)| ≤ |v j - w j| := by
      have h3 := abs_abs_sub_abs_le_abs_sub (v j - c) (w j - c)
      rwa [show v j - c - (w j - c) = v j - w j by ring] at h3
    rw [h1]
    exact sq_le_sq.2 h2
  · rw [foldVec_apply_of_ne h, foldVec_apply_of_ne h]

/-- Folding is continuous. -/
theorem continuous_foldVec (i : Fin (n + 1)) (c : ℝ) : Continuous (foldVec (n := n) i c) := by
  unfold foldVec
  have h : Continuous fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i :=
    (EuclideanSpace.proj i).continuous
  fun_prop

/-- Folding the upper half-space along the vertical hyperplane `xᵢ = c`, for a coordinate `i`
other than the height: the points with `xᵢ < c` are reflected in the hyperplane, and the points
with `c ≤ xᵢ` are fixed. -/
def fold (i : Fin (n + 1)) (hi : i ≠ Fin.last n) (c : ℝ) (x : HalfSpaceModel n) :
    HalfSpaceModel n :=
  ⟨foldVec i c x.1, by
    rw [foldVec_apply_of_ne (Ne.symm hi)]
    exact x.2⟩

/-- Folding along a vertical hyperplane keeps heights. -/
theorem height_fold (i : Fin (n + 1)) (hi : i ≠ Fin.last n) (c : ℝ) (x : HalfSpaceModel n) :
    (fold i hi c x).height = x.height :=
  foldVec_apply_of_ne (Ne.symm hi) c x.1

/-- The folded point lies in the closed side of the hyperplane. -/
theorem fold_mem_closedSideOf (i : Fin (n + 1)) (hi : i ≠ Fin.last n) (c : ℝ)
    (x : HalfSpaceModel n) : fold i hi c x ∈ closedSideOf i c := by
  change c ≤ foldVec i c x.1 i
  rw [foldVec_apply_self]
  linarith [abs_nonneg (x.1 i - c)]

/-- Folding fixes the points of the closed side of the hyperplane. -/
theorem fold_of_mem_closedSideOf {i : Fin (n + 1)} (hi : i ≠ Fin.last n) {c : ℝ}
    {x : HalfSpaceModel n} (hx : x ∈ closedSideOf i c) : fold i hi c x = x := by
  have hx' : c ≤ x.1 i := hx
  refine Subtype.ext ?_
  change foldVec i c x.1 = x.1
  rw [foldVec, abs_of_nonneg (sub_nonneg.2 hx')]
  simp

/-- **Folding along a totally geodesic hyperplane does not increase hyperbolic distances.** -/
theorem dist_fold_le (i : Fin (n + 1)) (hi : i ≠ Fin.last n) (c : ℝ) (x y : HalfSpaceModel n) :
    dist (fold i hi c x) (fold i hi c y) ≤ dist x y := by
  rw [dist_eq, dist_eq, height_fold, height_fold]
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  have hpos : 0 < 2 * √(x.height * y.height) := by positivity
  refine mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.2 ?_) zero_le_two
  exact div_le_div_of_nonneg_right (norm_foldVec_sub_le i c x.1 y.1) hpos.le

/-- Folding along a vertical hyperplane is continuous. -/
theorem continuous_fold (i : Fin (n + 1)) (hi : i ≠ Fin.last n) (c : ℝ) :
    Continuous (fold (n := n) i hi c) :=
  ((continuous_foldVec i c).comp continuous_subtype_val).subtype_mk _

/-! ### The distance of the open side -/

/-- **The side of a vertical hyperplane is convex.**  The distance of the open side `c < xᵢ` of
a vertical hyperplane of the upper half-space, as a hyperbolic manifold, is the distance of
hyperbolic space: a shortest path of hyperbolic space between two points of the side, folded
along a hyperplane `xᵢ = c'` with `c < c'` that does not separate the two points from the side,
stays in the side and is not longer. -/
theorem pathEDist_openStructure_sideOf {i : Fin (n + 1)} (hi : i ≠ Fin.last n) (c : ℝ)
    (x y : sideOf (n := n) i c) :
    ManifoldStructure.pathEDist (Space.openStructure (d := n + 1) (isOpen_sideOf i c)) x y =
      edist (x : HalfSpaceModel n) y := by
  refine le_antisymm ?_ (edist_le_pathEDist_ofLocalHomeomorph (d := n + 1)
    (f := (Subtype.val : sideOf (n := n) i c → HalfSpaceModel n))
    (isOpen_sideOf i c).isOpenEmbedding_subtypeVal.isLocalHomeomorph x y)
  obtain ⟨γ, hγ⟩ := exists_path_eVariationOn_eq x.1 y.1
  set c' : ℝ := min (x.1.1 i) (y.1.1 i) with hc'
  have hcc' : c < c' := lt_min x.2 y.2
  have hmem : ∀ t, fold i hi c' (γ t) ∈ sideOf i c := fun t =>
    lt_of_lt_of_le hcc' (fold_mem_closedSideOf i hi c' (γ t))
  let γ' : Path x y :=
    { toFun := fun t => ⟨fold i hi c' (γ t), hmem t⟩
      continuous_toFun := ((continuous_fold i hi c').comp γ.continuous).subtype_mk hmem
      source' := Subtype.ext (by
        change fold i hi c' (γ 0) = x.1
        rw [γ.source]
        exact fold_of_mem_closedSideOf hi (mem_closedSideOf.2 (min_le_left _ _)))
      target' := Subtype.ext (by
        change fold i hi c' (γ 1) = y.1
        rw [γ.target]
        exact fold_of_mem_closedSideOf hi (mem_closedSideOf.2 (min_le_right _ _))) }
  refine (pathEDist_ofLocalHomeomorph_le_eVariationOn (d := n + 1)
    (f := (Subtype.val : sideOf (n := n) i c → HalfSpaceModel n))
    (isOpen_sideOf i c).isOpenEmbedding_subtypeVal γ').trans ?_
  rw [← hγ]
  have hlip : LipschitzWith 1 (fold (n := n) i hi c') :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [NNReal.coe_one, one_mul]
      exact dist_fold_le i hi c' p q
  have h := (hlip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := γ) (s := univ)
    (mapsTo_univ _ _)
  rw [ENNReal.coe_one, one_mul] at h
  exact h

/-! ### The completion of the open side -/

/-- The closure of the open side of a hyperplane is the closed side. -/
theorem closure_sideOf (i : Fin (n + 1)) (c : ℝ) :
    closure (sideOf (n := n) i c) = closedSideOf i c := by
  refine Subset.antisymm
    (closure_minimal (sideOf_subset_closedSideOf i c) (isClosed_closedSideOf i c)) fun x hx => ?_
  have hx' : c ≤ x.1 i := hx
  -- the points `x + ε eᵢ` lie in the open side and tend to `x`
  have hpos : ∀ k : ℕ, 0 < (x.1 + (1 / ((k : ℝ) + 1)) • EuclideanSpace.single i (1 : ℝ))
      (Fin.last n) := fun k => by
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : 0 < x.1 (Fin.last n) := x.2
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs
    · linarith
    · linarith
  refine mem_closure_of_tendsto (f := fun k : ℕ =>
    (⟨x.1 + (1 / ((k : ℝ) + 1)) • EuclideanSpace.single i (1 : ℝ), hpos k⟩ : HalfSpaceModel n))
    (b := atTop) ?_ (Eventually.of_forall fun k => ?_)
  · refine (isOpenEmbedding_val (n := n)).isInducing.tendsto_nhds_iff.2 ?_
    change Tendsto (fun k : ℕ => x.1 + (1 / ((k : ℝ) + 1)) • EuclideanSpace.single i (1 : ℝ))
      atTop (𝓝 x.1)
    have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) • EuclideanSpace.single i (1 : ℝ))
        atTop (𝓝 ((0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const _
    have h1 := (tendsto_const_nhds (x := x.1)).add h0
    rwa [zero_smul, add_zero] at h1
  · change c < (x.1 + (1 / ((k : ℝ) + 1)) • EuclideanSpace.single i (1 : ℝ)) i
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one]
    linarith

/-- The open side of a hyperplane is dense in the closed side. -/
theorem denseRange_inclusion_sideOf (i : Fin (n + 1)) (c : ℝ) :
    DenseRange (Set.inclusion (sideOf_subset_closedSideOf (n := n) i c)) := by
  intro z
  rw [closure_subtype]
  have h : (Subtype.val : closedSideOf (n := n) i c → HalfSpaceModel n) ''
      range (Set.inclusion (sideOf_subset_closedSideOf (n := n) i c)) = sideOf i c := by
    ext p
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact q.2
    · intro hp
      exact ⟨_, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
  rw [h, closure_sideOf]
  exact z.2

end Hyperbolic.HalfSpaceModel
