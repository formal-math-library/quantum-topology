import Canon.Lemmas.AlgebraicTopology.KanRealization.Extend
import Canon.Lemmas.AlgebraicTopology.KanRealization.Maps
import Canon.Lemmas.Topology.SimplexToClosedBallBijective
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The realisation of a simplicial set is a CW complex

The geometric realisation of a simplicial set carries Mathlib's structure of a CW complex, with
one cell for every nondegenerate simplex. The characteristic map of a cell is that of the
simplex, read on the closed ball of the supremum norm through the radial homeomorphism
`stdSimplex.toClosedBallHomeomorph`, which takes the boundary of the simplex to the sphere.

## Main definitions

* `FoundationalLemmas.OmegaExamples.realizationCWComplex X`: the structure of a CW complex.
-/

noncomputable section

universe u

open CategoryTheory Opposite Set Metric

namespace FoundationalLemmas.OmegaExamples

/-- The homeomorphism of the closed unit ball with the standard simplex. -/
def ballSimplex (n : ℕ) : closedBall (0 : Fin n → ℝ) 1 ≃ₜ _root_.stdSimplex ℝ (Fin (n + 1)) :=
  (_root_.stdSimplex.toClosedBallHomeomorph n).symm

/-- The open ball goes to the interior points of the simplex. -/
theorem norm_lt_one_iff {n : ℕ} (y : closedBall (0 : Fin n → ℝ) 1) :
    ‖(y : Fin n → ℝ)‖ < 1 ↔ ∀ j, 0 < (ballSimplex n y : Fin (n + 1) → ℝ) j := by
  obtain ⟨x, rfl⟩ := (_root_.stdSimplex.toClosedBallHomeomorph n).surjective y
  rw [ballSimplex, Homeomorph.symm_apply_apply]
  exact _root_.stdSimplex.norm_toClosedBall_lt_one_iff n x

variable (X : SSet.{u})

open Classical in
/-- The characteristic map of the cell of a nondegenerate simplex, on the whole of `ℝⁿ`. -/
def cellFun {n : ℕ} (σ : X.nonDegenerate n) (y : Fin n → ℝ) : SSet.toTop.obj X :=
  SSet.simplexMap σ.1 (ballSimplex n
    (if h : y ∈ closedBall (0 : Fin n → ℝ) 1 then ⟨y, h⟩
      else ⟨0, mem_closedBall_self zero_le_one⟩))

/-- On the closed ball the characteristic map is that of the simplex. -/
theorem cellFun_apply {n : ℕ} (σ : X.nonDegenerate n) (y : closedBall (0 : Fin n → ℝ) 1) :
    cellFun X σ y.1 = SSet.simplexMap σ.1 (ballSimplex n y) := by
  simp only [cellFun, dif_pos y.2]

/-- The characteristic map is continuous on the closed ball. -/
theorem continuousOn_cellFun {n : ℕ} (σ : X.nonDegenerate n) :
    ContinuousOn (cellFun X σ) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact ((SSet.simplexMap σ.1).continuous.comp (ballSimplex n).continuous).congr
    fun y => (cellFun_apply X σ y).symm

/-- The closed cell is the image of the simplex. -/
theorem image_cellFun_closedBall {n : ℕ} (σ : X.nonDegenerate n) :
    cellFun X σ '' closedBall 0 1 = range (SSet.simplexMap σ.1) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (cellFun_apply X σ ⟨y, hy⟩).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ((ballSimplex n).symm t).2,
      (cellFun_apply X σ _).trans (congrArg _ ((ballSimplex n).apply_symm_apply t))⟩

/-- A point of a closed ball has the dimension `n` of its cell exactly when it is in the open
ball. -/
theorem cellDim_cellFun {n : ℕ} (σ : X.nonDegenerate n) (y : Fin n → ℝ)
    (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) :
    SSet.cellDim (cellFun X σ y) = n ↔ y ∈ ball (0 : Fin n → ℝ) 1 := by
  rw [mem_ball_zero_iff, norm_lt_one_iff ⟨y, hy⟩, cellFun_apply X σ ⟨y, hy⟩]
  refine ⟨fun h j => lt_of_le_of_ne ((ballSimplex n ⟨y, hy⟩).2.1 j) fun hj => ?_,
    fun h => SSet.cellDim_simplexMap σ _ h⟩
  exact (SSet.cellDim_simplexMap_lt σ.1 _ ⟨j, hj.symm⟩).ne h

/-- Two points of open balls with one image lie in one cell and are equal. -/
theorem eq_of_cellFun_eq {n m : ℕ} (σ : X.nonDegenerate n) (τ : X.nonDegenerate m)
    {y : Fin n → ℝ} {z : Fin m → ℝ} (hy : y ∈ ball (0 : Fin n → ℝ) 1)
    (hz : z ∈ ball (0 : Fin m → ℝ) 1) (h : cellFun X σ y = cellFun X τ z) :
    (⟨n, σ, y⟩ : Σ k, X.nonDegenerate k × (Fin k → ℝ)) = ⟨m, τ, z⟩ := by
  have hy' := ball_subset_closedBall hy
  have hz' := ball_subset_closedBall hz
  rw [cellFun_apply X σ ⟨y, hy'⟩, cellFun_apply X τ ⟨z, hz'⟩] at h
  have e := SSet.eq_of_simplexMap_eq σ τ _ _
    ((norm_lt_one_iff ⟨y, hy'⟩).1 (mem_ball_zero_iff.1 hy))
    ((norm_lt_one_iff ⟨z, hz'⟩).1 (mem_ball_zero_iff.1 hz)) h
  obtain rfl : n = m := congrArg Sigma.fst e
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, hyz⟩ := e
  obtain rfl : y = z := congrArg Subtype.val ((ballSimplex n).injective hyz)
  rfl

/-- The characteristic map is injective on the open ball. -/
theorem injOn_cellFun {n : ℕ} (σ : X.nonDegenerate n) :
    InjOn (cellFun X σ) (ball 0 1) := fun _ hy _ hz h => by
  simpa using eq_of_cellFun_eq X σ σ hy hz h

/-- The inverse of a characteristic map is continuous on the open cell. -/
theorem continuousOn_invFunOn_cellFun {n : ℕ} (σ : X.nonDegenerate n) :
    ContinuousOn (Function.invFunOn (cellFun X σ) (ball 0 1)) (cellFun X σ '' ball 0 1) := by
  have := SSet.t2Space_toTop (X := X)
  have hinv : ∀ y ∈ ball (0 : Fin n → ℝ) 1,
      Function.invFunOn (cellFun X σ) (ball 0 1) (cellFun X σ y) = y :=
    fun y hy => (injOn_cellFun X σ).leftInvOn_invFunOn hy
  refine continuousOn_iff_isClosed.2 fun C hC =>
    ⟨cellFun X σ '' (closedBall 0 1 ∩ C),
      (((isCompact_closedBall 0 1).inter_right hC).image_of_continuousOn
        ((continuousOn_cellFun X σ).mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    refine ⟨⟨y, ⟨ball_subset_closedBall hy, ?_⟩, rfl⟩, y, hy, rfl⟩
    have hx' : Function.invFunOn (cellFun X σ) (ball 0 1) (cellFun X σ y) ∈ C := hx
    rwa [hinv y hy] at hx'
  · rintro ⟨⟨z, ⟨hz, hzC⟩, hzy⟩, y, hy, rfl⟩
    have hzb : z ∈ ball (0 : Fin n → ℝ) 1 := (cellDim_cellFun X σ z hz).1
      (by rw [hzy]; exact (cellDim_cellFun X σ y (ball_subset_closedBall hy)).2 hy)
    obtain rfl : z = y := injOn_cellFun X σ hzb hy hzy
    refine ⟨?_, z, hy, rfl⟩
    show Function.invFunOn (cellFun X σ) (ball 0 1) (cellFun X σ z) ∈ C
    rwa [hinv z hy]

/-- The geometric realisation of a simplicial set is a CW complex whose cells are its
nondegenerate simplices. -/
@[instance_reducible]
def realizationCWComplex : Topology.CWComplex (univ : Set (SSet.toTop.obj X)) where
  cell n := X.nonDegenerate n
  map n σ := (injOn_cellFun X σ).toPartialEquiv (cellFun X σ) (ball 0 1)
  source_eq _ _ := rfl
  continuousOn _ σ := continuousOn_cellFun X σ
  continuousOn_symm _ σ := continuousOn_invFunOn_cellFun X σ
  pairwiseDisjoint' := by
    rintro ⟨n, σ⟩ - ⟨m, τ⟩ - hne
    refine disjoint_left.2 ?_
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    have e := eq_of_cellFun_eq X σ τ hy hz hzy.symm
    exact hne (congrArg (fun p : Σ k, X.nonDegenerate k × (Fin k → ℝ) =>
      (⟨p.1, p.2.1⟩ : Σ k, X.nonDegenerate k)) e)
  mapsTo' n σ := by
    classical
    obtain ⟨S, hS, hSσ⟩ := SSet.finite_cells_simplexMap σ.1
    refine ⟨fun m => (hS.preimage (f := fun τ : X.nonDegenerate m =>
      (⟨m, τ⟩ : Σ k, X.nonDegenerate k)) fun a _ b _ h => eq_of_heq (Sigma.mk.inj h).2).toFinset,
      fun y hy => ?_⟩
    have hy' := sphere_subset_closedBall hy
    have hlt : SSet.cellDim (cellFun X σ y) < n := by
      rw [cellFun_apply X σ ⟨y, hy'⟩]
      refine SSet.cellDim_simplexMap_lt σ.1 _ ?_
      by_contra hne
      simp only [not_exists] at hne
      refine ((norm_lt_one_iff ⟨y, hy'⟩).2 fun j =>
        lt_of_le_of_ne ((ballSimplex n ⟨y, hy'⟩).2.1 j) (Ne.symm (hne j))).ne ?_
      simpa using hy
    obtain ⟨τ, v, hv, hτ⟩ := SSet.exists_cell (cellFun X σ y)
    simp only [mem_iUnion, exists_prop, Finite.mem_toFinset, mem_preimage]
    refine ⟨_, hlt, τ, hSσ _ τ v hv ⟨_, ((cellFun_apply X σ ⟨y, hy'⟩).symm.trans hτ.symm)⟩, ?_⟩
    change cellFun X σ y ∈ cellFun X τ '' closedBall 0 1
    rw [image_cellFun_closedBall]
    exact ⟨v, hτ⟩
  closed' A _ hA := by
    refine SSet.isClosed_iff_simplexMap.2 fun n σ => ?_
    have h := hA n σ
    change IsClosed (A ∩ cellFun X σ '' closedBall 0 1) at h
    rw [image_cellFun_closedBall] at h
    rw [← preimage_inter_range]
    exact h.preimage (SSet.simplexMap σ.1).continuous
  union' := eq_univ_of_forall fun x => by
    obtain ⟨τ, v, -, hτ⟩ := SSet.exists_cell x
    simp only [mem_iUnion]
    refine ⟨_, τ, ?_⟩
    change x ∈ cellFun X τ '' closedBall 0 1
    rw [image_cellFun_closedBall]
    exact ⟨v, hτ⟩

end FoundationalLemmas.OmegaExamples
