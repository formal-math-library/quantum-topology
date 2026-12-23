/-
Frames of a flat `SL(n, ℂ)`-bundle on a three-manifold that prolong parallel flags on the
boundary.
-/
import Canon.Lemmas.Covering.LocalPotential
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Gauge.CheegerChernSimons.Gauge
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Ptolemy.GenericTuple
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Frames adapted to flags on the boundary

For a path transport with values in `SL(n, ℂ)` on a compact three-manifold with boundary let `f`
give at every boundary point a coset of the group `N` of upper unitriangular matrices that is
parallel along the boundary. The flat bundle has a frame with determinant one, smooth in every
potential, whose coset on the boundary is that of `f`. Local constant representatives are combined
by a partition of unity, `N` being convex; the first `n - 1` columns are made independent by a
combination of finitely many sections, cut off on the boundary, the bad parameters forming a set
of small Hausdorff dimension; the last column solves the affine equation `det = 1`.

## Main results

* `Gauge.exists_flag_extension`: the prolongation of the cosets.
* `Gauge.exists_flag_independent`: the first `n - 1` columns.
* `Gauge.exists_flag_frame`: the frame.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set Filter Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {G : Type*} [Group G]
  {τ : PathTransport X G}

/-- Potentials on open sets differ by locally constant factors on the left. -/
theorem IsPotentialOn.eventually_mul_inv_eq {U V : Set X} {u u' : X → G} (hU : IsOpen U)
    (hV : IsOpen V) (hu : τ.IsPotentialOn U u) (hu' : τ.IsPotentialOn V u') {x : X}
    (hx : x ∈ U ∩ V) : ∀ᶠ y in 𝓝 x, u' y * (u y)⁻¹ = u' x * (u x)⁻¹ := by
  obtain ⟨C, hC⟩ := (hu.mono (pathComponentIn_subset.trans inter_subset_left)).exists_const_mul
    (hu'.mono (pathComponentIn_subset.trans inter_subset_right))
    (isPathConnected_pathComponentIn hx)
  filter_upwards [((hU.inter hV).pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)]
    with y hy
  rw [hC y hy, hC x (mem_pathComponentIn_self hx), mul_inv_cancel_right, mul_inv_cancel_right]

end PathTransport

namespace Gauge

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {n m : ℕ}

/-- Membership of the group of upper unitriangular matrices, by entries. -/
theorem mem_unipotentSubgroup_iff_entries {a : SpecialLinearGroup (Fin n) ℂ} :
    a ∈ Ptolemy.unipotentSubgroup n ↔ ∀ i j : Fin n, j ≤ i → a.1 i j = if i = j then 1 else 0 := by
  rw [Ptolemy.mem_unipotentSubgroup_iff]
  refine ⟨fun h i j hij => ?_, fun h j hj r hr => ?_⟩
  · simpa [Fin.ext_iff] using h j j.2 i hij
  · simpa [Fin.ext_iff] using h r ⟨j, hj⟩ hr

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A cut-off local matrix of sections is smooth in every potential. -/
theorem contMDiffAt_potential_mul_smul
    {τ : PathTransport M (SpecialLinearGroup (Fin n) ℂ)} {U V : Set M}
    {u u' : M → SpecialLinearGroup (Fin n) ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hu : τ.IsPotentialOn U u) (hu' : τ.IsPotentialOn V u') {φ : M → ℝ}
    (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ) (hφV : tsupport φ ⊆ V)
    {F : M → Matrix (Fin n) (Fin n) ℂ}
    (hF : ∀ y ∈ V, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ F y) {x : M} (hx : x ∈ U) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      (fun y => (u y).1 * (φ y • (((u' y)⁻¹).1 * F y))) x := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  by_cases hk : x ∈ tsupport φ
  · set C := u x * (u' x)⁻¹ with hC
    refine ((hφ.contMDiffAt).smul (((contDiff_const (c := C.1)).mul contDiff_id).comp_contMDiffAt
      (hF x (hφV hk)))).congr_of_eventuallyEq ?_
    filter_upwards [hu'.eventually_mul_inv_eq hV hU hu ⟨hφV hk, hx⟩] with y hy
    show (u y).1 * (φ y • (((u' y)⁻¹).1 * F y)) = φ y • (C.1 * F y)
    rw [mul_smul_comm, ← mul_assoc, ← SpecialLinearGroup.coe_mul, hy]
  · refine (contMDiffAt_const (c := (0 : Matrix (Fin n) (Fin n) ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hk] with y hy
    simp [hy]

variable (τ : PathTransport M (SpecialLinearGroup (Fin n) ℂ))

/-- Cosets parallel along the boundary are, in a potential, constant near a boundary point. -/
theorem eventually_coset_eq {f : M → SpecialLinearGroup (Fin n) ℂ}
    (hf : ∀ (a b : M) (γ : Path a b), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
      (f a)⁻¹ * τ.toFun γ * f b ∈ Ptolemy.unipotentSubgroup n) {U : Set M}
    {u : M → SpecialLinearGroup (Fin n) ℂ} (hU : IsOpen U) (hu : τ.IsPotentialOn U u) {x : M}
    (hxU : x ∈ U) (hx : x ∈ (𝓡∂ 3).boundary M) :
    ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ 3).boundary M →
      (u x * f x)⁻¹ * (u y * f y) ∈ Ptolemy.unipotentSubgroup n := by
  filter_upwards [Manifold.HalfSpace.eventually_joinedIn_boundary hx (hU.mem_nhds hxU)]
    with y hy hyB
  have hj := hy hyB
  have h := hf x y hj.somePath fun t => (hj.somePath_mem t).2
  rw [hu hj.somePath fun t => (hj.somePath_mem t).1] at h
  simpa only [_root_.mul_inv_rev, mul_assoc] using h

variable [T2Space M] [CompactSpace M]

/-- **The prolongation of the cosets.** Cosets parallel along the boundary are prolonged by a
field of matrices that is smooth in every potential. -/
theorem exists_flag_extension {f : M → SpecialLinearGroup (Fin n) ℂ}
    (hf : ∀ (a b : M) (γ : Path a b), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
      (f a)⁻¹ * τ.toFun γ * f b ∈ Ptolemy.unipotentSubgroup n) :
    ∃ Φ : M → Matrix (Fin n) (Fin n) ℂ,
      (∀ x ∈ (𝓡∂ 3).boundary M,
        ∃ g ∈ Ptolemy.unipotentSubgroup n, Φ x = (f x * g).1) ∧
      ∀ (U : Set M) (u : M → SpecialLinearGroup (Fin n) ℂ), IsOpen U → τ.IsPotentialOn U u →
        ∀ x ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
          (fun y => (u y).1 * Φ y) x := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have hbd : IsClosed ((𝓡∂ 3).boundary M) := (𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)
  choose U u hUo hxU hu using fun x : M => τ.exists_isPotentialOn_nhds
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M) x
  have hV : ∀ x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U x ∧ ∀ y ∈ V, y ∈ (𝓡∂ 3).boundary M →
      (u x x * f x)⁻¹ * (u x y * f y) ∈ Ptolemy.unipotentSubgroup n := by
    intro x
    by_cases hx : x ∈ (𝓡∂ 3).boundary M
    · obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1
        (inter_mem ((hUo x).mem_nhds (hxU x))
          (eventually_coset_eq τ hf (hUo x) (hu x) (hxU x) hx))
      exact ⟨V, hVo, hxV, fun y hy => (hV hy).1, fun y hy => (hV hy).2⟩
    · exact ⟨U x ∩ ((𝓡∂ 3).boundary M)ᶜ, (hUo x).inter hbd.isOpen_compl, ⟨hxU x, hx⟩,
        inter_subset_left, fun y hy hyb => absurd hyb hy.2⟩
  choose V hVo hxV hVU hVN using hV
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) (M := M) isClosed_univ
    (fun k : t => V k) (fun k => hVo k) fun x _ => by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion.2 ⟨⟨k, hk⟩, hxk⟩
  refine ⟨fun y => ∑ k, φ k y • (((u k y)⁻¹).1 * (u k k * f k).1), fun y hy => ?_,
    fun W w hW hw x hx => ?_⟩
  · let N' : Matrix (Fin n) (Fin n) ℂ :=
      ∑ k, φ k y • ((f y)⁻¹ * ((u k y)⁻¹ * (u k k * f k))).1
    have hsum := φ.sum_eq_one (mem_univ y)
    rw [finsum_eq_sum_of_fintype] at hsum
    have hN : ∀ i j : Fin n, j ≤ i → N' i j = if i = j then 1 else 0 := by
      intro i j hij
      have hk : ∀ k : t, (φ k y • ((f y)⁻¹ * ((u k y)⁻¹ * (u k k * f k))).1) i j =
          φ k y • (if i = j then 1 else 0 : ℂ) := by
        intro k
        by_cases h0 : φ k y = 0
        · simp [h0]
        have h := inv_mem (hVN k y (hφ k (subset_tsupport _ h0)) hy)
        simp only [_root_.mul_inv_rev, inv_inv, mul_assoc] at h
        rw [Matrix.smul_apply, mem_unipotentSubgroup_iff_entries.1 h i j hij]
      simp only [N', Matrix.sum_apply, hk, ← Finset.sum_smul, hsum, one_smul]
    have hdet : N'.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular fun i j (hij : j < i) =>
        (hN i j hij.le).trans (if_neg hij.ne')]
      exact Finset.prod_eq_one fun i _ => (hN i i le_rfl).trans (if_pos rfl)
    refine ⟨⟨N', hdet⟩, mem_unipotentSubgroup_iff_entries.2 hN, ?_⟩
    show _ = (f y).1 * N'
    simp only [N', Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  · simp only [Finset.mul_sum]
    exact ContMDiffAt.sum fun k _ => contMDiffAt_potential_mul_smul hW (hVo k) hw
      ((hu k).mono (hVU k)) (φ k).contMDiff (hφ k) (F := fun _ => (u k k * f k).1)
      (fun _ _ => contMDiffAt_const) hx

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [T2Space M] [CompactSpace M] in
/-- A matrix of determinant one does not change the independence of the first columns. -/
theorem linearIndependent_mul_iff (a : SpecialLinearGroup (Fin (m + 1)) ℂ)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    LinearIndependent ℂ (fun (l : Fin m) r => (a.1 * X) r l.castSucc) ↔
      LinearIndependent ℂ (fun (l : Fin m) r => X r l.castSucc) := by
  have he : (fun (l : Fin m) r => (a.1 * X) r l.castSucc) =
      a.1.mulVecLin ∘ fun (l : Fin m) r => X r l.castSucc := by
    funext l r
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [he]
  exact a.1.mulVecLin.linearIndependent_iff (LinearMap.ker_eq_bot.2
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (by simp))))

variable {σ : PathTransport M (SpecialLinearGroup (Fin (m + 1)) ℂ)}

/-- **The first columns.** A field of matrices, smooth in every potential, whose first columns
are independent on the boundary is changed off the boundary so that they are independent
everywhere. -/
theorem exists_flag_independent {Φ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hΦb : ∀ x ∈ (𝓡∂ 3).boundary M, LinearIndependent ℂ (fun (l : Fin m) r => Φ x r l.castSucc))
    (hΦ : ∀ (U : Set M) (u : M → SpecialLinearGroup (Fin (m + 1)) ℂ), IsOpen U →
      σ.IsPotentialOn U u → ∀ x ∈ U, ContMDiffAt (𝓡∂ 3)
        𝓘(ℝ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∞ (fun y => (u y).1 * Φ y) x) :
    ∃ Ψ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      (∀ x, LinearIndependent ℂ (fun (l : Fin m) r => Ψ x r l.castSucc)) ∧
      EqOn Ψ Φ ((𝓡∂ 3).boundary M) ∧
      ∀ (U : Set M) (u : M → SpecialLinearGroup (Fin (m + 1)) ℂ), IsOpen U →
        σ.IsPotentialOn U u → ∀ x ∈ U, ContMDiffAt (𝓡∂ 3)
          𝓘(ℝ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∞ (fun y => (u y).1 * Ψ y) x := by
  classical
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₁⟩⟩
  · exact ⟨Φ, fun y => isEmptyElim y, fun _ _ => rfl, hΦ⟩
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have hbd : IsClosed ((𝓡∂ 3).boundary M) := (𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)
  choose U u hUo hxU hu using fun x : M => σ.exists_isPotentialOn_nhds
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M) x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) (M := M) isClosed_univ
    (fun k : t => U k) (fun k => hUo k) fun x _ => by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion.2 ⟨⟨k, hk⟩, hxk⟩
  have hcols : Continuous fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ =>
      fun (l : Fin m) r => X r l.castSucc := by
    fun_prop
  have hZ : IsClosed {y | ¬ LinearIndependent ℂ (fun (l : Fin m) r => Φ y r l.castSucc)} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    have hy' : LinearIndependent ℂ (fun (l : Fin m) r => Φ y r l.castSucc) :=
      not_not.1 hy
    filter_upwards [(hcols.continuousAt.comp
      (hΦ _ _ (hUo y) (hu y) y (hxU y)).continuousAt).preimage_mem_nhds
        (isOpen_setOfPred_linearIndependent.mem_nhds ((linearIndependent_mul_iff _ _).2 hy'))]
      with z hz h
    exact h ((linearIndependent_mul_iff _ _).1 hz)
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 3) (n := (⊤ : ℕ∞)) hbd
    hZ (disjoint_left.2 fun y hy h => h (hΦb y hy))
  let A : t → (t × Fin (m + 1) → Fin (m + 1) → ℂ) →L[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun k => LinearMap.toContinuousLinearMap
      { toFun := fun a => Matrix.of fun r l => a (k, l) r
        map_add' := fun a a' => by ext r l; rfl
        map_smul' := fun c a => by ext r l; rfl }
  let col : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ →L[ℝ] Fin (m + 1) → ℂ :=
    fun l => LinearMap.toContinuousLinearMap
      { toFun := fun X r => X r l
        map_add' := fun X X' => rfl
        map_smul' := fun c X => rfl }
  let vec : (t × Fin (m + 1) → Fin (m + 1) → ℂ) → M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun a y => Φ y + ψ y • ∑ k, φ k y • (((u k y)⁻¹).1 * A k a)
  have hvec : ∀ a {W : Set M} {w : M → SpecialLinearGroup (Fin (m + 1)) ℂ}, IsOpen W →
      σ.IsPotentialOn W w → ∀ x ∈ W, ContMDiffAt (𝓡∂ 3)
        𝓘(ℝ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∞ (fun y => (w y).1 * vec a y) x := by
    intro a W w hW hw x hx
    simp only [vec, mul_add, mul_smul_comm ((ψ : M → ℝ) _), Finset.mul_sum]
    exact (hΦ W w hW hw x hx).add (ψ.contMDiff.contMDiffAt.smul
      (ContMDiffAt.sum fun k _ => contMDiffAt_potential_mul_smul hW (hUo k) hw (hu k)
        (φ k).contMDiff (hφ k) (F := fun _ => A k a) (fun _ _ => contMDiffAt_const) hx))
  -- the bad parameters
  let ext : ∀ p : t × Fin (m + 1),
      ({q : t × Fin (m + 1) // q ≠ p} → Fin (m + 1) → ℂ) →L[ℝ]
        t × Fin (m + 1) → Fin (m + 1) → ℂ := fun p =>
    ContinuousLinearMap.pi fun q =>
      if h : q = p then 0 else ContinuousLinearMap.proj (⟨q, h⟩ : {q : t × Fin (m + 1) // q ≠ p})
  let F : ∀ (k : t) (i : Fin m), M → EuclideanSpace ℝ (Fin 3) ×
      ({q : t × Fin (m + 1) // q ≠ (k, i.castSucc)} → Fin (m + 1) → ℂ) ×
        ({l : Fin m // l ≠ i} → ℂ) → t × Fin (m + 1) → Fin (m + 1) → ℂ := fun k i x p =>
    ext _ p.2.1 + ContinuousLinearMap.single ℝ (fun _ : t × Fin (m + 1) => Fin (m + 1) → ℂ)
      (k, i.castSucc)
      ((ψ ((extChartAt (𝓡∂ 3) x).symm p.1) * φ k ((extChartAt (𝓡∂ 3) x).symm p.1))⁻¹ •
        ((∑ l, p.2.2 l • col l.1.castSucc ((u k ((extChartAt (𝓡∂ 3) x).symm p.1)).1 *
            vec (ext _ p.2.1) ((extChartAt (𝓡∂ 3) x).symm p.1))) -
          col i.castSucc ((u k ((extChartAt (𝓡∂ 3) x).symm p.1)).1 *
            vec (ext _ p.2.1) ((extChartAt (𝓡∂ 3) x).symm p.1))))
  let D : ∀ (k : t) (i : Fin m), M → Set (EuclideanSpace ℝ (Fin 3) ×
      ({q : t × Fin (m + 1) // q ≠ (k, i.castSucc)} → Fin (m + 1) → ℂ) ×
        ({l : Fin m // l ≠ i} → ℂ)) :=
    fun k i x => {p | p.1 ∈ (extChartAt (𝓡∂ 3) x).target ∧
      (extChartAt (𝓡∂ 3) x).symm p.1 ∈ U k ∧
      ψ ((extChartAt (𝓡∂ 3) x).symm p.1) * φ k ((extChartAt (𝓡∂ 3) x).symm p.1) ≠ 0}
  have hFlip : ∀ k i x, ∀ p ∈ D k i x, ∃ K : NNReal, ∃ s ∈ 𝓝[D k i x] p,
      LipschitzOnWith K (F k i x) s := by
    intro k i x p hp
    set φx := extChartAt (𝓡∂ 3) x with hφx
    set y := φx.symm p.1 with hy
    have hpull : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : M → W},
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, W) ∞ g y → ContDiffWithinAt ℝ ∞
          (fun q : EuclideanSpace ℝ (Fin 3) ×
            ({q : t × Fin (m + 1) // q ≠ (k, i.castSucc)} → Fin (m + 1) → ℂ) ×
              ({l : Fin m // l ≠ i} → ℂ) => g (φx.symm q.1)) (range (𝓡∂ 3) ×ˢ univ) p := by
      intro W _ _ g hg
      have h1 := hg.comp_contMDiffWithinAt p.1
        (contMDiffWithinAt_extChartAt_symm_range (I := 𝓡∂ 3) (n := ∞) x hp.1)
      exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h1).comp p
        contDiff_fst.contDiffWithinAt fun q hq => hq.1
    have hext : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ×
        ({q : t × Fin (m + 1) // q ≠ (k, i.castSucc)} → Fin (m + 1) → ℂ) ×
          ({l : Fin m // l ≠ i} → ℂ) => ext _ q.2.1) :=
      (ext _).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hw : ContDiffWithinAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ×
        ({q : t × Fin (m + 1) // q ≠ (k, i.castSucc)} → Fin (m + 1) → ℂ) ×
          ({l : Fin m // l ≠ i} → ℂ) =>
        (u k (φx.symm q.1)).1 * vec (ext _ q.2.1) (φx.symm q.1)) (range (𝓡∂ 3) ×ˢ univ) p := by
      have heq : ∀ (a : t × Fin (m + 1) → Fin (m + 1) → ℂ) (z : M), (u k z).1 * vec a z =
          (u k z).1 * Φ z + ψ z • ∑ l, ((u k z).1 * (φ l z • (((u l z)⁻¹).1 * 1))) * A l a :=
        fun a z => by
          simp only [vec, mul_add, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, mul_one,
            mul_assoc]
      simp only [heq]
      exact (hpull (hΦ _ _ (hUo k) (hu k) y hp.2.1)).add
        ((hpull ψ.contMDiff.contMDiffAt).smul (ContDiffWithinAt.sum fun l _ =>
          (hpull (contMDiffAt_potential_mul_smul (hUo k) (hUo l) (hu k) (hu l) (φ l).contMDiff
            (hφ l) (F := fun _ => 1) (fun _ _ => contMDiffAt_const) hp.2.1)).mul
              ((A l).contDiff.comp hext).contDiffWithinAt))
    have hc : ∀ l : Fin (m + 1), ContDiffWithinAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ×
        ({q : t × Fin (m + 1) // q ≠ (k, i.castSucc)} → Fin (m + 1) → ℂ) ×
          ({l : Fin m // l ≠ i} → ℂ) =>
        col l ((u k (φx.symm q.1)).1 * vec (ext _ q.2.1) (φx.symm q.1)))
        (range (𝓡∂ 3) ×ˢ univ) p := fun l => (col l).contDiff.comp_contDiffWithinAt hw
    have hFd : ContDiffWithinAt ℝ ∞ (F k i x) (range (𝓡∂ 3) ×ˢ univ) p :=
      hext.contDiffWithinAt.add ((ContinuousLinearMap.single ℝ
        (fun _ : t × Fin (m + 1) => Fin (m + 1) → ℂ) (k, i.castSucc)).contDiff.comp_contDiffWithinAt
          ((((hpull ψ.contMDiff.contMDiffAt).mul (hpull (φ k).contMDiff.contMDiffAt)).inv
            hp.2.2).smul ((ContDiffWithinAt.sum fun l _ =>
              (((contDiff_apply ℝ ℂ l).comp (contDiff_snd.comp contDiff_snd)).contDiffWithinAt).smul
                (hc _)).sub (hc _))))
    obtain ⟨K, s, hs, hKs⟩ := (hFd.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
      ((𝓡∂ 3).convex_range.prod convex_univ)
    exact ⟨K, s, nhdsWithin_mono _ (show D k i x ⊆ range (𝓡∂ 3) ×ˢ univ from fun q hq =>
      ⟨extChartAt_target_subset_range x hq.1, mem_univ _⟩) hs, hKs⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (extChartAt (𝓡∂ 3) x).source) (fun x => isOpen_extChartAt_source x)
    fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  set bad : Set (t × Fin (m + 1) → Fin (m + 1) → ℂ) :=
    ⋃ p : t × Fin m, ⋃ x ∈ J, F p.1 p.2 x '' D p.1 p.2 x with hbad
  have hdim : dimH bad <
      (Module.finrank ℝ (t × Fin (m + 1) → Fin (m + 1) → ℂ) : ENNReal) := by
    have : Nonempty t := by
      obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 (ht (mem_univ x₁))
      exact ⟨⟨k, hk⟩⟩
    have hpos : 0 < Fintype.card (t × Fin (m + 1)) := Fintype.card_pos
    have htot : Module.finrank ℝ (t × Fin (m + 1) → Fin (m + 1) → ℂ) =
        Fintype.card (t × Fin (m + 1)) * ((m + 1) * 2) := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    rw [htot]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [show bad = ∅ by simp [hbad], dimH_empty]
      exact_mod_cast Nat.mul_pos hpos (by norm_num)
    have hle : ∀ k i x, dimH (F k i x '' D k i x) ≤
        ((3 + ((Fintype.card (t × Fin (m + 1)) - 1) * ((m + 1) * 2) + (m - 1) * 2) : ℕ) :
          ENNReal) := fun k i x => by
      refine (dimH_image_le_of_locally_lipschitzOn (hFlip k i x)).trans
        ((dimH_mono (subset_univ _)).trans (le_of_eq ?_))
      rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_prod,
        finrank_euclideanSpace_fin]
      simp [Complex.finrank_real_complex, Module.finrank_pi_fintype, Fintype.card_subtype_compl]
    refine lt_of_le_of_lt (b := ((3 + ((Fintype.card (t × Fin (m + 1)) - 1) * ((m + 1) * 2) +
      (m - 1) * 2) : ℕ) : ENNReal)) ?_ (Nat.cast_lt.2 ?_)
    · rw [hbad, dimH_iUnion]
      refine iSup_le fun p => ?_
      exact (dimH_bUnion (Finset.countable_toSet J) _).trans_le (iSup₂_le fun x _ => hle _ _ x)
    · obtain ⟨c, hc⟩ : ∃ c, Fintype.card (t × Fin (m + 1)) = c + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      simp only [hc, add_tsub_cancel_right, add_mul, one_mul]
      omega
  obtain ⟨a, ha⟩ : ∃ a, a ∉ bad := (dense_compl_of_dimH_lt_finrank hdim).nonempty
  refine ⟨vec a, fun y => ?_, fun y hy => ?_, fun W w hW hw x hx => hvec a hW hw x hx⟩
  · by_contra hdep
    have hψy : ψ y ≠ 0 := fun h0 => by
      have h1 : vec a y = Φ y := by simp [vec, h0]
      rw [h1] at hdep
      have h2 := hψ1
        (show y ∈ {y | ¬ LinearIndependent ℂ (fun (l : Fin m) r => Φ y r l.castSucc)} from hdep)
      rw [h0] at h2
      exact zero_ne_one h2
    obtain ⟨k, hk⟩ := φ.exists_pos_of_mem (mem_univ y)
    obtain ⟨x, hxJ, hyx⟩ := mem_iUnion₂.1 (hJ (mem_univ y))
    obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.1
      (fun h => hdep ((linearIndependent_mul_iff (u k y) (vec a y)).1 h))
    refine ha (mem_iUnion.2 ⟨(k, i), mem_iUnion₂.2 ⟨x, hxJ,
      ⟨(extChartAt (𝓡∂ 3) x y, fun q => a q.1, fun l => -(g l.1 / g i)), ?_, ?_⟩⟩⟩)
    · show _ ∧ _ ∧ _
      simp only [(extChartAt (𝓡∂ 3) x).left_inv hyx]
      exact ⟨(extChartAt (𝓡∂ 3) x).map_source hyx, hφ k (subset_tsupport _ hk.ne'),
        mul_ne_zero hψy hk.ne'⟩
    simp only [F, (extChartAt (𝓡∂ 3) x).left_inv hyx]
    set a' := ext (k, i.castSucc) fun q => a q.1 with ha'
    have hoff : ∀ q, q ≠ (k, i.castSucc) → a' q = a q := fun q hq => by simp [ha', ext, hq]
    have hon : a' (k, i.castSucc) = 0 := by simp [ha', ext]
    have hcol : ∀ l : Fin (m + 1), col l ((u k y).1 * vec a y) = col l ((u k y).1 * vec a' y) +
        (ψ y * φ k y) • (if l = i.castSucc then a (k, i.castSucc) else 0) := by
      intro l
      have hsum : ∑ j, φ j y • (((u j y)⁻¹).1 * A j a) = ∑ j, φ j y • (((u j y)⁻¹).1 * A j a') +
          φ k y • (((u k y)⁻¹).1 * (A k a - A k a')) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
          ← Finset.sum_erase_add (f := fun j => φ j y • (((u j y)⁻¹).1 * A j a')) _
            (Finset.mem_univ k), add_assoc, ← smul_add, ← mul_add, add_sub_cancel]
        refine congrArg (· + _) (Finset.sum_congr rfl fun j hj => ?_)
        congr 2
        ext r l'
        show a (j, l') r = a' (j, l') r
        rw [hoff _ fun e => Finset.ne_of_mem_erase hj (congrArg Prod.fst e)]
      have hd : (u k y).1 * vec a y =
          (u k y).1 * vec a' y + (ψ y * φ k y) • (A k a - A k a') := by
        simp only [vec, hsum, smul_add, mul_add, add_assoc, mul_smul_comm, ← mul_assoc,
          ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, one_mul,
          mul_smul]
      rw [hd, map_add, map_smul]
      congr 2
      funext r
      show a (k, l) r - a' (k, l) r = _
      split_ifs with hl
      · subst hl
        simp [hon]
      · rw [hoff _ (fun e => hl (congrArg Prod.snd e)), sub_self, Pi.zero_apply]
    -- the dependence
    have hrel : ∑ l : {l : Fin m // l ≠ i},
        (-(g l.1 / g i)) • col l.1.castSucc ((u k y).1 * vec a' y) =
          col i.castSucc ((u k y).1 * vec a y) := by
      have h1 : ∀ l : {l : Fin m // l ≠ i}, col l.1.castSucc ((u k y).1 * vec a' y) =
          col l.1.castSucc ((u k y).1 * vec a y) := fun l => by
        rw [hcol, if_neg fun e => l.2 (Fin.castSucc_injective m e), smul_zero, add_zero]
      simp only [h1]
      have h2 : ∑ l, g l • col l.castSucc ((u k y).1 * vec a y) = 0 := hg
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        show ∑ l ∈ Finset.univ.erase i, g l • col l.castSucc ((u k y).1 * vec a y) =
            ∑ l : {l : Fin m // l ≠ i}, g l • col l.1.castSucc ((u k y).1 * vec a y) from
          Finset.sum_subtype (Finset.univ.erase i) (fun l => by simp)
            (fun l => g l • col l.castSucc ((u k y).1 * vec a y))] at h2
      rw [← sub_eq_zero]
      have h3 := congrArg (fun w => (-(g i)⁻¹) • w) h2
      simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero, neg_mul, inv_mul_cancel₀ hgi,
        neg_smul, one_smul, ← sub_eq_add_neg] at h3
      simpa [div_eq_inv_mul] using h3
    funext q
    by_cases hq : q = (k, i.castSucc)
    · subst hq
      simp only [Pi.add_apply, ContinuousLinearMap.single_apply, Pi.single_eq_same, hon, zero_add]
      rw [hrel, hcol, if_pos rfl, add_sub_cancel_left, inv_smul_smul₀ (mul_ne_zero hψy hk.ne')]
    · simp [hoff q hq, Pi.single_eq_of_ne hq]
  · simp [vec, hψ0 hy]

/-- **The last column.** A field of matrices with independent first columns, smooth in every
potential, has its last column changed to one of determinant one. -/
theorem exists_flag_completion {Ψ : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hΨi : ∀ x, LinearIndependent ℂ (fun (l : Fin m) r => Ψ x r l.castSucc))
    (hΨ : ∀ (U : Set M) (u : M → SpecialLinearGroup (Fin (m + 1)) ℂ), IsOpen U →
      σ.IsPotentialOn U u → ∀ x ∈ U, ContMDiffAt (𝓡∂ 3)
        𝓘(ℝ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∞ (fun y => (u y).1 * Ψ y) x) :
    ∃ K : M → SpecialLinearGroup (Fin (m + 1)) ℂ,
      (∀ x (l : Fin m) r, (K x).1 r l.castSucc = Ψ x r l.castSucc) ∧
      ∀ (U : Set M) (u : M → SpecialLinearGroup (Fin (m + 1)) ℂ), IsOpen U →
        σ.IsPotentialOn U u → ∀ x ∈ U, ContMDiffAt (𝓡∂ 3)
          𝓘(ℝ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∞ (fun y => (u y * K y).1) x := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  choose U u hUo hxU hu using fun x : M => σ.exists_isPotentialOn_nhds
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M) x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) (M := M) isClosed_univ
    (fun k : t => U k) (fun k => hUo k) fun x _ => by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion.2 ⟨⟨k, hk⟩, hxk⟩
  -- the form `w ↦ det (X with last column w)` and a solution of the equation
  let ℓ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Fin (m + 1) → ℂ := fun X r =>
    (X.updateCol (Fin.last m) (Pi.single r 1)).det
  let q : (Fin (m + 1) → ℂ) → ℝ := fun w => ∑ r, Complex.normSq (w r)
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun X =>
    Matrix.of fun r l => if l = Fin.last m then (q (ℓ X))⁻¹ • starRingEnd ℂ (ℓ X r) else X r l
  have hlin : ∀ X (w : Fin (m + 1) → ℂ),
      (X.updateCol (Fin.last m) w).det = ∑ r, w r * ℓ X r := by
    intro X w
    rw [← Matrix.cramer_apply]
    conv_lhs => rw [pi_eq_sum_univ' w]
    rw [map_sum, Finset.sum_apply]
    simp [ℓ, Matrix.cramer_apply, Matrix.det_updateCol_smul]
  have hq : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      LinearIndependent ℂ (fun (l : Fin m) r => X r l.castSucc) → q (ℓ X) ≠ 0 := by
    intro X hX h0
    have hz : ∀ r, ℓ X r = 0 := fun r => Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => Complex.normSq_nonneg _).1 h0 r
        (Finset.mem_univ r))
    have hne : Submodule.span ℂ (range fun (l : Fin m) r => X r l.castSucc) ≠ ⊤ := fun h => by
      have := congrArg (fun S : Submodule ℂ (Fin (m + 1) → ℂ) => Module.finrank ℂ S) h
      simp [finrank_span_eq_card hX] at this
    obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℂ (range fun (l : Fin m) r => X r l.castSucc) := by
      by_contra h
      exact hne (Submodule.eq_top_iff'.2 fun w => not_not.1 fun hw => h ⟨w, hw⟩)
    have hli := hX.finSnoc hw
    have hd : (X.updateCol (Fin.last m) w).det ≠ 0 := by
      refine (Matrix.isUnit_iff_isUnit_det _).1
        (Matrix.linearIndependent_cols_iff_isUnit.1 ?_) |>.ne_zero
      have he : (X.updateCol (Fin.last m) w).col =
          Fin.snoc (fun (l : Fin m) r => X r l.castSucc) w := by
        funext l r
        refine Fin.lastCases ?_ (fun l => ?_) l
        · simp [Matrix.col, Matrix.updateCol_self]
        · simp [Matrix.col]
      rw [he]
      exact hli
    exact hd (by rw [hlin]; simp [hz])
  have hS : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      LinearIndependent ℂ (fun (l : Fin m) r => X r l.castSucc) →
        ContDiffAt ℝ ∞ S X ∧ (S X).det = 1 := by
    intro X hX
    have he : ∀ r l, ContDiff ℝ ∞ fun Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => Y r l :=
      fun r l => (Matrix.entryLinearMap ℝ ℂ r l).toContinuousLinearMap.contDiff
    have hℓ : ∀ r, ContDiff ℝ ∞ fun Y => ℓ Y r := fun r => by
      simp only [ℓ, Matrix.det_apply']
      refine ContDiff.sum fun s _ => contDiff_const.mul (contDiff_prod fun l _ => ?_)
      simp only [Matrix.updateCol_apply]
      split_ifs
      · exact contDiff_const
      · exact he _ _
    have hn : ∀ r, ContDiff ℝ ∞ fun Y => Complex.normSq (ℓ Y r) := fun r =>
      ((Complex.reCLM.contDiff.comp (hℓ r)).mul (Complex.reCLM.contDiff.comp (hℓ r))).add
        ((Complex.imCLM.contDiff.comp (hℓ r)).mul (Complex.imCLM.contDiff.comp (hℓ r)))
    let O : (Fin (m + 1) → Fin (m + 1) → ℂ) →L[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a => Matrix.of a
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    refine ⟨O.contDiff.contDiffAt.comp X (contDiffAt_pi.2 fun r => contDiffAt_pi.2 fun l => ?_), ?_⟩
    · show ContDiffAt ℝ ∞ (fun Y => if l = Fin.last m then (q (ℓ Y))⁻¹ • starRingEnd ℂ (ℓ Y r)
        else Y r l) X
      by_cases hl : l = Fin.last m
      · simp only [if_pos hl]
        exact ((ContDiff.sum fun r _ => hn r).contDiffAt.inv (hq X hX)).smul
          (Complex.conjCLE.contDiff.comp (hℓ r)).contDiffAt
      · simp only [if_neg hl]
        exact (he r l).contDiffAt
    · have heq : S X =
          X.updateCol (Fin.last m) fun r => (q (ℓ X))⁻¹ • starRingEnd ℂ (ℓ X r) := by
        ext r l
        simp [S, Matrix.updateCol_apply]
      rw [heq, hlin]
      have hqc : ((q (ℓ X) : ℝ) : ℂ) = ∑ r, starRingEnd ℂ (ℓ X r) * ℓ X r := by
        simp [q, ← Complex.normSq_eq_conj_mul_self]
      simp only [Complex.real_smul, mul_assoc, ← Finset.mul_sum, ← hqc, Complex.ofReal_inv]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hq X hX))
  have hSc : ∀ X (l : Fin m) r, S X r l.castSucc = X r l.castSucc := fun X l r => by
    simp [S, (Fin.castSucc_lt_last l).ne]
  let K : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun y =>
    ∑ k, φ k y • (((u k y)⁻¹).1 * S ((u k y).1 * Ψ y))
  have hterm : ∀ (k : t) y (l : Fin m) r,
      (((u k y)⁻¹).1 * S ((u k y).1 * Ψ y)) r l.castSucc = Ψ y r l.castSucc := by
    intro k y l r
    have h : (((u k y)⁻¹).1 * S ((u k y).1 * Ψ y)) r l.castSucc =
        (((u k y)⁻¹).1 * ((u k y).1 * Ψ y)) r l.castSucc := by
      simp [Matrix.mul_apply, hSc]
    rw [h, ← mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      one_mul]
  have hsum : ∀ y, ∑ k, φ k y = 1 := fun y => by
    simpa [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ y)
  have hKc : ∀ y (l : Fin m) r, K y r l.castSucc = Ψ y r l.castSucc := fun y l r => by
    simp only [K, Matrix.sum_apply, Matrix.smul_apply, hterm, ← Finset.sum_smul, hsum, one_smul]
  have hdet : ∀ y, (K y).det = 1 := by
    intro y
    have hk : ∀ k : t, ((Ψ y).updateCol (Fin.last m) fun r =>
        (((u k y)⁻¹).1 * S ((u k y).1 * Ψ y)) r (Fin.last m)).det = 1 := by
      intro k
      have he : ((Ψ y).updateCol (Fin.last m) fun r =>
          (((u k y)⁻¹).1 * S ((u k y).1 * Ψ y)) r (Fin.last m)) =
            ((u k y)⁻¹).1 * S ((u k y).1 * Ψ y) := by
        ext r l
        refine Fin.lastCases ?_ (fun l => ?_) l
        · simp
        · rw [Matrix.updateCol_ne (Fin.castSucc_lt_last l).ne, hterm]
      rw [he, Matrix.det_mul, (hS _ ((linearIndependent_mul_iff _ _).2 (hΨi y))).2, mul_one]
      exact ((u k y)⁻¹).2
    have he : K y = (Ψ y).updateCol (Fin.last m) (∑ k, φ k y • fun r =>
        (((u k y)⁻¹).1 * S ((u k y).1 * Ψ y)) r (Fin.last m)) := by
      ext r l
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp [K, Matrix.sum_apply]
      · rw [Matrix.updateCol_ne (Fin.castSucc_lt_last l).ne, hKc]
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) (hsum y)
    simp only [Complex.ofReal_sum, Complex.ofReal_one] at h1
    refine (congrArg Matrix.det he).trans ((hlin _ _).trans (Eq.trans ?_ h1))
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.real_smul, mul_assoc, ← Finset.mul_sum, ← hlin, hk, mul_one]
  refine ⟨fun y => ⟨K y, hdet y⟩, fun y l r => hKc y l r, fun W w hW hw x hx => ?_⟩
  show ContMDiffAt _ _ _ (fun y => (w y).1 * K y) x
  simp only [K, Finset.mul_sum]
  exact ContMDiffAt.sum fun k _ => contMDiffAt_potential_mul_smul hW (hUo k) hw (hu k)
    (φ k).contMDiff (hφ k) (F := fun y => S ((u k y).1 * Ψ y))
    (fun y hy => ((hS _ ((linearIndependent_mul_iff _ _).2 (hΨi y))).1).comp_contMDiffAt
      (f := fun z => (u k z).1 * Ψ z) (hΨ _ _ (hUo k) (hu k) y hy)) hx

/-- **The frame.** Cosets parallel along the boundary are the cosets there of a frame of
determinant one that is smooth in every potential. -/
theorem exists_flag_frame {f : M → SpecialLinearGroup (Fin n) ℂ}
    (hf : ∀ (a b : M) (γ : Path a b), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
      (f a)⁻¹ * τ.toFun γ * f b ∈ Ptolemy.unipotentSubgroup n) :
    ∃ k : M → SpecialLinearGroup (Fin n) ℂ,
      (∀ x ∈ (𝓡∂ 3).boundary M, (f x)⁻¹ * k x ∈ Ptolemy.unipotentSubgroup n) ∧
      ∀ (U : Set M) (u : M → SpecialLinearGroup (Fin n) ℂ), IsOpen U → τ.IsPotentialOn U u →
        ∀ x ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
          (fun y => (u y * k y).1) x := by
  obtain ⟨Φ, hΦb, hΦ⟩ := exists_flag_extension τ hf
  cases n with
  | zero =>
    refine ⟨fun _ => 1, fun x _ => mem_unipotentSubgroup_iff_entries.2 fun i => i.elim0,
      fun U u _ _ x _ => ?_⟩
    exact (contMDiffAt_const (c := (0 : Matrix (Fin 0) (Fin 0) ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => Subsingleton.elim _ _)
  | succ m =>
    have hind : ∀ x ∈ (𝓡∂ 3).boundary M,
        LinearIndependent ℂ (fun (l : Fin m) r => Φ x r l.castSucc) := by
      intro x hx
      obtain ⟨g, -, hg⟩ := hΦb x hx
      have hu : IsUnit (Φ x) := by
        rw [hg]
        exact (Matrix.isUnit_iff_isUnit_det _).2 (by simp)
      exact (Matrix.linearIndependent_cols_iff_isUnit.2 hu).comp _ (Fin.castSucc_injective m)
    obtain ⟨Ψ, hΨi, hΨb, hΨ⟩ := exists_flag_independent hind hΦ
    obtain ⟨k, hkc, hk⟩ := exists_flag_completion hΨi hΨ
    refine ⟨k, fun x hx => ?_, hk⟩
    obtain ⟨g, hg, hgx⟩ := hΦb x hx
    rw [mem_unipotentSubgroup_iff_entries] at hg ⊢
    set h := (f x)⁻¹ * k x with hh
    have hcol : ∀ i (l : Fin m), h.1 i l.castSucc = g.1 i l.castSucc := by
      intro i l
      have h1 : g.1 = ((f x)⁻¹).1 * Φ x := by
        rw [hgx, ← SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
      rw [h1, hh, SpecialLinearGroup.coe_mul]
      simp [Matrix.mul_apply, hkc, hΨb hx]
    have htri : ∀ i j : Fin (m + 1), j < i → h.1 i j = 0 := by
      intro i j hji
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hji)
      rw [hcol, hg i _ hji.le, if_neg hji.ne']
    intro i j hji
    rcases hji.lt_or_eq with hlt | rfl
    · rw [htri i j hlt, if_neg hlt.ne']
    rw [if_pos rfl]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · have hd := h.2
      rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc] at hd
      simpa only [hcol, hg _ _ le_rfl, if_pos, Finset.prod_const_one, one_mul] using hd
    · rw [hcol, hg _ _ le_rfl, if_pos rfl]

end Gauge

end
