/-
Riemannian metrics with the cone angle `π` along a surface.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Oriented
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.PullInner
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Orthonormal

/-!
# Metrics with the cone angle `π`

A manifold with a surface of cone angle `π` has Riemannian metrics as an orbifold.  On the branched
double covers such a metric is a sum of the inner products of the derivatives of local coordinates
of the manifold and of the square roots of the local equations of the surface.

## Main results

* `FurtherProofs.Orbifold.ConeManifold.exists_isOrthonormal`: metrics as inner products on the
  branched double covers.
* `FurtherProofs.Orbifold.ConeManifold.exists_isPositiveOver`: metrics exist.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold
open FurtherProofs.InstantonKnot.MetricFrame (derivMatrix_comp derivMatrix_congr
  mfderiv_frame_eq_sum)

noncomputable section

namespace FurtherProofs.Orbifold.ConeManifold

open OrbifoldSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M} {n : ℕ}

/-- The projection to the manifold. -/
private def toManifold (D : ConeStructure J M) : Cover 𝓘(ℝ, F) (ConeManifold D) → M :=
  (proj : _ → ConeManifold D)

/-- The domain of an equation and a chart. -/
private def domain (D : ConeStructure J M) (q : D.Index × M) : Set M :=
  D.source q.1 ∩ (chartAt K q.2).source

variable {q : D.Index × M} {y : Cover 𝓘(ℝ, F) (ConeManifold D)}

omit [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
private theorem isOpen_domain (q : D.Index × M) : IsOpen (domain D q) :=
  (D.isEquationSystem.isOpen q.1).inter (chartAt K q.2).open_source

private theorem exists_isRootAt (hy : toManifold D y ∈ domain D q) :
    ∃ w, IsRootAt 𝓘(ℝ, F) J (toManifold D) (D.equation q.1) w y := by
  obtain ⟨k, w, hk, hw⟩ := isCoverAt y
  exact hw.exists_of_isConformalAt (D.isEquationSystem.isConformalAt hy.1 hk)

open Classical in
/-- A root of an equation near a point. -/
private def root (q : D.Index × M) (y : Cover 𝓘(ℝ, F) (ConeManifold D)) :
    Cover 𝓘(ℝ, F) (ConeManifold D) → ℂ :=
  if h : ∃ w, IsRootAt 𝓘(ℝ, F) J (toManifold D) (D.equation q.1) w y then h.choose else 0

private theorem isRootAt_root (hy : toManifold D y ∈ domain D q) :
    IsRootAt 𝓘(ℝ, F) J (toManifold D) (D.equation q.1) (root q y) y := by
  rw [root, dif_pos (exists_isRootAt hy)]
  exact (exists_isRootAt hy).choose_spec

/-- The coordinates in a chart of the manifold. -/
private def coordinates (q : D.Index × M) (y : Cover 𝓘(ℝ, F) (ConeManifold D)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
  toEuclidean (extChartAt J q.2 (toManifold D y))

private theorem contMDiffAt_coordinates (hy : toManifold D y ∈ domain D q) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) ∞ (coordinates q) y :=
  toEuclidean.contDiff.contMDiff.contMDiffAt.comp y
    ((contMDiffAt_extChartAt' hy.2).comp y (contMDiff_proj y))

/-- The inner product in the local coordinates. -/
private def localForm (q : D.Index × M) (y : Cover 𝓘(ℝ, F) (ConeManifold D)) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, F) y) :=
  pullInner 𝓘(ℝ, F) (root q y) y + pullInner 𝓘(ℝ, F) (coordinates q) y

private theorem localForm_nonneg (v : TangentSpace 𝓘(ℝ, F) y) : 0 ≤ localForm q y v v := by
  show 0 ≤ pullInner 𝓘(ℝ, F) (root q y) y v v + pullInner 𝓘(ℝ, F) (coordinates q) y v v
  rw [pullInner_self, pullInner_self]
  positivity

private theorem localForm_pos (hy : toManifold D y ∈ domain D q) {v : TangentSpace 𝓘(ℝ, F) y}
    (hv : v ≠ 0) : 0 < localForm q y v v := by
  refine (localForm_nonneg v).lt_of_ne' fun h => hv ?_
  have h1 : ‖mvfderiv 𝓘(ℝ, F) (root q y) y v‖ ^ 2 +
      ‖mvfderiv 𝓘(ℝ, F) (coordinates q) y v‖ ^ 2 = 0 :=
    (congrArg₂ (· + ·) (pullInner_self v) (pullInner_self v)).symm.trans h
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero] at h1
  refine (isRootAt_root hy).eq_zero v ?_ h1.1
  have h2 : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J q.2) (toManifold D y) :=
    (contMDiffAt_extChartAt' (n := ∞) hy.2).mdifferentiableAt (by simp)
  have h3 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ F)))
      (coordinates q) y _ := toEuclidean.hasFDerivAt.hasMFDerivAt.comp y
    (h2.hasMFDerivAt.comp y ((contMDiff_proj y).mdifferentiableAt (by simp)).hasMFDerivAt)
  have h4 := (congrArg (fun L : TangentSpace 𝓘(ℝ, F) y →L[ℝ] _ => L v) h3.mfderiv).symm.trans h1.2
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (isInvertible_mfderiv_extChartAt (by rw [extChartAt_source]; exact hy.2)).injective
    (((toEuclidean (E := F)).injective (h4.trans (map_zero (toEuclidean (E := F))).symm)).trans
      (map_zero _).symm)

private theorem contMDiffAt_localForm {ι : Type*}
    {X : ι → (y : Cover 𝓘(ℝ, F) (ConeManifold D)) → TangentSpace 𝓘(ℝ, F) y}
    (hX : ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞
      (fun y => (⟨y, X i y⟩ : TangentBundle 𝓘(ℝ, F) (Cover 𝓘(ℝ, F) (ConeManifold D)))) y)
    (hy : toManifold D y ∈ domain D q) (i j : ι) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun z => localForm q z (X i z) (X j z)) y := by
  have h1 := isRootAt_root hy
  refine ((contMDiffAt_pullInner hX h1.eventually_contMDiffAt.self_of_nhds i j).add
    (contMDiffAt_pullInner hX (contMDiffAt_coordinates hy) i j)).congr_of_eventuallyEq ?_
  filter_upwards [h1.eventually_contMDiffAt, h1.eventually_sq.eventually_nhds,
    (contMDiff_proj y).continuousAt.eventually_mem ((isOpen_domain q).mem_nhds hy)] with z h2 h3 h4
  have h5 := isRootAt_root h4
  refine congrArg (fun b : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, F) z) =>
    b (X i z) (X j z) + pullInner 𝓘(ℝ, F) (coordinates q) z (X i z) (X j z)) ?_
  refine pullInner_eq_of_sq (h5.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp))
    (h2.mdifferentiableAt (by simp)) ?_
  filter_upwards [h5.eventually_sq, h3] with u h6 h7 using h6.trans h7.symm

/-- The moves keep the inner product. -/
private theorem localForm_move {m : Move 𝓘(ℝ, F) (ConeManifold D)} (hm : y ∈ (move m).source)
    (hy : toManifold D y ∈ domain D q) (u v : TangentSpace 𝓘(ℝ, F) y) :
    localForm q (move m y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) y u)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) y v) = localForm q y u v := by
  have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (move m) y :=
    (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)
  have hp : ∀ᶠ z in 𝓝 y, toManifold D (move m z) = toManifold D z :=
    ((move m).open_source.eventually_mem hm).mono fun z hz => proj_move m hz
  have hy' : toManifold D (move m y) ∈ domain D q := hp.self_of_nhds.symm ▸ hy
  have hd := h1.mdifferentiableAt (by simp)
  have h2 := isRootAt_root hy
  have h3 := isRootAt_root hy'
  have h4 := h3.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)
  have h5 : pullInner 𝓘(ℝ, F) (root q (move m y) ∘ move m) y = pullInner 𝓘(ℝ, F) (root q y) y := by
    refine pullInner_eq_of_sq (h4.comp y hd)
      (h2.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) ?_
    filter_upwards [h1.continuousAt.eventually h3.eventually_sq, h2.eventually_sq, hp]
      with z h6 h7 h8
    exact h6.trans ((congrArg (D.equation q.1) h8).trans h7.symm)
  have h6 : pullInner 𝓘(ℝ, F) (coordinates q ∘ move m) y = pullInner 𝓘(ℝ, F) (coordinates q) y :=
    pullInner_congr (hp.mono fun z hz => congrArg (toEuclidean ∘ extChartAt J q.2) hz)
  refine Eq.trans ?_ (congrArg₂ (fun b c : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, F) y) =>
    b u v + c u v) h5 h6)
  exact (congrArg₂ (· + ·) (pullInner_comp h4 hd u v)
    (pullInner_comp ((contMDiffAt_coordinates hy').mdifferentiableAt (by simp)) hd u v)).symm

/-- The inner product on the manifold over the orbifold. -/
private def coverForm (ρ : SmoothPartitionOfUnity (D.Index × M) J M)
    (y : Cover 𝓘(ℝ, F) (ConeManifold D)) : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, F) y) :=
  ∑ q ∈ ρ.finsupport (toManifold D y), ρ q (toManifold D y) • localForm q y

variable {ρ : SmoothPartitionOfUnity (D.Index × M) J M}

private theorem coverForm_apply (u v : TangentSpace 𝓘(ℝ, F) y) :
    coverForm ρ y u v = ∑ᶠ q, ρ q (toManifold D y) * localForm q y u v := by
  refine Eq.trans ?_ (ρ.sum_finsupport_smul_eq_finsum (toManifold D y) fun q _ => localForm q y u v)
  simp [coverForm]

private theorem coverForm_pos (hρ : ρ.IsSubordinate (domain D)) {v : TangentSpace 𝓘(ℝ, F) y}
    (hv : v ≠ 0) : 0 < coverForm ρ y v v := by
  obtain ⟨q, hq⟩ := ρ.exists_pos_of_mem (mem_univ (toManifold D y))
  have h1 : coverForm ρ y v v = ∑ q ∈ ρ.finsupport (toManifold D y),
      ρ q (toManifold D y) * localForm q y v v := by simp [coverForm]
  rw [h1]
  exact Finset.sum_pos' (fun q _ => mul_nonneg (ρ.nonneg _ _) (localForm_nonneg v))
    ⟨q, (ρ.mem_finsupport _).2 hq.ne',
      mul_pos hq (localForm_pos (hρ q (subset_tsupport _ hq.ne')) hv)⟩

private theorem contMDiffAt_coverForm (hρ : ρ.IsSubordinate (domain D)) {ι : Type*}
    {X : ι → (y : Cover 𝓘(ℝ, F) (ConeManifold D)) → TangentSpace 𝓘(ℝ, F) y}
    (hX : ∀ i, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞
      (fun y => (⟨y, X i y⟩ : TangentBundle 𝓘(ℝ, F) (Cover 𝓘(ℝ, F) (ConeManifold D)))) y)
    (i j : ι) : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun z => coverForm ρ z (X i z) (X j z)) y := by
  simp only [coverForm_apply]
  have hp : ContMDiff 𝓘(ℝ, F) J ∞ (toManifold D) := contMDiff_proj
  refine contMDiffAt_finsum ((ρ.locallyFinite.preimage_continuous hp.continuous).subset
    fun q z hz => left_ne_zero_of_mul hz) fun q => ?_
  by_cases hy : toManifold D y ∈ domain D q
  · exact ((ρ q).contMDiff.comp hp y).mul (contMDiffAt_localForm hX hy i j)
  · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [hp.continuous.continuousAt.eventually_mem
      ((isClosed_tsupport (ρ q)).isOpen_compl.mem_nhds (fun h => hy (hρ q h)))] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

private theorem coverForm_move (hρ : ρ.IsSubordinate (domain D))
    {m : Move 𝓘(ℝ, F) (ConeManifold D)} (hm : y ∈ (move m).source) (u v : TangentSpace 𝓘(ℝ, F) y) :
    coverForm ρ (move m y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) y u)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) y v) = coverForm ρ y u v := by
  have hp : toManifold D (move m y) = toManifold D y := proj_move m hm
  rw [coverForm_apply, coverForm_apply, hp]
  refine finsum_congr fun q => ?_
  by_cases hy : toManifold D y ∈ domain D q
  · rw [localForm_move hm hy]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hρ q h), zero_mul, zero_mul]

/-- **Inner products which the moves keep** are a metric on the orbifold, here with the orientation
of the manifold. -/
theorem exists_isOrthonormal {S : InstantonKnot.MetricFrame J M n}
    {T : InstantonKnot.MetricFrame 𝓘(ℝ, F) (Cover 𝓘(ℝ, F) (ConeManifold D)) n}
    (hT : ∀ y ∈ (regular : Set (Cover 𝓘(ℝ, F) (ConeManifold D))),
      0 < (T.derivMatrix S (proj : _ → ConeManifold D) y).det)
    {g : (y : Cover 𝓘(ℝ, F) (ConeManifold D)) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, F) y)}
    (hsymm : ∀ y (u v : TangentSpace 𝓘(ℝ, F) y), g y u v = g y v u)
    (hpos : ∀ y (v : TangentSpace 𝓘(ℝ, F) y), v ≠ 0 → 0 < g y v v)
    (hs : ∀ k i j, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun y => g y (T.gauge k i y) (T.gauge k j y))
      (T.source k))
    (hg : ∀ (m : Move 𝓘(ℝ, F) (ConeManifold D)) {y}, y ∈ (move m).source →
      ∀ u v : TangentSpace 𝓘(ℝ, F) y, g (move m y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) y u)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (move m) y v) = g y u v) :
    ∃ T' : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n, T'.IsPositiveOver S ∧
      T'.cover.IsOrthonormal g := by
  have hp (y) : MDifferentiableAt 𝓘(ℝ, F) J (toManifold D) y :=
    (contMDiff_proj y).mdifferentiableAt (by simp)
  have hd (m : Move 𝓘(ℝ, F) (ConeManifold D)) {y} (hm : y ∈ (move m).source) (hy : y ∈ regular) :
      0 < (T.derivMatrix T (move m) y).det := by
    have h1 := derivMatrix_comp (T := S) (T' := T) (T'' := T) (hp (move m y))
      (((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)).mdifferentiableAt
        (by simp))
    have h2 : toManifold D ∘ move m =ᶠ[𝓝 y] toManifold D :=
      ((move m).open_source.eventually_mem hm).mono fun z hz => proj_move m hz
    have h3 := congrArg Matrix.det ((derivMatrix_congr h2).symm.trans h1)
    rw [Matrix.det_mul] at h3
    exact pos_of_mul_pos_left (h3 ▸ hT y hy) (hT _ ((move_mem_regular_iff m hm).2 hy)).le
  obtain ⟨T', hT', hT'g⟩ := exists_isPositive_cover hsymm hpos hs hg hd
  refine ⟨T', fun y hy => ?_, hT'g⟩
  obtain ⟨B, hB, h1⟩ := hT'.exists_matrix y (mem_univ y)
  have h2 : T'.cover.derivMatrix T id y = B := T.eq_of_sum_smul_frame_eq fun i =>
    (mfderiv_frame_eq_sum _ _ _ _ _).symm.trans (h1 i)
  have h3 := congrArg Matrix.det (derivMatrix_comp (T := S) (T' := T) (T'' := T'.cover) (f := id)
    (hp y) mdifferentiableAt_id)
  rw [Matrix.det_mul, h2] at h3
  exact h3 ▸ mul_pos hB (hT y hy)

/-- **Orbifold metrics exist.** -/
theorem exists_isPositiveOver (D : ConeStructure J M) (S : InstantonKnot.MetricFrame J M n) :
    ∃ T : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n, T.IsPositiveOver S := by
  obtain ⟨T, hT⟩ := exists_det_pos (D := D) S
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate J isClosed_univ (domain D)
    isOpen_domain fun x _ => by
      obtain ⟨k, hk⟩ := D.exists_mem_source x
      exact mem_iUnion.2 ⟨(k, x), hk, mem_chart_source K x⟩
  obtain ⟨T', hT', -⟩ := exists_isOrthonormal hT (g := coverForm ρ) (fun y u v => by
      rw [coverForm_apply, coverForm_apply]
      exact finsum_congr fun q => congrArg _ (congrArg₂ (· + ·) (pullInner_comm u v)
        (pullInner_comm u v)))
    (fun y v hv => coverForm_pos hρ hv) (fun k i j y hy => (contMDiffAt_coverForm hρ (fun i =>
      (T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hy i) i j).contMDiffWithinAt)
    fun m _ hm u v => coverForm_move hρ hm u v
  exact ⟨T', hT'⟩

end FurtherProofs.Orbifold.ConeManifold
