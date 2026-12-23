/-
Parallel sections of the adjoint bundle and open stars of a triangulation.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Gauge.CovariantZeroForm
import Canon.Gauge.ReidemeisterTorsion

/-!
# Parallel sections and open stars

Lemmas on the spaces `Gauge.IsReidemeisterTorsion.parallelSections` of parallel sections of the
adjoint bundle (restriction, the sections of the trivial connection, which are locally constant)
and on the open stars `Gauge.IsReidemeisterTorsion.openStarB` of the faces of a triangulation
(they are open, connected and cover the space).
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

namespace IsReidemeisterTorsion

section ParallelSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A parallel section over `U` vanishes outside `U`. -/
theorem parallelSections_apply_of_notMem (A : Connection I M G) {U : Set M}
    {s : M → 𝔸} (hs : s ∈ parallelSections A U) {x : M} (hx : x ∉ U) : s x = 0 :=
  (hs x).1 hx

/-- The restriction of a parallel section to a smaller open set, extended by zero, is a parallel
section over the smaller set. -/
theorem indicator_mem_parallelSections (A : Connection I M G) {U V : Set M}
    (hU : IsOpen U) (hUV : U ⊆ V) {s : M → 𝔸} (hs : s ∈ parallelSections A V) :
    U.indicator s ∈ parallelSections A U := by
  intro x
  refine ⟨fun hx => Set.indicator_of_notMem hx s, fun hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (hs x).2 (hUV hx)
  have hev : U.indicator s =ᶠ[nhds x] s := by
    filter_upwards [hU.mem_nhds hx] with y hy using Set.indicator_of_mem hy s
  have hxs : U.indicator s x = s x := Set.indicator_of_mem hx s
  refine ⟨by rw [hxs]; exact h1, h2.congr_of_eventuallyEq hev, fun v => ?_⟩
  have hmf := hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, 𝔸))
  rw [hxs]
  rw [← h3 v]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v) hmf

/-- For the trivial connection the constant functions with values in the Lie algebra are
parallel. -/
theorem const_mem_parallelSections_trivial {X : 𝔸}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    (fun _ : M => X) ∈ parallelSections (Connection.trivial I M G) Set.univ := by
  intro x
  refine ⟨fun hx => absurd (Set.mem_univ x) hx, fun _ => ⟨hX, mdifferentiableAt_const, fun v => ?_⟩⟩
  rw [mfderiv_const]
  have : (Connection.trivial I M G) x = 0 := rfl
  simp [this]

/-- The parallel sections over the whole manifold are the differentiable functions with values in
the Lie algebra that the covariant exterior derivative `d_A` sends to zero. -/
theorem mem_parallelSections_univ_iff (A : Connection I M G) (s : M → 𝔸)
    (hs : ∀ x, MDifferentiableAt I 𝓘(ℝ, 𝔸) s x)
    (hval : ∀ x, s x ∈ Submodule.span ℝ (lieAlgebra G)) :
    s ∈ parallelSections A Set.univ ↔
      A.covariantExtDeriv
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (s y)) =
        0 := by
  constructor
  · intro h
    funext x
    ext v
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv, A.covariantExtDeriv_constOfIsEmpty_apply s x (hs x), ((h x).2 (Set.mem_univ x)).2.2]
    simp
  · intro h x
    refine ⟨fun hx => absurd (Set.mem_univ x) hx, fun _ => ⟨hval x, hs x, fun v => ?_⟩⟩
    have h1 := A.covariantExtDeriv_constOfIsEmpty_apply s x (hs x) v
    rw [h] at h1
    have h2 : NormedSpace.fromTangentSpace (s x) (mfderiv I 𝓘(ℝ, 𝔸) s x v) =
        -(A x ![v] * s x - s x * A x ![v]) := by
      rw [eq_neg_iff_add_eq_zero]
      exact h1.symm
    rw [h2]
    abel

open scoped Topology in
/-- A parallel section of the trivial connection over an open set is locally constant there. -/
theorem eventually_eq_of_mem_parallelSections_trivial {U : Set M} (hU : IsOpen U) {s : M → 𝔸}
    (hs : s ∈ parallelSections (Connection.trivial I M G) U) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∀ᶠ y in 𝓝 x₀, s y = s x₀ := by
  have hmd : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ, 𝔸) s y := fun y hy => ((hs y).2 hy).2.1
  have hzero : ∀ y ∈ U, mfderiv I 𝓘(ℝ, 𝔸) s y = 0 := by
    intro y hy
    ext v
    have h := ((hs y).2 hy).2.2 v
    have hA : (Connection.trivial I M G) y = 0 := rfl
    simpa [hA] using h
  set φ := extChartAt I x₀ with hφ
  set f : E → 𝔸 := s ∘ φ.symm with hf
  set z₀ : E := φ x₀ with hz₀
  have hopen : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝[Set.range I] z₀ := by
    refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₀) ?_
    have hc : ContinuousWithinAt φ.symm (Set.range I) z₀ :=
      (continuousAt_extChartAt_symm x₀).continuousWithinAt
    refine hc.preimage_mem_nhdsWithin (hU.mem_nhds ?_)
    rw [hz₀, hφ, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
    exact hx₀
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball z₀ ε ∩ Set.range I ⊆ φ.target ∩ φ.symm ⁻¹' U :=
    Metric.mem_nhdsWithin_iff.mp hopen
  set S : Set E := Metric.ball z₀ ε ∩ Set.range I with hS
  have hSconv : Convex ℝ S := (convex_ball _ _).inter I.convex_range
  have hz₀S : z₀ ∈ S := ⟨Metric.mem_ball_self hε, Set.mem_range_self _⟩
  have hmdw : ∀ z ∈ S, MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) f (Set.range I) z := by
    intro z hz
    exact (hmd _ (hball hz).2).comp_mdifferentiableWithinAt z
      (mdifferentiableWithinAt_extChartAt_symm (hball hz).1)
  have hder : ∀ z ∈ S, fderivWithin ℝ f (Set.range I) z = 0 := by
    intro z hz
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (Set.range I) z :=
      (I.uniqueDiffOn z hz.2).uniqueMDiffWithinAt
    rw [← mfderivWithin_eq_fderivWithin, hf,
      mfderiv_comp_mfderivWithin z (hmd _ (hball hz).2)
        (mdifferentiableWithinAt_extChartAt_symm (hball hz).1) hu, hzero _ (hball hz).2]
    exact ContinuousLinearMap.zero_comp _
  have hdiff : DifferentiableOn ℝ f S := fun z hz =>
    (mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hmdw z hz)).mono Set.inter_subset_right
  have hder' : ∀ z ∈ S, fderivWithin ℝ f S z = 0 := by
    intro z hz
    have hu : UniqueDiffWithinAt ℝ S z := by
      rw [hS, Set.inter_comm]
      exact (I.uniqueDiffOn z hz.2).inter (Metric.isOpen_ball.mem_nhds hz.1)
    rw [fderivWithin_subset Set.inter_subset_right hu
      (mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hmdw z hz)), hder z hz]
  have hconst : ∀ z ∈ S, f z = f z₀ := fun z hz =>
    hSconv.is_const_of_fderivWithin_eq_zero hdiff hder' hz hz₀S
  have hUn : (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Metric.ball z₀ ε ∈ 𝓝 x₀ :=
    Filter.inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt' (mem_extChartAt_source x₀)).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)))
  filter_upwards [hUn] with y hy
  have hyS : φ y ∈ S := ⟨hy.2, Set.mem_range_self _⟩
  have h1 := hconst _ hyS
  simp only [hf, Function.comp_apply, hz₀] at h1
  rwa [hφ, (extChartAt I x₀).left_inv hy.1,
    (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] at h1

/-- A parallel section of the trivial connection over a connected open set is constant there. -/
theorem eq_of_mem_parallelSections_trivial {U : Set M} (hU : IsOpen U) (hc : IsPreconnected U)
    {s : M → 𝔸} (hs : s ∈ parallelSections (Connection.trivial I M G) U) {x y : M} (hx : x ∈ U)
    (hy : y ∈ U) : s x = s y := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hc
  have hloc : IsLocallyConstant fun p : U => s p := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have h := eventually_eq_of_mem_parallelSections_trivial hU hs p.2
    exact (continuous_subtype_val.tendsto p).eventually h
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end ParallelSections

section TriangulationB

variable {M : Type*} [TopologicalSpace M]

/-- The faces of a triangulation, as a finite set, are the faces of its complex. -/
theorem mem_faces {T : TriangulationB M} {s : Finset (Fin T.numVertices)} :
    s ∈ faces T ↔ s ∈ T.complex.faces := by
  simp [faces]

/-- Open stars are open. -/
theorem isOpen_openStar (T : TriangulationB M)
    (s : Finset (Fin T.numVertices)) : IsOpen (openStarB T s) := by
  unfold openStarB
  rw [Homeomorph.isOpen_image]
  have : {x : T.complex.stdRealization | ∀ v ∈ s, x.1 v ≠ 0} = ⋂ v ∈ s, {x | x.1 v ≠ 0} := by
    ext x; simp
  rw [this]
  exact isOpen_biInter_finset fun v _ =>
    isOpen_ne_fun ((continuous_apply v).comp continuous_subtype_val) continuous_const

/-- The open star of a larger set of vertices is smaller. -/
theorem openStar_anti (T : TriangulationB M)
    {s s' : Finset (Fin T.numVertices)} (h : s ⊆ s') : openStarB T s' ⊆ openStarB T s :=
  Set.image_mono fun _ hx v hv => hx v (h hv)

/-- Every point lies in the open star of some vertex. -/
theorem exists_mem_openStar_singleton (T : TriangulationB M) (x : M) :
    ∃ v, x ∈ openStarB T {v} := by
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  have hy : y.1 ∈ stdSimplex ℝ (Fin T.numVertices) := by
    obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := y.2
    obtain ⟨_, ⟨_, rfl⟩, hσ⟩ := hσ
    exact hσ.1
  have : ∃ v, y.1 v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have := hy.2
    simp [hcon] at this
  obtain ⟨v, hv⟩ := this
  exact ⟨v, y, by simpa using hv, rfl⟩

/-- The open star of a face is not empty: it contains the barycentre of the face. -/
theorem openStar_nonempty (T : TriangulationB M) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ faces T) : (openStarB T s).Nonempty := by
  have hsf : s ∈ T.complex.faces := mem_faces.1 hs
  have hne : s.Nonempty := (T.complex.isRelLowerSet_faces hsf).1
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  let y : Fin T.numVertices → ℝ := fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0
  have hy : y ∈ T.complex.stdRealization := by
    refine Set.mem_iUnion₂.2 ⟨s, hsf, ⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩
    · simp only [y]
      split_ifs
      · positivity
      · exact le_rfl
    · simp only [y, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcard
  refine ⟨T.toHomeomorph ⟨y, hy⟩, ⟨y, hy⟩, fun v hv => ?_, rfl⟩
  simp only [y, if_pos hv]
  exact inv_ne_zero hcard

/-- A triangulation of the empty space has no vertices. -/
theorem numVertices_eq_zero_of_isEmpty [IsEmpty M] (T : TriangulationB M) : T.numVertices = 0 := by
  by_contra h
  have v : Fin T.numVertices := ⟨0, Nat.pos_of_ne_zero h⟩
  refine isEmptyElim (T.toHomeomorph ⟨Pi.single v 1, ?_⟩)
  refine Set.mem_iUnion₂.2 ⟨{v}, T.singleton_mem v, single_mem_stdSimplex ℝ v, fun i hi => ?_⟩
  exact Pi.single_eq_of_ne (fun h => hi (by simp [h])) _

/-- The open star of a face is connected: it is star-shaped around the barycentre of the
face. -/
theorem isPreconnected_openStar (T : TriangulationB M) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ faces T) : IsPreconnected (openStarB T s) := by
  unfold openStarB
  rw [Homeomorph.isPreconnected_image, ← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have hsf : s ∈ T.complex.faces := mem_faces.1 hs
  have hne : s.Nonempty := (T.complex.isRelLowerSet_faces hsf).1
  have hcard : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hne.card_pos)
  let b : Fin T.numVertices → ℝ := fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0
  have hb0 : ∀ v, 0 ≤ b v := fun v => by
    simp only [b]
    split_ifs
    · exact hcard.le
    · exact le_rfl
  have hb1 : ∑ v, b v = 1 := by
    simp only [b]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne')
  have hstar : StarConvex ℝ b
      (Subtype.val '' {x : T.complex.stdRealization | ∀ v ∈ s, x.1 v ≠ 0}) := by
    rintro _ ⟨⟨x, hx⟩, hxs, rfl⟩ α β hα hβ hαβ
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
    have hst : s ⊆ t := fun v hv => by
      by_contra hvt
      exact hxs v hv (hxt.2 v hvt)
    have hmem : α • b + β • x ∈ T.complex.stdRealization := by
      refine Set.mem_iUnion₂.2 ⟨t, ht, ⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
      · exact add_nonneg (mul_nonneg hα (hb0 v)) (mul_nonneg hβ (hxt.1.1 v))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hb1, hxt.1.2, mul_one, hαβ]
      · have hvs : v ∉ s := fun h => hv (hst h)
        simp [b, hvs, hxt.2 v hv]
    refine ⟨⟨α • b + β • x, hmem⟩, fun v hv => ?_, rfl⟩
    have hxv : 0 < x v := lt_of_le_of_ne (hxt.1.1 v) (Ne.symm (hxs v hv))
    have hbv : 0 < b v := by simp only [b, if_pos hv]; exact hcard
    have : 0 < α * b v + β * x v := by
      rcases hα.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hbv) (mul_nonneg hβ hxv.le)
      · have hβ1 : β = 1 := by rw [← h, zero_add] at hαβ; exact hαβ
        rw [← h, hβ1]
        simpa using hxv
    exact this.ne'
  obtain ⟨x, hx⟩ := openStar_nonempty T hs
  obtain ⟨y, hy, -⟩ := hx
  have hbS : b ∈ Subtype.val '' {x : T.complex.stdRealization | ∀ v ∈ s, x.1 v ≠ 0} := by
    have h1 := hstar ⟨y, hy, rfl⟩ zero_le_one le_rfl (add_zero 1)
    simpa using h1
  exact (hstar.isPathConnected hbS).isConnected.isPreconnected

end TriangulationB

end IsReidemeisterTorsion

end Gauge
