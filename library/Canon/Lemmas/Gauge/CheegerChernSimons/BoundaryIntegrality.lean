/-
Integrality of the cubic integral of gauge transformations constant along the boundary.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Gauge.CheegerChernSimons.PeriodLattice
import Canon.Lemmas.Gauge.CheegerChernSimons.Reduction
import Canon.Lemmas.Geometry.Manifold.InteriorSmoothing
import Canon.Lemmas.FurtherNotions.ComplexVolume.FundamentalChain
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Integrality on manifolds with boundary

A map to `SL(n, ℂ)` constant along the boundary of a compact three-manifold takes finitely many
values there.  It is changed to one constant near the boundary by a factor close to the identity,
which splits into a lower and an upper triangular map and so has cubic integral zero.  The new map
sends a relative fundamental chain to a cycle, whose periods lie in `24π² ℤ`.

## Main results

* `Gauge.exists_lowerFactor_near_one`: triangular factors near the identity.
* `AlgebraicTopology.eq_zero_of_mem_singularChainsIn_finite`: a two-chain at finitely many points
  without boundary is zero.
* `Gauge.exists_int_cubicIntegral_of_isConstantAlongBoundary`: integrality.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator Real
open Set Filter Matrix Simplicial

set_option maxSynthPendingDepth 3

noncomputable section

namespace AlgebraicTopology

/-- A two-chain without boundary which is carried by finitely many points is zero. -/
theorem eq_zero_of_mem_singularChainsIn_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    {C : Set X} (hC : C.Finite) {c : singularChain X 2} (hc : c ∈ singularChainsIn X C 2)
    (h : singularChainBoundary X 2 c = 0) : c = 0 := by
  classical
  set S := TopCat.toSSet.obj (TopCat.of X)
  have hd : DiscreteTopology C := by
    have : Finite C := hC.to_subtype
    infer_instance
  have hconst : ∀ σ ∈ c.support, ∀ t t', SingularSimplex.toMap σ t = SingularSimplex.toMap σ t' :=
    fun σ hσ t t' => congrArg Subtype.val (PreconnectedSpace.constant inferInstance
      ((SingularSimplex.toMap σ).continuous.subtype_mk ((mem_singularChainsIn_iff c).1 hc σ hσ) :
        Continuous fun u => (⟨_, (mem_singularChainsIn_iff c).1 hc σ hσ u⟩ : C)) (x := t) (y := t'))
  have hδ : ∀ (σ : S _⦋2⦌) (i : Fin 3) (t : stdSimplex ℝ (Fin 2)),
      SingularSimplex.toMap (S.δ i σ) t =
        SingularSimplex.toMap σ (stdSimplex.map i.succAbove t) := fun σ i t => by
    conv_lhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap,
      SingularSimplex.toMap_ofMap]
    rfl
  have hface : ∀ σ ∈ c.support, ∀ i : Fin 3, S.δ i σ = S.δ 0 σ := fun σ hσ i => by
    rw [← SingularSimplex.ofMap_toMap (S.δ i σ), ← SingularSimplex.ofMap_toMap (S.δ 0 σ)]
    exact congrArg _ (ContinuousMap.ext fun t => by rw [hδ, hδ]; exact hconst σ hσ _ _)
  have hsum : singularChainBoundary X 2 c =
      c.sum fun σ a => Finsupp.single (S.δ 0 σ) a := by
    conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [singularChainBoundary_single_succ]
    refine (Finset.sum_congr rfl fun (i : Fin 3) _ =>
      congrArg (fun τ => ((-1 : ℤ) ^ ((i : Fin 3) : ℕ)) • Finsupp.single τ (c σ))
        (hface σ hσ i)).trans ?_
    rw [← Finset.sum_smul]
    simp [Fin.sum_univ_succ, S]
  refine Finsupp.ext fun σ => ?_
  by_contra hne
  have hσ : σ ∈ c.support := Finsupp.mem_support_iff.2 hne
  have hval := congrArg (fun d => d (S.δ 0 σ)) (hsum.symm.trans h)
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single_of_mem σ hσ fun τ hτ hτσ => ?_, Finsupp.single_eq_same] at hval
  · exact hne hval
  refine Finsupp.single_eq_of_ne fun he => hτσ ?_
  rw [← SingularSimplex.ofMap_toMap τ, ← SingularSimplex.ofMap_toMap σ]
  refine congrArg _ (ContinuousMap.ext fun t => ?_)
  obtain ⟨u⟩ : Nonempty (stdSimplex ℝ (Fin 2)) := inferInstance
  rw [hconst τ hτ t (stdSimplex.map (0 : Fin 3).succAbove u), ← hδ τ 0 u,
    hconst σ hσ t (stdSimplex.map (0 : Fin 3).succAbove u), ← hδ σ 0 u, he]

end AlgebraicTopology

namespace Gauge

/-- Near the identity a smooth lower triangular factor of determinant one makes a matrix upper
triangular. -/
theorem exists_lowerFactor_near_one (n : ℕ) :
    ∃ (O : Set (Matrix (Fin n) (Fin n) ℂ))
      (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ),
      IsOpen O ∧ 1 ∈ O ∧ ∀ Y ∈ O, ContDiffAt ℝ ∞ Φ Y ∧ (Φ Y).det = 1 ∧
        (Φ Y).BlockTriangular OrderDual.toDual ∧ (Φ Y * Y).BlockTriangular id := by
  induction n with
  | zero =>
    exact ⟨univ, fun _ => 1, isOpen_univ, mem_univ _, fun Y _ =>
      ⟨contDiffAt_const, det_isEmpty, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨O, Φ, hO, h1, hΦ⟩ := ih
    let Λ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      fun Y => firstColumnShear fun i => -(Y i.succ 0 / Y 0 0)
    let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → Matrix (Fin m) (Fin m) ℂ :=
      fun Y => (Λ Y * Y).submatrix Fin.succ Fin.succ
    have hV : IsOpen {Y | (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0 ≠ 0} :=
      isOpen_ne_fun (continuous_iff_continuousAt.2 fun Y => (contDiffAt_entry Y 0 0).continuousAt)
        continuous_const
    have hΛ : ∀ {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}, Y 0 0 ≠ 0 →
        ContDiffAt ℝ ∞ Λ Y := fun {Y} hY => contDiffAt_of_entries fun i j => by
      induction i using Fin.cases with
      | zero => exact contDiffAt_const
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          show ContDiffAt ℝ ∞
            (fun Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => -(Z i.succ 0 / Z 0 0)) Y
          simp only [div_eq_mul_inv]
          exact ((contDiffAt_entry Y i.succ 0).mul ((contDiffAt_entry Y 0 0).inv hY)).neg
        | succ j => exact contDiffAt_const
    have hS : ∀ {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}, Y 0 0 ≠ 0 →
        ContDiffAt ℝ ∞ S Y := fun {Y} hY => contDiffAt_of_entries fun i j =>
      (contDiffAt_entry (Λ Y * Y) i.succ j.succ).comp Y (f := fun Z => Λ Z * Z)
        ((hΛ hY).mul contDiffAt_id)
    refine ⟨{Y | Y 0 0 ≠ 0} ∩ S ⁻¹' O,
      fun Y => firstRowBlock (Pi.single 0 1) (Φ (S Y)) * Λ Y,
      ContinuousOn.isOpen_inter_preimage
        (fun Y hY => (hS hY).continuousAt.continuousWithinAt) hV hO, ⟨by simp, ?_⟩,
      fun Y ⟨hY, hYO⟩ => ?_⟩
    · show S 1 ∈ O
      convert h1
      ext i j
      simp [S, Λ, firstColumnShear, one_apply, Fin.succ_ne_zero]
    obtain ⟨hs, hd, hl, hu⟩ := hΦ (S Y) hYO
    have hblock : firstRowBlock ((Λ Y * Y) 0) (S Y) = Λ Y * Y :=
      firstRowBlock_eq_self fun i => by
        simp only [Λ, firstColumnShear_mul_succ]
        rw [neg_mul, div_mul_cancel₀ _ hY, neg_add_cancel]
    have hblk : ContDiffAt ℝ ∞
        (fun Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ =>
          firstRowBlock (Pi.single 0 (1 : ℂ)) (Φ (S Z))) Y :=
      contDiffAt_firstRowBlock (r := fun _ => Pi.single 0 (1 : ℂ)) (X := fun Z => Φ (S Z))
        (fun j => contDiffAt_const)
        fun i j => ((contDiffAt_entry (Φ (S Y)) i j).comp Y (f := fun Z => Φ (S Z))
          (hs.comp Y (hS hY)) :)
    refine ⟨hblk.mul (hΛ hY), ?_, ?_, ?_⟩
    · rw [det_mul, det_firstRowBlock, Pi.single_eq_same, one_mul, hd, det_firstColumnShear,
        mul_one]
    · refine BlockTriangular.mul (fun i j hij => ?_) (firstColumnShear_blockTriangular _)
      induction i using Fin.cases with
      | zero =>
        rw [firstRowBlock_zero]
        exact Pi.single_eq_of_ne (fun h => by subst h; exact lt_irrefl _ hij) _
      | succ i =>
        induction j using Fin.cases with
        | zero => exact firstRowBlock_succ_zero _ _ i
        | succ j =>
          rw [firstRowBlock_succ_succ]
          exact hl (show OrderDual.toDual j < OrderDual.toDual i from
            Fin.succ_lt_succ_iff.1 hij)
    · rw [Matrix.mul_assoc, ← hblock, firstRowBlock_single_mul]
      intro i j hij
      induction i using Fin.cases with
      | zero => simp at hij
      | succ i =>
        induction j using Fin.cases with
        | zero => exact firstRowBlock_succ_zero _ _ i
        | succ j =>
          rw [firstRowBlock_succ_succ]
          exact hu (Fin.succ_lt_succ_iff.1 hij)

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- Gauge transformations with equal values are equal. -/
theorem GaugeTransformation.ext_of_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {g h : GaugeTransformation I X (specialLinearMker n)}
    (e : ∀ x, g x = h x) : g = h := by
  have ht : g.toFun = h.toFun := funext e
  cases g; cases h
  congr

omit [T2Space M] in
/-- A map constant along the boundary takes finitely many values there. -/
theorem GaugeTransformation.IsConstantAlongBoundary.finite_image
    {g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n)} (hg : g.IsConstantAlongBoundary) :
    (g '' (𝓡∂ 3).boundary M).Finite := by
  set B := (𝓡∂ 3).boundary M
  have hloc : IsLocallyConstant fun y : B => g y.1 := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => ?_
    refine (eventually_nhds_subtype_iff _ _ fun z : M => g z = g x.1).2 ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) x.1)
    set e := extChartAt (𝓡∂ 3) x.1
    have hnear : ∀ᶠ y in 𝓝 x.1, y ∈ e.source ∧ e y ∈ Metric.ball (e x.1) r :=
      Filter.Eventually.and ((isOpen_extChartAt_source x.1).mem_nhds (mem_extChartAt_source x.1))
        ((continuousAt_extChartAt x.1).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with y hy hy'
    have hx0 : e x.1 0 = 0 :=
      (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source x.1)).1 x.2
    have hy0 : e y 0 = 0 := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hy'.1).1 hy
    set v := e y - e x.1 with hv
    have hv0 : v 0 = 0 := by simp [hv, hx0, hy0]
    have hS : ∀ s ∈ Icc (0 : ℝ) 1, e x.1 + s • v ∈ e.target := fun s hs =>
      hball ((convex_ball _ r).inter (𝓡∂ 3).convex_range |>.add_smul_sub_mem
        ⟨Metric.mem_ball_self hr, extChartAt_target_subset_range x.1 (mem_extChartAt_target x.1)⟩
        ⟨hy'.2, extChartAt_target_subset_range x.1 (e.map_source hy'.1)⟩ hs)
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => g (e.symm (e x.1 + s • v))) 0 (Icc 0 1) s := fun s hs => by
      obtain ⟨p, hp, w, hw, -, hd⟩ := g.exists_hasDerivWithinAt_segment x.1 hv0 hx0 hS hs
      erw [hg p hp w hw] at hd
      exact hd
    have h01 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (C := 0) (fun s _ => by simp) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, v, zero_smul, add_zero, one_smul,
      add_sub_cancel] at h01
    rwa [e.left_inv (mem_extChartAt_source x.1), e.left_inv hy'.1] at h01
  have : CompactSpace B := isCompact_iff_compactSpace.1
    ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).isCompact
  refine hloc.range_finite.subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨⟨y, hy⟩, rfl⟩

/-- The normalisation of the determinant by the first column. -/
def detNormalise (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  X * diagonal (Fin.cons X.det⁻¹ fun _ => 1)

/-- The normalised matrix has determinant one. -/
theorem det_detNormalise {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : X.det ≠ 0) :
    (detNormalise X).det = 1 := by
  simp [detNormalise, det_mul, det_diagonal, Fin.prod_univ_succ, h]

/-- A matrix of determinant one is its own normalisation. -/
theorem detNormalise_of_det_eq_one {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : X.det = 1) :
    detNormalise X = X := by
  have : Fin.cons (α := fun _ : Fin (n + 1) => ℂ) 1 (fun _ : Fin n => (1 : ℂ)) = fun _ => 1 := by
    funext i
    cases i using Fin.cases <;> simp
  rw [detNormalise, h, inv_one, this, diagonal_one, Matrix.mul_one]

/-- The normalisation is smooth where the determinant does not vanish. -/
theorem contDiffAt_detNormalise {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : X.det ≠ 0) :
    ContDiffAt ℝ ∞ detNormalise X := by
  have hdet : ContDiffAt ℝ ∞
      (fun Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => Y.det) X := by
    simp only [det_apply]
    exact ContDiffAt.sum fun σ _ => (contDiffAt_prod fun i _ => contDiffAt_entry X _ _).const_smul _
  refine contDiffAt_id.mul (contDiffAt_of_entries fun i j => ?_)
  rcases eq_or_ne i j with rfl | hij
  · simp only [diagonal_apply_eq]
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact hdet.inv h
    | succ i =>
      simp only [Fin.cons_succ]
      exact contDiffAt_const
  · simp only [diagonal_apply_ne _ hij]
    exact contDiffAt_const

/-- Two matrices near a matrix of determinant one differ, after normalisation, by one near the
identity. -/
theorem eventually_adjugate_detNormalise_mul_mem {O : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)}
    (hO : IsOpen O)
    (h1O : 1 ∈ O) {c : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hc : c.det = 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X ∈ Metric.ball c (2 * ε), ∀ Y ∈ Metric.ball c (2 * ε),
      X.det ≠ 0 ∧ (detNormalise X).adjugate * Y ∈ O := by
  have hd : c.det ≠ 0 := by rw [hc]; exact one_ne_zero
  have h1 : ∀ᶠ X in 𝓝 c, X.det ≠ 0 :=
    (continuous_id.matrix_det).continuousAt.eventually_ne hd
  have h2 : Filter.Tendsto (fun X => (detNormalise X).adjugate) (𝓝 c) (𝓝 c.adjugate) := by
    have h := ((continuous_id.matrix_adjugate).tendsto (detNormalise c)).comp
      (contDiffAt_detNormalise hd).continuousAt.tendsto
    rw [detNormalise_of_det_eq_one hc] at h
    exact h
  have h3 := (h2.comp (tendsto_fst (g := 𝓝 c))).mul (tendsto_snd (f := 𝓝 c))
  rw [adjugate_mul, hc, one_smul] at h3
  have h4 := (h1.prod_inl (𝓝 c)).and (h3.eventually_mem (hO.mem_nhds h1O))
  rw [← nhds_prod_eq] at h4
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h4
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε X hX Y hY
  refine hball (y := (X, Y)) ?_
  rw [Prod.dist_eq]
  exact max_lt (lt_trans (Metric.mem_ball.1 hX) (by linarith [hε.2]))
    (lt_trans (Metric.mem_ball.1 hY) (by linarith [hε.2]))

/-- A map constant along the boundary has the cubic integral of one which is constant near each
boundary point and takes, there, values in a finite set. -/
theorem exists_cubicIntegral_eq_of_isConstantAlongBoundary (o : Manifold.Orientation (𝓡∂ 3) M)
    {g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker (n + 1))}
    (hg : g.IsConstantAlongBoundary) :
    ∃ (g₁ : GaugeTransformation (𝓡∂ 3) M (specialLinearMker (n + 1))) (U : Set M)
      (C : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)),
      IsOpen U ∧ (𝓡∂ 3).boundary M ⊆ U ∧ C.Finite ∧ MapsTo g₁ U C ∧
        cubicIntegral o g₁.maurerCartan = cubicIntegral o g.maurerCartan := by
  classical
  obtain ⟨O, Φ, hO, h1O, hΦ⟩ := exists_lowerFactor_near_one (n + 1)
  set C := g '' (𝓡∂ 3).boundary M
  have hC : C.Finite := hg.finite_image
  have hCdet : ∀ c ∈ C, c.det = 1 := by rintro _ ⟨x, -, rfl⟩; exact g.det_eq_one x
  -- the size of the balls
  have hnear := fun c hc => eventually_adjugate_detNormalise_mul_mem hO h1O (hCdet c hc)
  have hsep : ∀ c ∈ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c' ∈ C, c' ≠ c → 4 * ε < dist c' c := by
    intro c _
    refine (hC.eventually_all).2 fun c' _ => ?_
    rcases eq_or_ne c' c with rfl | hne
    · exact .of_forall fun _ h => absurd rfl h
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < dist c' c / 4 by
        have := dist_pos.2 hne; linarith)] with ε hε _
      linarith [hε.2]
  obtain ⟨ε, ⟨hεC, hεS⟩, hε⟩ := (((hC.eventually_all).2 hnear).and
    ((hC.eventually_all).2 hsep) |>.and self_mem_nhdsWithin).exists
  -- the map that crushes the small balls
  let bump : ∀ c : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, ContDiffBump c := fun c =>
    ⟨ε, 2 * ε, hε, lt_two_mul_self hε⟩
  let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun Y => Y + ∑ c ∈ hC.toFinset, bump c Y • (c - Y)
  have hK : ContDiff ℝ ∞ K := contDiff_id.add <| ContDiff.sum fun c _ =>
    (bump c).contDiff.smul (contDiff_const.sub contDiff_id)
  have hout : ∀ c Y, Y ∉ Metric.ball c (2 * ε) → bump c Y = 0 := fun c Y h =>
    (bump c).zero_of_le_dist (not_lt.1 h)
  have hKc : ∀ c ∈ C, ∀ Y ∈ Metric.ball c (2 * ε), K Y = Y + bump c Y • (c - Y) := by
    intro c hc Y hY
    refine congrArg (Y + ·) (Finset.sum_eq_single_of_mem c (hC.mem_toFinset.2 hc)
      fun c' hc' hne => ?_)
    rw [hout c' Y fun h => ?_, zero_smul]
    have h4 := hεS c hc c' (hC.mem_toFinset.1 hc') hne
    linarith [dist_triangle_left c' c Y, Metric.mem_ball.1 h, Metric.mem_ball.1 hY]
  have hKball : ∀ c ∈ C, ∀ Y ∈ Metric.ball c (2 * ε), K Y ∈ Metric.ball c (2 * ε) := by
    intro c hc Y hY
    rw [hKc c hc Y hY]
    exact (convex_ball c (2 * ε)).add_smul_sub_mem hY (Metric.mem_ball_self (by linarith))
      ⟨(bump c).nonneg, (bump c).le_one⟩
  have hKid : ∀ Y, (∀ c ∈ C, Y ∉ Metric.ball c (2 * ε)) → K Y = Y := fun Y h => by
    refine add_eq_left.2 (Finset.sum_eq_zero fun c hc => ?_)
    rw [hout c Y (h c (hC.mem_toFinset.1 hc)), zero_smul]
  have hKdet : ∀ x, (K (g x)).det ≠ 0 := fun x => by
    by_cases h : ∃ c ∈ C, g x ∈ Metric.ball c (2 * ε)
    · obtain ⟨c, hc, hx⟩ := h
      exact (hεC c hc _ (hKball c hc _ hx) _ hx).1
    · push Not at h
      rw [hKid _ h, g.det_eq_one]
      exact one_ne_zero
  let g₁ := g.compMap (fun Y => detNormalise (K Y))
    (fun x => (contDiffAt_detNormalise (hKdet x)).comp (g x) hK.contDiffAt)
    fun x => det_detNormalise (hKdet x)
  let U : Set M := g ⁻¹' ⋃ c ∈ C, Metric.ball c ε
  refine ⟨g₁, U, C, ?_, fun x hx => ?_, hC, ?_, ?_⟩
  · exact (isOpen_biUnion fun _ _ => Metric.isOpen_ball).preimage g.smooth'.continuous
  · exact mem_biUnion (mem_image_of_mem g hx) (Metric.mem_ball_self hε)
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    show detNormalise (K (g x)) ∈ C
    rw [hKc c hc _ (Metric.ball_subset_ball (by linarith) hxc),
      (bump c).one_of_mem_closedBall (Metric.ball_subset_closedBall hxc), one_smul,
      add_sub_cancel, detNormalise_of_det_eq_one (hCdet c hc)]
    exact hc
  -- the factor near the identity
  set h := g₁.invSL.mulSL g
  have hg₁ : g₁.IsConstantAlongBoundary := hg.compMap _ _ _
  have hh : h.IsConstantAlongBoundary := hg₁.invSL.mulSL hg
  have hO' : ∀ x, h x ∈ O := fun x => by
    show (detNormalise (K (g x))).adjugate * g x ∈ O
    by_cases hx : ∃ c ∈ C, g x ∈ Metric.ball c (2 * ε)
    · obtain ⟨c, hc, hx⟩ := hx
      exact (hεC c hc _ (hKball c hc _ hx) _ hx).2
    · push Not at hx
      rw [hKid _ hx, detNormalise_of_det_eq_one (g.det_eq_one x), g.adjugate_mul_self]
      exact h1O
  let L := h.compMap Φ (fun x => (hΦ _ (hO' x)).1) fun x => (hΦ _ (hO' x)).2.1
  have hL : L.IsConstantAlongBoundary := hh.compMap _ _ _
  have h0 : cubicIntegral o h.maurerCartan = 0 := by
    have e := cubicIntegral_maurerCartan_mulSL o hL h
    rw [cubicIntegral_maurerCartan_of_blockTriangular o Function.injective_id (L.mulSL h)
        (fun x => (hΦ _ (hO' x)).2.2.2),
      cubicIntegral_maurerCartan_of_blockTriangular o OrderDual.toDual.injective L
        (fun x => (hΦ _ (hO' x)).2.2.1), zero_add] at e
    exact e.symm
  have he : g₁.mulSL h = g := GaugeTransformation.ext_of_apply fun x => by
    show g₁ x * ((g₁ x).adjugate * g x) = g x
    rw [← Matrix.mul_assoc, g₁.mul_adjugate_self, Matrix.one_mul]
  rw [← he, cubicIntegral_maurerCartan_mulSL o hg₁, h0, add_zero]

/-- **Integrality.** The cubic integral of a map to `SL(n, ℂ)` constant along the boundary of a
compact oriented three-manifold is a multiple of `24π²`. -/
theorem exists_int_cubicIntegral_of_isConstantAlongBoundary
    (o : Manifold.Orientation (𝓡∂ 3) M)
    {g : GaugeTransformation (𝓡∂ 3) M (specialLinearMker n)} (hg : g.IsConstantAlongBoundary) :
    ∃ k : ℤ, cubicIntegral o g.maurerCartan = k * (24 * π ^ 2) := by
  rcases n with _ | m
  · exact ⟨0, by simp [cubicIntegral_maurerCartan_eq_zero_of_le_one o zero_le_one g]⟩
  obtain ⟨g₁, U, C, hU, hbU, hC, hUC, he⟩ :=
    exists_cubicIntegral_eq_of_isConstantAlongBoundary o hg
  obtain ⟨z, hzb, hz, -⟩ := Ptolemy.exists_smoothChain_of_isFundamentalCycle o hU hbU
  -- the cubic form vanishes where the map is locally constant
  have hform : ∀ x ∈ U, g₁.maurerCartan.cubicFormOf (traceCLM (m + 1)) x = 0 := by
    intro x hx
    have hev : g₁.toFun =ᶠ[𝓝 x] fun _ => g₁ x := by
      have h1 : (C \ {g₁ x})ᶜ ∈ 𝓝 (g₁ x) :=
        (hC.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [hU.mem_nhds hx, g₁.smooth'.continuous.continuousAt.preimage_mem_nhds h1]
        with y hy hy'
      by_contra hne
      exact hy' ⟨hUC hy, hne⟩
    have hd : ∀ v : TangentSpace (𝓡∂ 3) x, g₁.differentialForm x ![v] = 0 := fun v => by
      rw [GaugeTransformation.differentialForm_apply, hev.mfderiv_eq, mfderiv_const]
      rfl
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [eq_vecCons_three v, g₁.maurerCartan.cubicFormOf_apply traceCLM_mul_comm]
    simp [GaugeTransformation.maurerCartan_apply, hd]
  -- the image of the chain is a cycle
  let N : TopologicalSpace.Opens (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
    ⟨{Y | Y.det ≠ 0}, isOpen_ne_fun continuous_id.matrix_det continuous_const⟩
  let G : GaugeTransformation 𝓘(ℝ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) N
      (specialLinearMker (m + 1)) :=
    .ofDet (fun Y => detNormalise Y.1)
      (fun Y => (contDiffAt_detNormalise Y.2).comp_contMDiffAt contMDiff_subtype_val.contMDiffAt)
      fun Y => det_detNormalise Y.2
  let f : M → N := fun x => ⟨g₁ x, show (g₁ x).det ≠ 0 by rw [g₁.det_eq_one]; exact one_ne_zero⟩
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∞ f := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ x).1 (g₁.smooth' x)
  have hcyc : Manifold.chainBoundary 2 (Manifold.pushChain hf 3 z) = 0 := by
    classical
    refine Manifold.toSingularChain_injective 2 ?_
    rw [map_zero]
    refine AlgebraicTopology.eq_zero_of_mem_singularChainsIn_finite
      (hC.preimage Subtype.val_injective.injOn)
      (SingularSubdivision.smallSupp_schainEquiv_iff.1 fun σ hσ => ?_) ?_
    · rw [Manifold.schainEquiv_toSingularChain, ← Manifold.sbdry_toSChain,
        Manifold.toSChain_pushChain, ← SingularSubdivision.push_sbdry] at hσ
      obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
      exact ⟨_, rfl, range_subset_iff.2 fun t => hUC (hzb σ' hσ' (mem_range_self t))⟩
    · rw [← Manifold.singularChainBoundary_toSingularChain]
      exact AlgebraicTopology.singularChainBoundary_singularChainBoundary 1 _
  obtain ⟨k, hk⟩ := exists_cubicPeriod_eq G hcyc
  refine ⟨k, ?_⟩
  rw [← hk, ← cubicPeriod_comap, GaugeTransformation.ext_of_apply (g := G.comap hf) (h := g₁)
    fun x => detNormalise_of_det_eq_one (g₁.det_eq_one x), ← he]
  exact hz _ g₁.maurerCartan hform

end Manifold

end Gauge

end
