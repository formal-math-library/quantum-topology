import Canon.Lemmas.Analysis.DiracSystem.MollifyingCharts
import Canon.Lemmas.Manifold.DifferentialOperator.LocalForm

/-!
# First-order operators in charts onto the whole model space

The smooth sections of vector bundles over a manifold are read in finitely many charts that are
equal to the whole model space, as in `DiracSystem.MollifyingCharts`.  A linear map of the sections
is an operator in the sense of `DiracSystem.MollifyingCharts.IsOperator`, for some coefficients,
exactly if it is a differential operator of order at most one with the given formal adjoint.

## Main definitions

* `Published3.Links.MollifyingCharts.ReadsSections`: the readings and the gluing are those of the
  smooth sections of a bundle.

## Main results

* `Published3.Links.MollifyingCharts.exists_isOperator_iff`: the two notions agree.
-/

open Bundle DiracSystem EllipticPatch Manifold MeasureTheory Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Published3.Links.MollifyingCharts

section Cube

variable (n : ℕ)

/-- Sums over the multi-indices of degree at most one. -/
theorem sum_multiIndices_one {ι N : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid N]
    (f : (ι → ℕ) → N) :
    ∑ α ∈ DifferentialOperator.multiIndices ι 1, f α = f 0 + ∑ i, f (Pi.single i 1) := by
  have h : DifferentialOperator.multiIndices ι 1 =
      insert 0 (Finset.univ.image fun i => Pi.single i 1) := by
    ext α
    rw [DifferentialOperator.mem_multiIndices, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hα
      refine or_iff_not_imp_left.2 fun h0 => ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
      rw [Pi.zero_apply] at hi
      refine ⟨i, Finset.mem_univ i, funext fun j => ?_⟩
      have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hj]
        have h2 := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        omega
    · rintro (rfl | ⟨i, -, rfl⟩) <;> simp
  rw [h, Finset.sum_insert (by simp), Finset.sum_image fun i _ j _ hij => by_contra fun hne => by
    simpa [Pi.single_apply, hne] using congrFun hij i]

/-- The Euclidean space as an open ball in the unit cube. -/
def ballChart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (Fin n → ℝ) :=
  (OpenPartialHomeomorph.univBall (WithLp.toLp 2 fun _ => (1 / 2 : ℝ)) (1 / 2)).trans
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toOpenPartialHomeomorph

theorem ballChart_source : (ballChart n).source = univ := by
  simp [ballChart]

theorem contDiff_ballChart : ContDiff ℝ ∞ (ballChart n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).contDiff.comp OpenPartialHomeomorph.contDiff_univBall

theorem contDiffOn_ballChart_symm : ContDiffOn ℝ ∞ (ballChart n).symm (ballChart n).target := by
  refine OpenPartialHomeomorph.contDiffOn_univBall_symm.comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffOn fun y hy => ?_
  rw [← OpenPartialHomeomorph.univBall_target _ (by norm_num : (0 : ℝ) < 1 / 2)]
  exact hy.2

theorem ballChart_target_subset : (ballChart n).target ⊆ univ.pi fun _ => Ioo (0 : ℝ) 1 := by
  intro y hy i _
  have h1 : (EuclideanSpace.equiv (Fin n) ℝ).symm y ∈
      (OpenPartialHomeomorph.univBall (WithLp.toLp 2 fun _ => (1 / 2 : ℝ)) (1 / 2)).target := hy.2
  rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), mem_ball_iff_norm] at h1
  have h2 := abs_lt.1 ((PiLp.norm_apply_le _ i).trans_lt h1)
  simp at h2
  exact ⟨by linarith, by linarith⟩

variable {n} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A chart onto the whole model space as a chart in the unit cube. -/
def patch (χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (h : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) : Patch n M where
  chart := χ.trans (ballChart n)
  contMDiffOn_chart := (contDiff_ballChart n).contMDiff.comp_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas h).mono fun _ hx => hx.1)
  contMDiffOn_symm := (contMDiffOn_symm_of_mem_maximalAtlas h).comp
    ((contDiffOn_ballChart_symm n).contMDiffOn.mono fun _ hx => hx.1) fun _ hx => hx.2
  target_subset := fun _ hx => ballChart_target_subset n hx.1

end Cube

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [FiberBundle F W] [VectorBundle ℝ F W]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  {κ : Type*} [Fintype κ] {μ : Measure (EuclideanSpace ℝ (Fin n))}
  {emb : contMDiffSections (𝓡 n) ℝ F V →ₗ[ℝ] H} {emb' : contMDiffSections (𝓡 n) ℝ F W →ₗ[ℝ] H'}

/-- The smooth sections of the bundle `V` are read by `X` in the charts `χ c` onto the whole model
space and in the trivialisations `e c`: the reading of a section `s` at `y` is the value of `s` at
the point with the coordinates `y`, and a field with compact support is glued to the section that
has these values in the chart and vanishes outside it. -/
structure ReadsSections (X : MollifyingCharts F κ μ emb)
    (χ : κ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (e : κ → Trivialization F (π F V)) : Prop where
  /-- The charts are onto the whole model space. -/
  target_eq : ∀ c, (χ c).target = univ
  /-- The trivialisations are defined over the charts. -/
  source_subset : ∀ c, (χ c).source ⊆ (e c).baseSet
  /-- The reading of a section. -/
  read_apply : ∀ c s y, X.read c s y = (e c ⟨(χ c).symm y, s.1 ((χ c).symm y)⟩).2
  /-- The section of a field, in the chart. -/
  glue_apply : ∀ c w, ContDiff ℝ ∞ w → HasCompactSupport w → ∀ x ∈ (χ c).source,
    (X.glue c w).1 x = (e c).symm x (w (χ c x))
  /-- The section of a field, outside the chart. -/
  glue_apply_of_notMem : ∀ c w, ContDiff ℝ ∞ w → HasCompactSupport w → ∀ x ∉ (χ c).source,
    (X.glue c w).1 x = 0

variable {X : MollifyingCharts F κ μ emb} {Y : MollifyingCharts F κ μ emb'}
  {χ : κ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {e : κ → Trivialization F (π F V)} {e' : κ → Trivialization F (π F W)}
  {ι : Type*} [Fintype ι] {v : ι → EuclideanSpace ℝ (Fin n)}
  {D : contMDiffSections (𝓡 n) ℝ F V →ₗ[ℝ] contMDiffSections (𝓡 n) ℝ F W}
  {T : contMDiffSections (𝓡 n) ℝ F W →ₗ[ℝ] contMDiffSections (𝓡 n) ℝ F V}
  {a : κ → ι → EuclideanSpace ℝ (Fin n) → F →L[ℝ] F} {b : κ → EuclideanSpace ℝ (Fin n) → F →L[ℝ] F}

/-- The reading of a section in the unit cube. -/
theorem ReadsSections.read_patch (h : ReadsSections X χ e)
    (hχ : ∀ c, χ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (c : κ)
    (s : contMDiffSections (𝓡 n) ℝ F V) {z : Fin n → ℝ}
    (hz : z ∈ (patch (χ c) (hχ c)).chart.target) :
    (patch (χ c) (hχ c)).read (e c) s.1 z = X.read c s ((ballChart n).symm z) :=
  (Patch.read_of_mem _ hz).trans (h.read_apply c s _).symm

/-- The reading of a section multiplied by a function. -/
theorem ReadsSections.read_smulFun [∀ c, MemTrivializationAtlas (e c)] (h : ReadsSections X χ e)
    (c : κ) (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : contMDiffSections (𝓡 n) ℝ F V)
    (y : EuclideanSpace ℝ (Fin n)) :
    X.read c (contMDiffSections.smulFun f s) y = f ((χ c).symm y) • X.read c s y := by
  have hy : (χ c).symm y ∈ (e c).baseSet :=
    h.source_subset c ((χ c).map_target (by simp [h.target_eq]))
  rw [h.read_apply, h.read_apply]
  exact ((e c).linear ℝ hy).2 _ _

/-- A section vanishes where its reading does. -/
theorem ReadsSections.apply_eq_zero [∀ c, MemTrivializationAtlas (e c)] (h : ReadsSections X χ e)
    {c : κ} {s : contMDiffSections (𝓡 n) ℝ F V} {x : M} (hx : x ∈ (χ c).source)
    (h0 : X.read c s (χ c x) = 0) : s.1 x = 0 := by
  rw [h.read_apply, (χ c).left_inv hx] at h0
  exact ((e c).linearEquivAt ℝ x (h.source_subset c hx)).map_eq_zero_iff.1 h0

/-- The reading of a field with compact support that is glued to a section is the field. -/
theorem ReadsSections.read_glue (h : ReadsSections X χ e) {c : κ}
    {w : EuclideanSpace ℝ (Fin n) → F} (hw : ContDiff ℝ ∞ w) (hw' : HasCompactSupport w) :
    X.read c (X.glue c w) = w := by
  funext y
  have hy : y ∈ (χ c).target := by simp [h.target_eq]
  rw [h.read_apply, h.glue_apply c w hw hw' _ ((χ c).map_target hy), (χ c).right_inv hy,
    (e c).apply_mk_symm (h.source_subset c ((χ c).map_target hy))]

/-- An operator of first order in the readings is a differential operator of order at most one. -/
theorem isDifferentialOperator [∀ c, MemTrivializationAtlas (e c)]
    [∀ c, MemTrivializationAtlas (e' c)] (hX : ReadsSections X χ e) (hY : ReadsSections Y χ e')
    (hχ : ∀ c, χ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hs : ∀ x, ∃ c, x ∈ (χ c).source)
    (h : X.IsOperator Y v D T a b) :
    IsDifferentialOperator 1 D := by
  intro f g
  refine LinearMap.ext fun s => Subtype.ext (funext fun x => ?_)
  obtain ⟨c, hc⟩ := hs x
  refine hY.apply_eq_zero hc ?_
  have hf : Differentiable ℝ fun y => f ((χ c).symm y) := by
    have h1 := f.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (hχ c))
    rw [hX.target_eq, contMDiffOn_univ] at h1
    exact h1.contDiff.differentiable (by simp)
  have key : ∀ t y, Y.read c (commutatorFun D f t) y =
      cutoffTerm v (a c) (fun y => f ((χ c).symm y)) (X.read c t) y := fun t y => by
    rw [commutatorFun, LinearMap.sub_apply, map_sub, Pi.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hY.read_smulFun, h.read_apply, h.read_apply,
      funext (hX.read_smulFun c f t),
      applyOperator_smul hf ((X.contDiff_read c t).differentiable (by simp)), add_sub_cancel_left]
  rw [commutatorFun, LinearMap.sub_apply, map_sub, Pi.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hY.read_smulFun, key, key, funext (hX.read_smulFun c g s)]
  simp [cutoffTerm, Finset.smul_sum, smul_comm (g _)]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [ContMDiffVectorBundle ∞ F W (𝓡 n)]
  [∀ c, MemTrivializationAtlas (e c)] [∀ c, MemTrivializationAtlas (e' c)]

/-- A differential operator of order at most one is an operator of first order in the readings. -/
theorem exists_coefficients (hX : ReadsSections X χ e) (hY : ReadsSections Y χ e')
    (hχ : ∀ c, χ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hD : IsDifferentialOperator 1 D)
    (v : Basis ι ℝ (EuclideanSpace ℝ (Fin n))) (c : κ) :
    ∃ (a : ι → EuclideanSpace ℝ (Fin n) → F →L[ℝ] F) (b : EuclideanSpace ℝ (Fin n) → F →L[ℝ] F),
      (∀ i, ContDiff ℝ ∞ (a i)) ∧ ContDiff ℝ ∞ b ∧
        ∀ s y, Y.read c (D s) y = applyOperator v a b (X.read c s) y := by
  obtain ⟨A, hA, hform, -⟩ := hD.exists_localForm (patch (χ c) (hχ c)) (e c) (e' c)
    (fun x hx => hX.source_subset c hx.1) fun x hx => hY.source_subset c hx.1
  have hθ : ∀ y, ballChart n y ∈ (patch (χ c) (hχ c)).chart.target := fun y =>
    ⟨(ballChart n).map_source (by simp [ballChart_source]), by
      rw [hX.target_eq]
      trivial⟩
  have hθ' : ∀ y, (ballChart n).symm (ballChart n y) = y := fun y =>
    (ballChart n).left_inv (by simp [ballChart_source])
  have hA' : ∀ α ∈ DifferentialOperator.multiIndices (Fin n) 1,
      ContDiff ℝ ∞ fun y => A α (ballChart n y) := fun α hα => contDiffOn_univ.1
    ((hA α hα).comp (contDiff_ballChart n).contDiffOn fun y _ => hθ y)
  have hw : ∀ i : Fin n, ContDiff ℝ ∞ fun y =>
      fderiv ℝ (ballChart n).symm (ballChart n y) (Pi.single i 1) := fun i => contDiffOn_univ.1
    ((((contDiffOn_ballChart_symm n).fderiv_of_isOpen (ballChart n).open_target
      (m := ∞) (by simp)).comp (contDiff_ballChart n).contDiffOn fun y _ => (hθ y).1).clm_apply
        contDiffOn_const)
  refine ⟨fun j y => ∑ i, v.repr (fderiv ℝ (ballChart n).symm (ballChart n y) (Pi.single i 1)) j •
    A (Pi.single i 1) (ballChart n y), fun y => A 0 (ballChart n y), fun j => ?_, ?_,
    fun s y => ?_⟩
  · exact .sum fun i _ => ((v.coord j).toContinuousLinearMap.contDiff.comp (hw i)).smul
      (hA' _ (by simp [DifferentialOperator.mem_multiIndices]))
  · exact hA' 0 (by simp [DifferentialOperator.mem_multiIndices])
  · have h1 := hform s (ballChart n y) (hθ y)
    have h2 : (patch (χ c) (hχ c)).read (e c) s.1 =ᶠ[𝓝 (ballChart n y)]
        X.read c s ∘ (ballChart n).symm :=
      Filter.eventuallyEq_of_mem ((patch (χ c) (hχ c)).chart.open_target.mem_nhds (hθ y))
        fun z hz => hX.read_patch hχ c s hz
    have h3 : ∀ i : Fin n, fderiv ℝ ((patch (χ c) (hχ c)).read (e c) s.1) (ballChart n y)
        (Pi.single i 1) = fderiv ℝ (X.read c s) y
          (fderiv ℝ (ballChart n).symm (ballChart n y) (Pi.single i 1)) := fun i => by
      rw [h2.fderiv_eq, fderiv_comp _ ((X.contDiff_read c s).differentiable (by simp) _)
        (((contDiffOn_ballChart_symm n).contDiffAt
          ((ballChart n).open_target.mem_nhds (hθ y).1)).differentiableAt (by simp)), hθ']
      rfl
    rw [sum_multiIndices_one, hY.read_patch hχ c _ (hθ y), hθ',
      DifferentialOperator.multiPartial_zero, hX.read_patch hχ c _ (hθ y), hθ'] at h1
    simp only [DifferentialOperator.multiPartial_single, h3] at h1
    rw [h1, applyOperator, applySystem, add_comm]
    simp only [_root_.sum_apply, _root_.smul_apply]
    rw [Finset.sum_comm]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    conv_lhs => rw [← v.sum_repr (fderiv ℝ (ballChart n).symm (ballChart n y) (Pi.single i 1))]
    simp only [map_sum, map_smul]

/-- **Operators between spaces of sections.**  The smooth sections of two bundles are read in charts
onto the whole model space that cover the manifold.  A linear map `D` of the sections is, for some
coefficients, an operator with the formal adjoint `T` in the readings if and only if it is a
differential operator of order at most one with the formal adjoint `T`. -/
theorem exists_isOperator_iff (hX : ReadsSections X χ e) (hY : ReadsSections Y χ e')
    (hχ : ∀ c, χ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hs : ∀ x, ∃ c, x ∈ (χ c).source)
    (hc : Y.cutoff = X.cutoff) (v : Basis ι ℝ (EuclideanSpace ℝ (Fin n))) :
    (∃ a b, X.IsOperator Y v D T a b) ↔
      IsDifferentialOperator 1 D ∧ ∀ p q, ⟪emb' (D p), emb' q⟫ = ⟪emb p, emb (T q)⟫ := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨isDifferentialOperator hX hY hχ hs h, h.inner_apply⟩
  · rintro ⟨hD, hT⟩
    choose a b ha hb h using exists_coefficients hX hY hχ hD v
    refine ⟨a, b, hc, ha, hb, fun c s y => h c s y, fun c w hw hw' => congrArg emb' ?_, hT⟩
    have hu := contDiff_applyOperator (v := v) (ha c) (hb c) hw
    have hu' : HasCompactSupport (applyOperator v (a c) (b c) w) :=
      HasCompactSupport.intro hw' fun y hy => applyOperator_eq_zero hy
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ (χ c).source
    · refine sub_eq_zero.1 (hY.apply_eq_zero (s := D (X.glue c w) - Y.glue c _) hx ?_)
      rw [map_sub, Pi.sub_apply, h, hX.read_glue hw hw', hY.read_glue hu hu', sub_self]
    · rw [hY.glue_apply_of_notMem c _ hu hu' x hx]
      refine hD.apply_eq_zero_of_eventuallyEq ?_
      have hK : IsClosed ((χ c).symm '' tsupport w) :=
        (hw'.isCompact.image_of_continuousOn ((χ c).continuousOn_symm.mono
        (by simp [hX.target_eq]))).isClosed
      filter_upwards [hK.isOpen_compl.mem_nhds (x := x) fun ⟨y, _, hy⟩ =>
        hx (hy ▸ (χ c).map_target (by simp [hX.target_eq]))] with z hz
      by_cases hzs : z ∈ (χ c).source
      · rw [hX.glue_apply c w hw hw' z hzs, image_eq_zero_of_notMem_tsupport fun h0 =>
          hz ⟨_, h0, (χ c).left_inv hzs⟩, ← (e c).symmₗ_apply (R := ℝ) (hX.source_subset c hzs),
          map_zero]
      · exact hX.glue_apply_of_notMem c w hw hw' z hzs

end Published3.Links.MollifyingCharts
