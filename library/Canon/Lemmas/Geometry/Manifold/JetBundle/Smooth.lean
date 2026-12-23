import Canon.Lemmas.Geometry.Manifold.JetBundle.Chart
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# The charts of the jet space are smoothly compatible

The change of coordinates between two charts `Manifold.JetSpace.chart` of the jet space is given
by the chain rule for higher derivatives, from the Taylor series of the changes of charts of the
two manifolds: it is smooth. So the charts given by the charts of `M` and of `N` make the jet space
`J^k(M, N)` of two manifolds without boundary a smooth manifold, modelled on
`Manifold.JetSpace.Model E E' k`.

## Main statements

* `Manifold.JetSpace.contDiffAt_modelChange`: the change of coordinates is smooth.
* `Manifold.JetSpace.contDiffOn_chart_symm_trans_chart`: any two charts are smoothly compatible.
* `Manifold.JetSpace.instChartedSpace`, `Manifold.JetSpace.instIsManifold`: the jet space is a
  smooth manifold.
* `Manifold.JetSpace.chart_mem_maximalAtlas`: the charts given by charts of the maximal atlases of
  `M` and `N` belong to the maximal atlas of the jet space.
-/

open Set Filter IsManifold
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold.JetSpace

/-! ### Taylor series depending smoothly on a parameter -/

/-- The Taylor composition of two formal series that depend smoothly on a parameter, term by
term, depends smoothly on the parameter, term by term. -/
theorem contDiffWithinAt_taylorComp {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {q : X → FormalMultilinearSeries ℝ F G}
    {p : X → FormalMultilinearSeries ℝ E F} {s : Set X} {x : X} {n : WithTop ℕ∞}
    (hq : ∀ j : ℕ, ContDiffWithinAt ℝ n (fun y => q y j) s x)
    (hp : ∀ j : ℕ, ContDiffWithinAt ℝ n (fun y => p y j) s x) (m : ℕ) :
    ContDiffWithinAt ℝ n (fun y => (q y).taylorComp (p y) m) s x := by
  unfold FormalMultilinearSeries.taylorComp
  refine ContDiffWithinAt.sum fun c _ => ?_
  have h2 : ContDiffWithinAt ℝ n (fun y =>
      ((q y c.length, fun i => p y (c.partSize i)) :
        (F [×c.length]→L[ℝ] G) × (∀ i : Fin c.length, E [×c.partSize i]→L[ℝ] F))) s x :=
    (hq c.length).prodMk (contDiffWithinAt_pi.2 fun i => hp (c.partSize i))
  exact ((c.compAlongOrderedFinpartitionL ℝ E F G).cpolynomialAt_uncurry_of_multilinear.contDiffAt
    (n := n)).comp_contDiffWithinAt x h2

/-- The Taylor composition of two formal series that depend smoothly on a parameter, term by
term, depends smoothly on the parameter, term by term. -/
theorem contDiffAt_taylorComp {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {q : X → FormalMultilinearSeries ℝ F G}
    {p : X → FormalMultilinearSeries ℝ E F} {x : X} {n : WithTop ℕ∞}
    (hq : ∀ j : ℕ, ContDiffAt ℝ n (fun y => q y j) x)
    (hp : ∀ j : ℕ, ContDiffAt ℝ n (fun y => p y j) x) (m : ℕ) :
    ContDiffAt ℝ n (fun y => (q y).taylorComp (p y) m) x :=
  contDiffWithinAt_univ.1 (contDiffWithinAt_taylorComp
    (fun j => contDiffWithinAt_univ.2 (hq j)) (fun j => contDiffWithinAt_univ.2 (hp j)) m)

/-! ### The model -/

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The value is a smooth function on the model. -/
theorem Model.contDiff_value (k : ℕ) : ContDiff ℝ ∞ (Model.value (E := E) (F := F) k) := by
  have h : Model.value (E := E) (F := F) k = Model.valueL k :=
    funext fun q => (Model.valueL_apply k q).symm
  rw [h]
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Model E F k) (F := F) (Model.valueL k)

/-- Each coordinate of order `n` is a smooth function on the model. -/
theorem Model.contDiff_incl_snd (k n : ℕ) :
    ContDiff ℝ ∞ fun q : Model E F k => (Model.incl k q).2 n := by
  by_cases h : n < k + 1
  · have h' : (fun q : Model E F k => (Model.incl k q).2 n) = fun q =>
        (symMultilinear E F n).subtypeL (q.2 ⟨n, h⟩) :=
      funext fun q => Model.incl_snd k q ⟨n, h⟩
    rw [h']
    exact (ContinuousLinearMap.contDiff _).comp
      (contDiff_pi.1 contDiff_snd (⟨n, h⟩ : Fin (k + 1)))
  · have h' : (fun q : Model E F k => (Model.incl k q).2 n) = fun _ => 0 :=
      funext fun q => Model.incl_snd_of_lt k q (by omega)
    rw [h']
    exact contDiff_const

end Model

/-! ### The change of coordinates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The change of coordinates of jets of order `k`, from charts `φ₁` of `M` and `ψ₁` of `N` to
charts `φ₂` and `ψ₂`, as a map of the model. -/
def modelChange (φ₁ φ₂ : OpenPartialHomeomorph M H) (ψ₁ ψ₂ : OpenPartialHomeomorph N H') (k : ℕ)
    (q : Model E E' k) : Model E E' k :=
  Model.ofCoord k (jetCoordChange I I' φ₁ φ₂ ψ₁ ψ₂ k (Model.incl k q))

/-- On manifolds without boundary the change of coordinates of jets is smooth at every point
where it is meaningful: the point lies in the image of the first chart of `M` and in the domain
of the second one, and likewise the value for the charts of `N`. -/
theorem contDiffAt_modelChange [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless]
    [I'.Boundaryless] (k : ℕ) {φ₁ φ₂ : OpenPartialHomeomorph M H}
    {ψ₁ ψ₂ : OpenPartialHomeomorph N H'} (hφ₁ : φ₁ ∈ maximalAtlas I ∞ M)
    (hφ₂ : φ₂ ∈ maximalAtlas I ∞ M) (hψ₁ : ψ₁ ∈ maximalAtlas I' ∞ N)
    (hψ₂ : ψ₂ ∈ maximalAtlas I' ∞ N) {q : Model E E' k} (h1 : q.1 ∈ (φ₁.extend I).target)
    (h2 : (φ₁.extend I).symm q.1 ∈ φ₂.source) (h1' : Model.value k q ∈ (ψ₁.extend I').target)
    (h2' : (ψ₁.extend I').symm (Model.value k q) ∈ ψ₂.source) :
    ContDiffAt ℝ ∞ (modelChange I I' φ₁ φ₂ ψ₁ ψ₂ k) q := by
  have hx₁ : (φ₁.extend I).symm q.1 ∈ φ₁.source := by
    have := (φ₁.extend I).map_target h1
    rwa [φ₁.extend_source] at this
  have hy₁ : (ψ₁.extend I').symm (Model.value k q) ∈ ψ₁.source := by
    have := (ψ₁.extend I').map_target h1'
    rwa [ψ₁.extend_source] at this
  have hrange : ∀ a : E, range I ∈ 𝓝 a := fun a => by rw [I.range_eq_univ]; exact univ_mem
  have hrange' : ∀ a : E', range I' ∈ 𝓝 a := fun a => by rw [I'.range_eq_univ]; exact univ_mem
  -- the point
  set S : Model E E' k → E := fun q' => φ₂.extend I ((φ₁.extend I).symm q'.1) with hSdef
  have hS : ContDiffAt ℝ ∞ S q := by
    have h := I.contDiffWithinAt_extendCoordChange' hφ₁ hφ₂ hx₁ h2
    rw [(φ₁.extend I).right_inv h1] at h
    exact (h.contDiffAt (hrange _)).comp q contDiffAt_fst
  -- the Taylor series of the change of charts of `M`
  have hT : ContDiffWithinAt ℝ ∞ (φ₁.extend I ∘ (φ₂.extend I).symm) (range I) (S q) :=
    I.contDiffWithinAt_extendCoordChange' hφ₂ hφ₁ h2 hx₁
  have hSq : S q ∈ range I := by rw [I.range_eq_univ]; exact mem_univ _
  have hτ : ∀ j : ℕ, ContDiffAt ℝ ∞ (fun q' : Model E E' k =>
      ftaylorSeriesWithin ℝ (φ₁.extend I ∘ (φ₂.extend I).symm) (range I) (S q') j) q := fun j =>
    ((hT.iteratedFDerivWithin_right I.uniqueDiffOn (m := ∞) (i := j) (by norm_cast) hSq).contDiffAt
      (hrange _)).comp q hS
  -- the Taylor series of the change of charts of `N`
  have hev : ContDiffAt ℝ ∞ (Model.value (E := E) (F := E') k) q :=
    (Model.contDiff_value k).contDiffAt
  have hT' : ContDiffWithinAt ℝ ∞ (ψ₂.extend I' ∘ (ψ₁.extend I').symm) (range I')
      (Model.value k q) := by
    have := I'.contDiffWithinAt_extendCoordChange' hψ₁ hψ₂ hy₁ h2'
    rwa [(ψ₁.extend I').right_inv h1'] at this
  have hvq : Model.value k q ∈ range I' := by rw [I'.range_eq_univ]; exact mem_univ _
  have hτ' : ∀ j : ℕ, ContDiffAt ℝ ∞ (fun q' : Model E E' k =>
      ftaylorSeriesWithin ℝ (ψ₂.extend I' ∘ (ψ₁.extend I').symm) (range I')
        (Model.value k q') j) q := fun j =>
    ((hT'.iteratedFDerivWithin_right I'.uniqueDiffOn (m := ∞) (i := j) (by norm_cast)
      hvq).contDiffAt (hrange' _)).comp q hev
  -- the composition
  have hfun : modelChange I I' φ₁ φ₂ ψ₁ ψ₂ k = fun q' => (S q', fun m : Fin (k + 1) =>
      symRetract E E' m ((ftaylorSeriesWithin ℝ (ψ₂.extend I' ∘ (ψ₁.extend I').symm) (range I')
        (Model.value k q')).taylorComp (FormalMultilinearSeries.taylorComp (Model.incl k q').2
          (ftaylorSeriesWithin ℝ (φ₁.extend I ∘ (φ₂.extend I).symm) (range I) (S q'))) m)) := by
    funext q'
    refine Prod.ext rfl (funext fun m => ?_)
    simp only [modelChange, Model.ofCoord, jetCoordChange, if_pos (Nat.lt_succ_iff.1 m.2)]
    rfl
  rw [hfun]
  exact hS.prodMk (contDiffAt_pi.2 fun m => (symRetract E E' m).contDiff.contDiffAt.comp q
    (contDiffAt_taylorComp hτ' (fun n => contDiffAt_taylorComp
      (fun j => (Model.contDiff_incl_snd k j).contDiffAt) hτ n) m))

/-! ### The smooth structure -/

/-- On the overlap of two charts of the jet space the second chart, read through the inverse of
the first, is the change of coordinates; and the overlap lies over the overlaps of the charts of
`M` and of `N`. -/
theorem chart_symm_trans_chart_apply [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] (k : ℕ)
    [Nonempty (JetSpace I I' M N k)] {φ₁ φ₂ : OpenPartialHomeomorph M H}
    {ψ₁ ψ₂ : OpenPartialHomeomorph N H'} (hφ₁ : φ₁ ∈ maximalAtlas I ∞ M)
    (hψ₁ : ψ₁ ∈ maximalAtlas I' ∞ N) (hφ₂ : φ₂ ∈ maximalAtlas I ∞ M)
    (hψ₂ : ψ₂ ∈ maximalAtlas I' ∞ N) {q : Model E E' k}
    (hq : q ∈ ((chart I I' k hφ₁ hψ₁).symm ≫ₕ chart I I' k hφ₂ hψ₂).source) :
    ((chart I I' k hφ₁ hψ₁).symm ≫ₕ chart I I' k hφ₂ hψ₂) q =
        modelChange I I' φ₁ φ₂ ψ₁ ψ₂ k q ∧
      (φ₁.extend I).symm q.1 ∈ φ₂.source ∧
      (ψ₁.extend I').symm (Model.value k q) ∈ ψ₂.source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hq
  obtain ⟨hq1, hq2⟩ := hq
  have hσ₁ : (chart I I' k hφ₁ hψ₁).symm q ∈ chartSet I I' k φ₁ ψ₁ univ :=
    (chart I I' k hφ₁ hψ₁).map_target hq1
  have hσ₂ : (chart I I' k hφ₁ hψ₁).symm q ∈ chartSet I I' k φ₂ ψ₂ univ := hq2
  have hval : coord I I' φ₁ ψ₁ k ((chart I I' k hφ₁ hψ₁).symm q) = q :=
    (chart I I' k hφ₁ hψ₁).right_inv hq1
  have happ : ((chart I I' k hφ₁ hψ₁).symm ≫ₕ chart I I' k hφ₂ hψ₂) q =
      coord I I' φ₂ ψ₂ k ((chart I I' k hφ₁ hψ₁).symm q) := rfl
  rw [happ]
  obtain ⟨f, x, hfx⟩ := exists_jet_eq I I' k ((chart I I' k hφ₁ hψ₁).symm q)
  rw [← hfx] at hσ₁ hσ₂ hval ⊢
  obtain ⟨hx₁, hy₁, -⟩ := (jet_mem_chartSet_iff I I' k f x hφ₁ hψ₁ univ).1 hσ₁
  obtain ⟨hx₂, hy₂, -⟩ := (jet_mem_chartSet_iff I I' k f x hφ₂ hψ₂ univ).1 hσ₂
  refine ⟨?_, ?_, ?_⟩
  · rw [coord_jet I I' k f hφ₂ hψ₂ hx₂ hy₂,
      jetCoord_eq_jetCoordChange I I' k f hφ₁ hφ₂ hψ₁ hψ₂ hx₁ hx₂ hy₁ hy₂,
      ← incl_coord_jet I I' k f hφ₁ hψ₁ hx₁ hy₁, hval]
    rfl
  · rw [← hval, coord_jet_fst I I' k f hφ₁ hψ₁ hx₁ hy₁, φ₁.extend_left_inv hx₁]
    exact hx₂
  · rw [← hval, value_coord_jet I I' k f hφ₁ hψ₁ hx₁ hy₁, ψ₁.extend_left_inv hy₁]
    exact hy₂

/-- Two charts of the jet space, given by charts of the maximal atlases of `M` and of `N`, are
smoothly compatible. -/
theorem contDiffOn_chart_symm_trans_chart [FiniteDimensional ℝ E] [CompleteSpace E']
    [T2Space M] [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless]
    (k : ℕ) [Nonempty (JetSpace I I' M N k)] {φ₁ φ₂ : OpenPartialHomeomorph M H}
    {ψ₁ ψ₂ : OpenPartialHomeomorph N H'} (hφ₁ : φ₁ ∈ maximalAtlas I ∞ M)
    (hψ₁ : ψ₁ ∈ maximalAtlas I' ∞ N) (hφ₂ : φ₂ ∈ maximalAtlas I ∞ M)
    (hψ₂ : ψ₂ ∈ maximalAtlas I' ∞ N) :
    ContDiffOn ℝ ∞ ((chart I I' k hφ₁ hψ₁).symm ≫ₕ chart I I' k hφ₂ hψ₂)
      ((chart I I' k hφ₁ hψ₁).symm ≫ₕ chart I I' k hφ₂ hψ₂).source := by
  intro q hq
  obtain ⟨hqe, h2, h2'⟩ := chart_symm_trans_chart_apply I I' k hφ₁ hψ₁ hφ₂ hψ₂ hq
  have hq1 : q ∈ chartTarget I I' φ₁ ψ₁ k := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hq
    exact hq.1
  exact (contDiffAt_modelChange I I' k hφ₁ hφ₂ hψ₁ hψ₂ hq1.1 h2 hq1.2 h2').contDiffWithinAt.congr
    (fun q' hq' => (chart_symm_trans_chart_apply I I' k hφ₁ hψ₁ hφ₂ hψ₂ hq').1) hqe

/-- The jet space `J^k(M, N)` of two manifolds without boundary, `M` Hausdorff of finite
dimension, is a charted space modelled on `Model E E' k`: its charts are those given by a chart
of the atlas of `M` and a chart of the atlas of `N`. -/
instance instChartedSpace [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] (k : ℕ) :
    ChartedSpace (Model E E' k) (JetSpace I I' M N k) where
  atlas := {c | ∃ (_ : Nonempty (JetSpace I I' M N k)) (φ : OpenPartialHomeomorph M H)
    (ψ : OpenPartialHomeomorph N H') (hφ : φ ∈ atlas H M) (hψ : ψ ∈ atlas H' N),
    c = chart I I' k (subset_maximalAtlas hφ) (subset_maximalAtlas hψ)}
  chartAt σ :=
    haveI : Nonempty (JetSpace I I' M N k) := ⟨σ⟩
    chart I I' k (chart_mem_maximalAtlas (I := I) (n := ∞) (JetSpace.ends I I' σ).1)
      (chart_mem_maximalAtlas (I := I') (n := ∞) (JetSpace.ends I I' σ).2)
  mem_chart_source σ := by
    obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
    exact (jet_mem_chartSet_iff I I' k f x (chart_mem_maximalAtlas x)
      (chart_mem_maximalAtlas (f x)) univ).2
      ⟨mem_chart_source H x, mem_chart_source H' (f x), mem_univ _⟩
  chart_mem_atlas σ := ⟨⟨σ⟩, _, _, chart_mem_atlas H _, chart_mem_atlas H' _, rfl⟩

/-- The jet space `J^k(M, N)` of two manifolds without boundary, `M` Hausdorff of finite
dimension, is a smooth manifold. -/
instance instIsManifold [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] (k : ℕ) :
    IsManifold 𝓘(ℝ, Model E E' k) ∞ (JetSpace I I' M N k) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Model E E' k) ∞ _ ?_
  rintro _ _ ⟨_, φ₁, ψ₁, hφ₁, hψ₁, rfl⟩ ⟨_, φ₂, ψ₂, hφ₂, hψ₂, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, preimage_id, inter_univ] using
    contDiffOn_chart_symm_trans_chart I I' k (subset_maximalAtlas hφ₁) (subset_maximalAtlas hψ₁)
      (subset_maximalAtlas hφ₂) (subset_maximalAtlas hψ₂)

/-- The chart of the jet space given by charts of the maximal atlases of `M` and of `N` belongs
to the maximal atlas of the jet space. -/
theorem mem_maximalAtlas_chart [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] (k : ℕ)
    [Nonempty (JetSpace I I' M N k)] {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) :
    chart I I' k hφ hψ ∈ maximalAtlas 𝓘(ℝ, Model E E' k) ∞ (JetSpace I I' M N k) := by
  rw [maximalAtlas, _root_.mem_maximalAtlas_iff]
  rintro _ ⟨_, φ₂, ψ₂, hφ₂, hψ₂, rfl⟩
  have key : ∀ {φ₁ φ₂ : OpenPartialHomeomorph M H} {ψ₁ ψ₂ : OpenPartialHomeomorph N H'}
      (hφ₁ : φ₁ ∈ maximalAtlas I ∞ M) (hψ₁ : ψ₁ ∈ maximalAtlas I' ∞ N)
      (hφ₂ : φ₂ ∈ maximalAtlas I ∞ M) (hψ₂ : ψ₂ ∈ maximalAtlas I' ∞ N),
      (chart I I' k hφ₁ hψ₁).symm ≫ₕ chart I I' k hφ₂ hψ₂ ∈
        contDiffGroupoid ∞ 𝓘(ℝ, Model E E' k) := by
    intro φ₁ φ₂ ψ₁ ψ₂ hφ₁ hψ₁ hφ₂ hψ₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, range_id, preimage_id, inter_univ] using
        contDiffOn_chart_symm_trans_chart I I' k hφ₁ hψ₁ hφ₂ hψ₂
    · have h := contDiffOn_chart_symm_trans_chart I I' k hφ₂ hψ₂ hφ₁ hψ₁
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, range_id, preimage_id, inter_univ,
        OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.symm_symm] using h
  exact ⟨key hφ hψ _ _, key _ _ hφ hψ⟩

end Manifold.JetSpace
