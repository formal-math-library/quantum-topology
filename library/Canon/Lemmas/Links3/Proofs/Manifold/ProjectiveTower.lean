import Canon.Lemmas.Links3.Proofs.Manifold.GluedAtlas
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.StepLines
import Canon.Published3.Manifold.TautologicalBundle
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# One step of a tower of projective bundles

The proof of the Hodge-Riemann relations gives a complex manifold by charts and a vector bundle on
it by frames in `ℂ^m`, and builds the charts of the bundle of lines from them.  The manifold glued
from these charts is the official projective bundle of the vector bundle that the frames span, and
the tautological lines of the proof are the fibres of the official line bundle.

## Main definitions

* `Published3.Links.ProjectiveTower.bundle`: the vector bundle spanned by a frame.
* `Published3.Links.ProjectiveTower.inclusion`: its inclusion in the trivial bundle `ℂ^m`.

## Main results

* `Published3.Links.ProjectiveTower.existsUnique_diffeomorph`: the projective bundle.
* `Published3.Links.ProjectiveTower.exists_mem_pretrivializationAtlas`: its tautological line
  bundle.
-/

open HodgeRiemann HodgeRiemann.ChartAtlas HodgeRiemann.ChartAtlas.ProjectiveFrame
open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ProjectiveTower

open GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m] {r : ℕ}

/-- The space glued from the charts is a complex manifold. -/
instance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (Space X) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
  exact ((X.holomorphic σ τ).congr fun z hz => chart_param_of_mem hz).mono
    (inter_subset_left.trans chart_symm_trans_source.subset)

variable (F : ProjectiveFrame X m r)

/-! ### The vector bundle spanned by a frame -/

/-- The vectors of the frame of a chart lie in the span of the frame of every other chart. -/
theorem vec_mem_range {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) (k : Fin (r + 1)) :
    F.vec σ z k ∈ LinearMap.range (F.combine τ (X.trans σ τ z)) := by
  refine F.range_combine_le hz ⟨Pi.single k 1, ?_⟩
  rw [combine, Fintype.linearCombination_apply_single, one_smul]

/-- The change of the coefficients from the frame of the chart `σ` to that of `τ`. -/
def coeffChange (σ τ : ι) (z : Fin d → ℂ) : (Fin (r + 1) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ) :=
  ∑ k, (ContinuousLinearMap.proj k).smulRight (F.coeff τ (X.trans σ τ z) (F.vec σ z k))

theorem combine_coeffChange {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ)
    (c : Fin (r + 1) → ℂ) :
    F.combine τ (X.trans σ τ z) (coeffChange F σ τ z c) = F.combine σ z c := by
  simp only [coeffChange, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, map_sum, map_smul, F.combine_apply σ z c]
  exact Finset.sum_congr rfl fun k _ => congrArg (c k • ·) (F.combine_coeff (vec_mem_range F hz k))

theorem contMDiffOn_coeffChange (σ τ : ι) :
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, (Fin (r + 1) → ℂ) →L[ℂ] (Fin (r + 1) → ℂ)) ∞
      (fun x => coeffChange F σ τ (chart X σ x)) ((chart X σ).source ∩ (chart X τ).source) := by
  have h : ContDiffOn ℂ ∞ (coeffChange F σ τ) (X.dom σ τ) := fun z hz => by
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.sum fun k _ => contDiffAt_const.smulRight ?_)
    refine F.contDiffAt_coeff ((X.holomorphic σ τ).contDiffAt ((X.isOpen_dom σ τ).mem_nhds hz))
      (F.contDiff_vec σ k).contDiffAt ?_
    filter_upwards [(X.isOpen_dom σ τ).mem_nhds hz] with y hy
    exact vec_mem_range F hy k
  refine h.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas chart_mem_atlas)).mono inter_subset_left) ?_
  rintro _ ⟨⟨z, -, rfl⟩, z', -, hz'⟩
  rw [mem_preimage, chart_param]
  exact (param_eq_param.1 hz'.symm).1

/-- The vector bundle that a frame spans. -/
def bundle : VectorBundleCore ℂ (Space X) (Fin (r + 1) → ℂ) ι where
  baseSet σ := (chart X σ).source
  isOpen_baseSet σ := (chart X σ).open_source
  indexAt := index
  mem_baseSet_at := mem_chart_source (Fin d → ℂ)
  coordChange σ τ x := coeffChange F σ τ (chart X σ x)
  coordChange_self := by
    rintro σ _ ⟨z, -, rfl⟩ c
    have h := combine_coeffChange F (σ := σ) (τ := σ) (z := z) (by rw [X.dom_self]; trivial) c
    rw [X.trans_self] at h
    exact (congrArg (coeffChange F σ σ · c) chart_param).trans (F.injective_combine σ z h)
  continuousOn_coordChange σ τ := (contMDiffOn_coeffChange F σ τ).continuousOn
  coordChange_comp := by
    rintro σ τ υ _ ⟨⟨⟨z, -, rfl⟩, z', -, hz'⟩, z'', -, hz''⟩ c
    obtain ⟨h1, rfl⟩ := param_eq_param.1 hz'.symm
    obtain ⟨h2, rfl⟩ := param_eq_param.1 hz''.symm
    have h3 := X.cocycle σ τ υ z h1 h2
    have h4 : chart X τ (param X σ z) = X.trans σ τ z := chart_param_of_mem h1
    change coeffChange F τ υ (chart X τ (param X σ z))
      (coeffChange F σ τ (chart X σ (param X σ z)) c) =
        coeffChange F σ υ (chart X σ (param X σ z)) c
    rw [h4, chart_param]
    refine F.injective_combine υ (X.trans σ υ z) ?_
    rw [combine_coeffChange F h2, ← h3.2, combine_coeffChange F h3.1, combine_coeffChange F h1]

instance : (bundle F).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ∞ := ⟨contMDiffOn_coeffChange F⟩

instance (σ : ι) : MemTrivializationAtlas ((bundle F).localTriv σ) := ⟨⟨σ, rfl⟩⟩

/-- The inclusion of a fibre of the bundle in `ℂ^m`. -/
def inclusion (x : Space X) : (bundle F).Fiber x →ₗ[ℂ] (m → ℂ) :=
  F.combine (index x) (chart X (index x) x)

theorem injective_inclusion (x : Space X) : Function.Injective (inclusion F x) :=
  F.injective_combine _ _

/-- The trivialisation of the chart `σ` gives the coefficients in the frame of `σ`. -/
theorem inclusion_symm (σ : ι) (z : Fin d → ℂ) (c : Fin (r + 1) → ℂ) :
    inclusion F (param X σ z)
      ((ProjectiveBundle.fibreEquiv ((bundle F).localTriv σ) (param X σ z)).symm c) =
      F.combine σ z c := by
  have hσ : param X σ z ∈ ((bundle F).localTriv σ).baseSet := ⟨z, trivial, rfl⟩
  have h : z ∈ X.dom σ (index (param X σ z)) := mem_dom_index
  rw [ProjectiveBundle.fibreEquiv, dif_pos hσ]
  refine (congrArg (inclusion F (param X σ z)) ((bundle F).localTriv_symm_apply σ hσ c)).trans ?_
  change F.combine _ (chart X (index (param X σ z)) (param X σ z))
    (coeffChange F σ (index (param X σ z)) (chart X σ (param X σ z)) c) = _
  rw [chart_param_of_mem h, chart_param, combine_coeffChange F h]

/-- The fibres of the bundle are the spaces that the frame spans. -/
theorem range_inclusion (σ : ι) (z : Fin d → ℂ) :
    LinearMap.range (inclusion F (param X σ z)) = Submodule.span ℂ (range (F.vec σ z)) := by
  rw [← Fintype.range_linearCombination]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨ProjectiveBundle.fibreEquiv ((bundle F).localTriv σ) (param X σ z) v, ?_⟩
    refine (inclusion_symm F σ z _).symm.trans (congrArg _ ?_)
    exact LinearEquiv.symm_apply_apply _ v
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, inclusion_symm F σ z c⟩

/-! ### The points of the projective bundle -/

/-- The point of the official bundle that the chart `p` gives to the coordinates `w`. -/
def point (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) : ProjectiveBundle ℂ r (bundle F).Fiber :=
  ProjectiveBundle.lineAt ((bundle F).localTriv p.1) p.2 (param X p.1 (baseProj d r w))
    (fibreProj d r w)

/-- The line of a point is that of the proofs. -/
theorem map_tautologicalLine_point (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    (point F p w).tautologicalLine.map (inclusion F (point F p w).proj) =
      Submodule.span ℂ {F.line p w} := by
  change (Projectivization.mk ℂ _ _).submodule.map (inclusion F (param X p.1 _)) = _
  rw [Projectivization.submodule_mk, Submodule.map_span, image_singleton, inclusion_symm]
  rfl

/-- A point of the official bundle is given by its base point and its line in `ℂ^m`. -/
theorem ext_map {p q : ProjectiveBundle ℂ r (bundle F).Fiber} (h : p.proj = q.proj)
    (hl : p.tautologicalLine.map (inclusion F p.proj) =
      q.tautologicalLine.map (inclusion F q.proj)) : p = q := by
  obtain ⟨x, l⟩ := p
  obtain ⟨y, l'⟩ := q
  obtain rfl : x = y := h
  exact congrArg _ (Projectivization.submodule_injective
    (Submodule.map_injective_of_injective (injective_inclusion F x) hl))

/-- Coordinates in two charts give the same point as the transition of the proofs says. -/
theorem point_eq_point {p q : ι × Fin (r + 1)} {w w' : Fin (d + r) → ℂ} :
    point F p w = point F q w' ↔ w ∈ F.step.dom p q ∧ F.step.trans p q w = w' := by
  constructor
  · intro h
    obtain ⟨hb, hb'⟩ := param_eq_param.1 (congrArg ProjectiveBundle.proj h)
    have hl := map_tautologicalLine_point F q w'
    rw [← h, map_tautologicalLine_point] at hl
    have hm : F.line q w' ∈ Submodule.span ℂ {F.line p w} :=
      hl.symm ▸ Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    exact F.stepTrans_eq hb hb'.symm ha.symm
  · rintro ⟨hw, rfl⟩
    refine ext_map F (param_eq_param.2 ⟨hw.1, (F.baseProj_stepTrans p q w).symm⟩) ?_
    rw [map_tautologicalLine_point, map_tautologicalLine_point]
    refine Eq.trans ?_ (congrArg (fun v => Submodule.span ℂ {v}) (F.line_stepTrans hw)).symm
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hw.2)) _).symm

/-- The points with coordinates in the chart `p`. -/
theorem range_point (p : ι × Fin (r + 1)) : range (point F p) =
    (ProjectiveBundle.chart ((bundle F).localTriv p.1) p.2).source := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    exact (ProjectiveBundle.chart ((bundle F).localTriv p.1) p.2).map_target
      (x := (param X p.1 (baseProj d r w), fibreProj d r w)) ⟨_, trivial, rfl⟩
  · rintro ⟨⟨z, -, hz⟩, hj⟩
    refine ⟨Fin.append z (ProjectiveBundle.affineCoord p.2
      (ProjectiveBundle.vector ((bundle F).localTriv p.1) q)), ?_⟩
    rw [point, baseProj_append, fibreProj_append]
    refine Eq.trans ?_ (ProjectiveBundle.lineAt_affineCoord hj)
    congr 1

/-- Every point of the official bundle has coordinates. -/
theorem exists_point (q : ProjectiveBundle ℂ r (bundle F).Fiber) : ∃ p w, point F p w = q := by
  obtain ⟨σ, z, hz⟩ := exists_param q.proj
  obtain ⟨j, hj⟩ := ProjectiveBundle.exists_vector_ne_zero ((bundle F).localTriv σ) q
  exact ⟨(σ, j), (range_point F (σ, j)).superset ⟨⟨z, trivial, hz⟩, hj⟩⟩

/-- The vector of the proofs is the one of the official line whose pivot coordinate is `1`. -/
theorem inclusion_frame (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    inclusion F (point F p w).proj
      (ProjectiveBundle.frame ((bundle F).localTriv p.1) p.2 (point F p w)) = F.line p w := by
  set e := (bundle F).localTriv p.1
  set v := (ProjectiveBundle.fibreEquiv e (param X p.1 (baseProj d r w))).symm
    (ProjectiveBundle.affineVector p.2 (fibreProj d r w))
  have hv : v ∈ (point F p w).tautologicalLine := by
    change v ∈ (Projectivization.mk ℂ v _).submodule
    rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self v
  have h1 : ProjectiveBundle.lineCoord e p.2 (point F p w) ⟨v, hv⟩ = 1 :=
    (congrFun (LinearEquiv.apply_symm_apply _ _) p.2).trans
      (ProjectiveBundle.affineVector_same p.2 _)
  have h2 := ProjectiveBundle.lineCoord_smul_frame
    ((range_point F p).subset (mem_range_self w)).2 ⟨v, hv⟩
  rw [h1, one_smul] at h2
  rw [h2]
  exact inclusion_symm F p.1 _ _

/-! ### The projective bundle as a complex manifold -/

/-- The chart of the official bundle that belongs to the chart `p`. -/
def officialChart (p : ι × Fin (r + 1)) : OpenPartialHomeomorph
    (ProjectiveBundle ℂ r (bundle F).Fiber) (ModelProd (Fin d → ℂ) (Fin r → ℂ)) :=
  ((ProjectiveBundle.chartedSpaceCore ℂ r (bundle F).Fiber).openPartialHomeomorph
    (ProjectiveBundle.chart ((bundle F).localTriv p.1) p.2) ⟨_, inferInstance, _, rfl⟩).trans
      ((chart X p.1).prod (.refl (Fin r → ℂ)))

theorem officialChart_mem_atlas (p : ι × Fin (r + 1)) : officialChart F p ∈
    atlas (ModelProd (Fin d → ℂ) (Fin r → ℂ)) (ProjectiveBundle ℂ r (bundle F).Fiber) := by
  refine ⟨_, ?_, _, ⟨_, chart_mem_atlas, _, rfl, rfl⟩, rfl⟩
  exact mem_iUnion₂.2 ⟨_, ⟨_, inferInstance, _, rfl⟩, rfl⟩

/-- The coordinates of the base and those of the fibre. -/
def split (d r : ℕ) (w : Fin (d + r) → ℂ) : ModelProd (Fin d → ℂ) (Fin r → ℂ) :=
  (baseProj d r w, fibreProj d r w)

theorem split_append (y : ModelProd (Fin d → ℂ) (Fin r → ℂ)) :
    split d r (Fin.append y.1 y.2) = y :=
  Prod.ext (baseProj_append _ _) (fibreProj_append _ _)

theorem contMDiff_split : ContMDiff 𝓘(ℂ, Fin (d + r) → ℂ)
    (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin r → ℂ)) ∞ (split d r) := by
  have h := ((baseProj d r).prod (fibreProj d r)).contMDiff (n := ∞)
  rw [modelWithCornersSelf_prod] at h
  exact h

theorem contMDiff_append : ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin r → ℂ))
    𝓘(ℂ, Fin (d + r) → ℂ) ∞ fun y : ModelProd (Fin d → ℂ) (Fin r → ℂ) => Fin.append y.1 y.2 := by
  have h : ContDiff ℂ ∞ fun y : (Fin d → ℂ) × (Fin r → ℂ) => Fin.append y.1 y.2 := by
    refine contDiff_pi.2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · simp only [Fin.append_right]
      fun_prop
  have h' := h.contMDiff
  rw [modelWithCornersSelf_prod] at h'
  exact h'

theorem mem_officialChart_target (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    split d r w ∈ (officialChart F p).target :=
  ⟨⟨trivial, trivial⟩, ⟨_, trivial, rfl⟩⟩

/-- The map from the glued space of the proofs to the official bundle. -/
def toOfficial : Space F.step ≃ ProjectiveBundle ℂ r (bundle F).Fiber :=
  .ofBijective (fun x => point F (index x) (chart F.step (index x) x)) <| by
    constructor
    · intro x y h
      rw [← chart_symm_index (x := x), ← chart_symm_index (x := y)]
      exact param_eq_param.2 ((point_eq_point F).1 h)
    · intro q
      obtain ⟨p, w, rfl⟩ := exists_point F q
      exact ⟨param F.step p w, (point_eq_point F).2 (param_eq_param.1 chart_symm_index)⟩

theorem toOfficial_param (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    toOfficial F (param F.step p w) = point F p w :=
  (point_eq_point F).2 (param_eq_param.1 chart_symm_index)

theorem contMDiff_toOfficial : ContMDiff 𝓘(ℂ, Fin (d + r) → ℂ)
    (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin r → ℂ)) ∞ (toOfficial F) := by
  intro x
  obtain ⟨p, w, rfl⟩ := exists_param x
  have h1 := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Fin (d + r) → ℂ)) (n := ∞)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas (X := F.step) (σ := p)))
  have h2 := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin r → ℂ))
    (n := ∞) (IsManifold.subset_maximalAtlas (officialChart_mem_atlas F p))
  have hs : (chart F.step p).source ∈ nhds (param F.step p w) :=
    (chart F.step p).open_source.mem_nhds ⟨w, trivial, rfl⟩
  refine ContMDiffOn.contMDiffAt (ContMDiffOn.congr (h2.comp (contMDiff_split.comp_contMDiffOn h1)
    fun y _ => mem_officialChart_target F p _) ?_) hs
  rintro _ ⟨w, -, rfl⟩
  rw [toOfficial_param]
  exact congrArg (point F p) chart_param.symm

theorem contMDiff_toOfficial_symm : ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin r → ℂ))
    𝓘(ℂ, Fin (d + r) → ℂ) ∞ (toOfficial F).symm := by
  intro q
  obtain ⟨p, w, rfl⟩ := exists_point F q
  have h1 := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, Fin (d + r) → ℂ)) (n := ∞)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas (X := F.step) (σ := p)))
  have h2 := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin r → ℂ))
    (n := ∞) (IsManifold.subset_maximalAtlas (officialChart_mem_atlas F p))
  have hs : (officialChart F p).source ∈ nhds (point F p w) :=
    (officialChart F p).open_source.mem_nhds
      ((officialChart F p).map_target (mem_officialChart_target F p w))
  refine ContMDiffOn.contMDiffAt (ContMDiffOn.congr (h1.comp (contMDiff_append.comp_contMDiffOn h2)
    fun y _ => trivial) fun y hy => ?_) hs
  rw [Equiv.symm_apply_eq]
  exact ((toOfficial_param F p _).trans ((congrArg (officialChart F p).symm
    (split_append (officialChart F p y))).trans ((officialChart F p).left_inv hy))).symm

/-- The biholomorphic map from the glued space of the proofs to the official bundle. -/
def diffeomorph : Space F.step ≃ₘ^∞⟮𝓘(ℂ, Fin (d + r) → ℂ), 𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin r → ℂ)⟯
    ProjectiveBundle ℂ r (bundle F).Fiber :=
  ⟨toOfficial F, contMDiff_toOfficial F, contMDiff_toOfficial_symm F⟩

theorem diffeomorph_param (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    diffeomorph F (param F.step p w) = point F p w :=
  toOfficial_param F p w

/-- **The projective bundle of a frame.** There is exactly one biholomorphic map from the manifold
glued from the charts of the proofs to the official projective bundle that keeps the base point and
the line in `ℂ^m`. -/
theorem existsUnique_diffeomorph :
    ∃! Φ : Space F.step ≃ₘ^∞⟮𝓘(ℂ, Fin (d + r) → ℂ), 𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin r → ℂ)⟯
        ProjectiveBundle ℂ r (bundle F).Fiber,
      ∀ p w, (Φ (param F.step p w)).proj = param X p.1 (baseProj d r w) ∧
        (Φ (param F.step p w)).tautologicalLine.map (inclusion F _) =
          Submodule.span ℂ {F.tautological.vec p w} := by
  refine ⟨diffeomorph F, fun p w => ?_, fun Φ hΦ => Diffeomorph.ext fun x => ?_⟩
  · rw [diffeomorph_param]
    exact ⟨rfl, map_tautologicalLine_point F p w⟩
  · obtain ⟨p, w, rfl⟩ := exists_param x
    refine Eq.trans ?_ (diffeomorph_param F p w).symm
    exact ext_map F (hΦ p w).1 ((hΦ p w).2.trans (map_tautologicalLine_point F p w).symm)

/-- **The tautological line bundle of a frame.** The vectors of the proofs over a chart are the
frame of a trivialisation of the official tautological line bundle over the same points. -/
theorem exists_mem_pretrivializationAtlas (p : ι × Fin (r + 1)) :
    ∃ τ ∈ (tautologicalBundle ℂ r (bundle F).Fiber).pretrivializationAtlas,
      τ.baseSet = range (fun w => diffeomorph F (param F.step p w)) ∧ ∀ w c,
        inclusion F (diffeomorph F (param F.step p w)).proj
          (τ.symm (diffeomorph F (param F.step p w)) c) = c • F.tautological.vec p w := by
  refine ⟨_, ⟨(bundle F).localTriv p.1, inferInstance, p.2, rfl⟩, ?_, fun w c => ?_⟩
  · simp only [diffeomorph_param]
    exact (range_point F p).symm
  · rw [diffeomorph_param]
    have h : (ProjectiveBundle.lineTriv ((bundle F).localTriv p.1) p.2).symm (point F p w) c =
        c • ProjectiveBundle.frame ((bundle F).localTriv p.1) p.2 (point F p w) :=
      (Pretrivialization.symm_apply _ ((range_point F p).subset (mem_range_self w)) c).trans
        (cast_eq _ _)
    rw [h]
    exact (map_smul _ c _).trans (congrArg (c • ·) (inclusion_frame F p w))

end Published3.Links.ProjectiveTower
