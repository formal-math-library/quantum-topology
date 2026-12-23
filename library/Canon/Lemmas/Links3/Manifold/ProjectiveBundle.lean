import Canon.Published3.Manifold.ProjectiveBundle
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth maps to and from a projective bundle

* `Published3.ProjectiveBundle.contMDiff_proj`: the projection to the base is smooth.
* `Published3.ProjectiveBundle.contMDiffAt_mk`: the line through a vector depends smoothly on the
  vector.
* `Published3.ProjectiveBundle.isOpenMap_proj`: the projection to the base is open.
* `Published3.ProjectiveBundle.t2Space`: the projective bundle over a Hausdorff space is Hausdorff.
-/

open Bundle Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace Published3.ProjectiveBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {r : ℕ} {B : Type*} [TopologicalSpace B]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [TopologicalSpace (TotalSpace (Fin (r + 1) → 𝕜) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (Fin (r + 1) → 𝕜) E] [VectorBundle 𝕜 (Fin (r + 1) → 𝕜) E]
  {HB : Type*} [TopologicalSpace HB] [ChartedSpace HB B]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {I : ModelWithCorners 𝕜 EB HB} {n : ℕ∞ω}
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {I' : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A map to the projective bundle is smooth if it is so in the preferred chart. -/
theorem contMDiffAt_of_chartAt {f : M → ProjectiveBundle 𝕜 r E} {x : M} (hf : ContinuousAt f x)
    (h : ContMDiffAt I' (I.prod 𝓘(𝕜, Fin r → 𝕜)) n (chartAt (B × (Fin r → 𝕜)) (f x) ∘ f) x) :
    ContMDiffAt I' (I.prod 𝓘(𝕜, Fin r → 𝕜)) n f x :=
  contMDiffAt_iff_target.2 ⟨hf, ContMDiffAt.comp (f := chartAt (B × (Fin r → 𝕜)) (f x) ∘ f)
    (g := extChartAt (I.prod 𝓘(𝕜, Fin r → 𝕜)) (chartAt (B × (Fin r → 𝕜)) (f x) (f x))) x
    contMDiffAt_extChartAt h⟩

/-- A smooth function of the coordinates in the preferred chart is smooth. -/
theorem contMDiffAt_comp_chartAt {f : B × (Fin r → 𝕜) → M} {p : ProjectiveBundle 𝕜 r E}
    (h : ContMDiffAt (I.prod 𝓘(𝕜, Fin r → 𝕜)) I' n f (chartAt (B × (Fin r → 𝕜)) p p)) :
    ContMDiffAt (I.prod 𝓘(𝕜, Fin r → 𝕜)) I' n (f ∘ chartAt (B × (Fin r → 𝕜)) p) p := by
  rw [contMDiffAt_iff] at h ⊢
  have hp := mem_chart_source (B × (Fin r → 𝕜)) p
  have hz : ∀ᶠ y in nhds (extChartAt (I.prod 𝓘(𝕜, Fin r → 𝕜)) (chartAt (B × (Fin r → 𝕜)) p p)
      (chartAt (B × (Fin r → 𝕜)) p p)), (extChartAt (I.prod 𝓘(𝕜, Fin r → 𝕜))
        (chartAt (B × (Fin r → 𝕜)) p p)).symm y ∈ (chartAt (B × (Fin r → 𝕜)) p).target :=
    (continuousAt_extChartAt_symm _).preimage_mem_nhds (by
      rw [extChartAt_to_inv]
      exact (chartAt (B × (Fin r → 𝕜)) p).open_target.mem_nhds
        ((chartAt (B × (Fin r → 𝕜)) p).map_source hp))
  have key (y) (hy : (extChartAt (I.prod 𝓘(𝕜, Fin r → 𝕜)) (chartAt (B × (Fin r → 𝕜)) p p)).symm y ∈
      (chartAt (B × (Fin r → 𝕜)) p).target) := congrArg
    (fun z => extChartAt I' (f (chartAt (B × (Fin r → 𝕜)) p p)) (f z))
    ((chartAt (B × (Fin r → 𝕜)) p).right_inv hy)
  exact ⟨h.1.comp ((chartAt (B × (Fin r → 𝕜)) p).continuousAt hp), h.2.congr_of_eventuallyEq
    ((hz.filter_mono nhdsWithin_le_nhds).mono key) (key _ hz.self_of_nhds)⟩

/-- The projection to the base is smooth. -/
theorem contMDiff_proj :
    ContMDiff (I.prod 𝓘(𝕜, Fin r → 𝕜)) I n (proj : ProjectiveBundle 𝕜 r E → B) := fun _ =>
  contMDiffAt_comp_chartAt (f := Prod.fst) contMDiffAt_fst

/-- The coordinates of the line through a vector are those of the vector, up to a factor. -/
theorem exists_vector_mk (e : Trivialization (Fin (r + 1) → 𝕜) (π (Fin (r + 1) → 𝕜) E))
    [MemTrivializationAtlas e] {x : B} (hx : x ∈ e.baseSet) {v : E x} (hv : v ≠ 0) :
    ∃ a : 𝕜, a ≠ 0 ∧ vector e (mk x (Projectivization.mk 𝕜 v hv)) = a • (e ⟨x, v⟩).2 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 v hv
  exact ⟨a, a.ne_zero, by
    rw [vector_mk, ← ha, Units.smul_def, map_smul, fibreEquiv, dif_pos hx,
      Trivialization.linearEquivAt_apply]⟩

/-- The line through a vector `v m ≠ 0` of the bundle that depends smoothly on `m` is a smooth
function of `m`. -/
theorem contMDiffAt_mk {v : M → TotalSpace (Fin (r + 1) → 𝕜) E} (hv : ∀ m, (v m).2 ≠ 0) {m : M}
    (h : ContMDiffAt I' (I.prod 𝓘(𝕜, Fin (r + 1) → 𝕜)) n v m) :
    ContMDiffAt I' (I.prod 𝓘(𝕜, Fin r → 𝕜)) n
      (fun y => (mk (v y).proj (Projectivization.mk 𝕜 (v y).2 (hv y)) : ProjectiveBundle 𝕜 r E))
      m := by
  set f := fun y =>
    (mk (v y).proj (Projectivization.mk 𝕜 (v y).2 (hv y)) : ProjectiveBundle 𝕜 r E)
  set e := trivializationAt (Fin (r + 1) → 𝕜) E (v m).proj
  set j := (exists_vector_ne_zero e (f m)).choose with hj
  have hj0 : vector e (f m) j ≠ 0 := (exists_vector_ne_zero e (f m)).choose_spec
  set w := fun y => (e (v y)).2
  obtain ⟨hb, hw⟩ : ContMDiffAt I' I n (fun y => (v y).proj) m ∧
    ContMDiffAt I' 𝓘(𝕜, Fin (r + 1) → 𝕜) n w m := contMDiffAt_totalSpace.1 h
  have hm : (v m).proj ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hwm : w m j ≠ 0 := by
    obtain ⟨a, ha, h1⟩ := exists_vector_mk e hm (hv m)
    rw [h1] at hj0
    exact right_ne_zero_of_mul hj0
  have hnear : ∀ᶠ y in nhds m, (v y).proj ∈ e.baseSet ∧ w y j ≠ 0 :=
    (hb.continuousAt.eventually (e.open_baseSet.eventually_mem hm)).and
      (((continuous_apply j).continuousAt.comp hw.continuousAt).eventually_ne hwm)
  have hchart : ∀ᶠ y in nhds m, f y ∈ (chartAt (B × (Fin r → 𝕜)) (f m)).source ∧
      chartAt (B × (Fin r → 𝕜)) (f m) (f y) = ((v y).proj, affineCoord j (w y)) := by
    filter_upwards [hnear] with y hy
    obtain ⟨a, ha, h1⟩ := exists_vector_mk e hy.1 (hv y)
    exact ⟨⟨hy.1, (congrFun h1 j).trans_ne (mul_ne_zero ha hy.2)⟩, Prod.ext rfl
      ((congrArg (affineCoord j) h1).trans (affineCoord_smul j ha _))⟩
  have hcoord : ContMDiffAt I' (I.prod 𝓘(𝕜, Fin r → 𝕜)) n
      (fun y => ((v y).proj, affineCoord j (w y))) m :=
    hb.prodMk (((contDiffOn_affineCoord n j).contDiffAt
      ((isOpen_compl_singleton.preimage (continuous_apply j)).mem_nhds hwm)).contMDiffAt.comp m hw)
  refine contMDiffAt_of_chartAt ?_ (hcoord.congr_of_eventuallyEq (hchart.mono fun y hy => hy.2))
  refine ContinuousAt.congr
    (f := fun y => (chartAt (B × (Fin r → 𝕜)) (f m)).symm ((v y).proj, affineCoord j (w y)))
    ?_ (hchart.mono fun y hy => ?_)
  · have h1 := hchart.self_of_nhds
    exact ((chartAt (B × (Fin r → 𝕜)) (f m)).continuousAt_symm
      (h1.2 ▸ (chartAt (B × (Fin r → 𝕜)) (f m)).map_source h1.1)).comp hcoord.continuousAt
  · exact (congrArg (chartAt (B × (Fin r → 𝕜)) (f m)).symm hy.2.symm).trans
      ((chartAt (B × (Fin r → 𝕜)) (f m)).left_inv hy.1)

variable (e : Trivialization (Fin (r + 1) → 𝕜) (π (Fin (r + 1) → 𝕜) E)) [MemTrivializationAtlas e]
  (j k : Fin (r + 1))

/-- The chart of a trivialisation and an index is a homeomorphism. -/
def chartHomeo : OpenPartialHomeomorph (ProjectiveBundle 𝕜 r E) (B × (Fin r → 𝕜)) :=
  (chartedSpaceCore 𝕜 r E).openPartialHomeomorph (chart e j) ⟨e, inferInstance, j, rfl⟩

/-- The charts are smooth. -/
theorem contMDiffOn_chart [ContMDiffVectorBundle n (Fin (r + 1) → 𝕜) E I] :
    ContMDiffOn (I.prod 𝓘(𝕜, Fin r → 𝕜)) (I.prod 𝓘(𝕜, Fin r → 𝕜)) n (chart e j)
      (chart e j).source := fun p hp => by
  set e' := trivializationAt (Fin (r + 1) → 𝕜) E p.proj
  set k := (exists_vector_ne_zero e' p).choose
  have hp' : p ∈ (chart e' k).source := mem_chart_source (B × (Fin r → 𝕜)) p
  have h : ContMDiffAt (I.prod 𝓘(𝕜, Fin r → 𝕜)) (I.prod 𝓘(𝕜, Fin r → 𝕜)) n
      ((chart e' k).symm.trans (chart e j)) (chart e' k p) := by
    refine (contMDiffOn_chart_trans e' e k j I n).contMDiffAt
      (((chartedSpaceCore 𝕜 r E).open_source _ _ ⟨e', inferInstance, k, rfl⟩
        ⟨e, inferInstance, j, rfl⟩).mem_nhds ⟨(chart e' k).map_source hp', ?_⟩)
    change (chart e' k).symm (chart e' k p) ∈ (chart e j).source
    rwa [(chart e' k).left_inv hp']
  refine ((contMDiffAt_comp_chartAt h).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(isOpen_chart_source e' k).mem_nhds hp'] with q hq
  exact congrArg (chart e j) ((chart e' k).left_inv hq).symm

theorem continuous_proj : Continuous (proj : ProjectiveBundle 𝕜 r E → B) :=
  continuous_iff_continuousAt.2 fun p => continuous_fst.continuousAt.comp
    ((chartAt (B × (Fin r → 𝕜)) p).continuousAt (mem_chart_source _ p))

theorem isOpenMap_proj : IsOpenMap (proj : ProjectiveBundle 𝕜 r E → B) :=
  IsOpenMap.of_nhds_le fun p => by
    have h := (chartAt (B × (Fin r → 𝕜)) p).map_nhds_eq (mem_chart_source _ p)
    have h1 : Filter.map Prod.fst (nhds (chartAt (B × (Fin r → 𝕜)) p p)) = nhds p.proj :=
      map_fst_nhds _
    rw [← h1, ← h, Filter.map_map]
    exact le_of_eq rfl

/-- The points at which the `k`-th coordinate is smaller than the `j`-th one. -/
theorem isOpen_norm_lt :
    IsOpen {p : ProjectiveBundle 𝕜 r E | p.proj ∈ e.baseSet ∧ ‖vector e p k‖ < ‖vector e p j‖} := by
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
  · simp
  have h := (chartHomeo e j).isOpen_inter_preimage (s := {y | ‖y.2 i‖ < 1})
    (isOpen_lt (by fun_prop) continuous_const)
  convert h using 1
  ext p
  have key (h0 : vector e p j ≠ 0) : ‖vector e p (j.succAbove i)‖ < ‖vector e p j‖ ↔
      ‖vector e p (j.succAbove i) / vector e p j‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
  exact ⟨fun h => ⟨⟨h.1, norm_pos_iff.1 ((norm_nonneg _).trans_lt h.2)⟩,
    (key (norm_pos_iff.1 ((norm_nonneg _).trans_lt h.2))).1 h.2⟩,
    fun h => ⟨h.1.1, (key h.1.2).2 h.2⟩⟩

/-- Two points of one chart have disjoint neighbourhoods. -/
theorem separated_of_mem_chart [T2Space B] {p q : ProjectiveBundle 𝕜 r E} (hpq : p ≠ q)
    (hp : p ∈ (chart e j).source) (hq : q ∈ (chart e j).source) :
    ∃ u v : Set (ProjectiveBundle 𝕜 r E), IsOpen u ∧ IsOpen v ∧ p ∈ u ∧ q ∈ v ∧ Disjoint u v := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := t2_separation ((chart e j).injOn.ne hp hq hpq)
  exact ⟨_, _, (chartHomeo e j).isOpen_inter_preimage hu, (chartHomeo e j).isOpen_inter_preimage hv,
    ⟨hp, h1⟩, ⟨hq, h2⟩, (h3.preimage _).mono inter_subset_right inter_subset_right⟩

/-- The projective bundle over a Hausdorff space is Hausdorff. -/
theorem t2Space [T2Space B] : T2Space (ProjectiveBundle 𝕜 r E) := ⟨fun p q hpq => by
  by_cases hx : p.proj = q.proj
  swap
  · exact separated_by_continuous continuous_proj hx
  set e := trivializationAt (Fin (r + 1) → 𝕜) E p.proj
  have hp : p.proj ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hq : q.proj ∈ e.baseSet := hx ▸ hp
  obtain ⟨j, hj⟩ := exists_vector_ne_zero e p
  obtain ⟨k, hk⟩ := exists_vector_ne_zero e q
  by_cases h1 : vector e p k = 0
  swap
  · exact separated_of_mem_chart e k hpq ⟨hp, h1⟩ ⟨hq, hk⟩
  by_cases h2 : vector e q j = 0
  swap
  · exact separated_of_mem_chart e j hpq ⟨hp, hj⟩ ⟨hq, h2⟩
  refine ⟨_, _, isOpen_norm_lt e j k, isOpen_norm_lt e k j, ⟨hp, ?_⟩, ⟨hq, ?_⟩, ?_⟩
  · rw [h1, norm_zero]
    exact norm_pos_iff.2 hj
  · rw [h2, norm_zero]
    exact norm_pos_iff.2 hk
  · exact Set.disjoint_left.2 fun x hx hy => lt_asymm hx.2 hy.2⟩

end Published3.ProjectiveBundle
