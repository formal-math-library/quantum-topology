/-
Orbifolds have metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.MoveClass
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.PullInner
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Orthonormal
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Metrics on orbifolds

An inner product near a point of the manifold over an orbifold is summed over the moves which map a
neighbourhood to itself.  A partition of unity gives a metric on the orbifold.

## Main result

* `FurtherProofs.Orbifold.exists_metricFrame`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {y : Cover I X}

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Set (Cover I X)}
  {s : Finset (Move I X)} {f : Cover I X → V}
  {φ ψ : OpenPartialHomeomorph (Cover I X) (Cover I X)}

/-- The inner products of the derivatives of `f` after `φ` and a move, summed over the moves `s`. -/
private def sumForm (s : Finset (Move I X)) (f : Cover I X → V) (φ : Cover I X → Cover I X)
    (y : Cover I X) : LinearMap.BilinForm ℝ (TangentSpace I y) :=
  ∑ m ∈ s, pullInner I (f ∘ move m ∘ φ) y

private theorem sumForm_apply (φ : Cover I X → Cover I X) (u v : TangentSpace I y) :
    sumForm s f φ y u v = ∑ m ∈ s, pullInner I (f ∘ move m ∘ φ) y u v := by
  simp [sumForm]

/-- At regular points the sum does not depend on the map. -/
private theorem sumForm_eq_of_regular (hW : IsUniformized W s)
    (hφ : IsMove I (proj : Cover I X → X) φ) (hψ : IsMove I (proj : Cover I X → X) ψ)
    (hy : y ∈ regular) (h1 : y ∈ φ.source) (h2 : φ y ∈ W) (h3 : y ∈ ψ.source) (h4 : ψ y ∈ W) :
    sumForm s f φ y = sumForm s f ψ y := by
  classical
  let G (v : Cover I X) : LinearMap.BilinForm ℝ (TangentSpace I y) :=
    if h : proj y = proj v then pullInner I (f ∘ (exists_between h).choose) y else 0
  have key {φ : OpenPartialHomeomorph (Cover I X) (Cover I X)}
      (hφ : IsMove I (proj : Cover I X → X) φ) (h1 : y ∈ φ.source) (h2 : φ y ∈ W) :
      sumForm s f φ y = ∑ᶠ v ∈ W ∩ proj ⁻¹' {proj y}, G v := by
    have hr : φ y ∈ regular := by
      rw [← lift_mem_regular_iff, hφ.proj_apply h1, lift_mem_regular_iff]
      exact hy
    have h3 : W ∩ proj ⁻¹' {proj y} = ((fun m => move m (φ y)) '' s : Set (Cover I X)) := by
      rw [← hφ.proj_apply h1]
      refine (hW.surjOn h2).antisymm ?_
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨hW.mapsTo hm h2, proj_move m (hW.subset_source hm h2)⟩
    rw [h3, finsum_mem_image (hW.injOn h2 hr), finsum_mem_coe_finset]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := hW.subset_source hm h2
    have h4 : proj y = proj (move m (φ y)) := by rw [proj_move m hm', hφ.proj_apply h1]
    obtain ⟨h5, h6, h7, h8⟩ := (exists_between h4).choose_spec
    have h9 : G (move m (φ y)) = pullInner I (f ∘ (exists_between h4).choose) y := dif_pos h4
    rw [h9]
    refine pullInner_congr ((eventuallyEq_of_proj ((move m).continuousAt hm' |>.comp
      (φ.continuousAt h1)) ((exists_between h4).choose.continuousAt h5)
        ((move_mem_regular_iff m hm').2 hr) h6.symm ?_).fun_comp f)
    filter_upwards [φ.open_source.mem_nhds h1, (exists_between h4).choose.open_source.mem_nhds h5,
      (φ.continuousAt h1).eventually_mem ((move m).open_source.mem_nhds hm')] with z hz hz' hz''
    exact (proj_move m hz'').trans ((hφ.proj_apply hz).trans (h8 z hz').symm)
  exact (key hφ h1 h2).trans (key hψ h3 h4).symm

private theorem contMDiffAt_comp_move (hW : IsUniformized W s)
    (hf : ∀ w ∈ W, ContMDiffAt I 𝓘(ℝ, V) ∞ f w) (hφ : IsMove I (proj : Cover I X → X) φ)
    (h1 : y ∈ φ.source) (h2 : φ y ∈ W) {m : Move I X} (hm : m ∈ s) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (f ∘ move m ∘ φ) y :=
  (hf _ (hW.mapsTo hm h2)).comp y (((contMDiffOn_move m).contMDiffAt
    ((move m).open_source.mem_nhds (hW.subset_source hm h2))).comp y
      (hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds h1)))

/-- The sum is smooth. -/
private theorem contMDiffAt_sumForm (hW : IsUniformized W s)
    (hf : ∀ w ∈ W, ContMDiffAt I 𝓘(ℝ, V) ∞ f w) (hφ : IsMove I (proj : Cover I X → X) φ)
    (h1 : y ∈ φ.source) (h2 : φ y ∈ W) {ι : Type*} {Y : ι → (y : Cover I X) → TangentSpace I y}
    (hY : ∀ i, ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y i y⟩ : TangentBundle I (Cover I X))) y)
    (i j : ι) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => sumForm s f φ z (Y i z) (Y j z)) y := by
  simp only [sumForm_apply]
  exact contMDiffAt_finsetSum fun m hm =>
    contMDiffAt_pullInner hY (contMDiffAt_comp_move hW hf hφ h1 h2 hm) i j

/-- The sum does not depend on the map. -/
private theorem sumForm_eq [I.Boundaryless] (S : InstantonKnot.MetricFrame I (Cover I X) n)
    (hW : IsUniformized W s) (hf : ∀ w ∈ W, ContMDiffAt I 𝓘(ℝ, V) ∞ f w)
    (hφ : IsMove I (proj : Cover I X → X) φ) (hψ : IsMove I (proj : Cover I X → X) ψ)
    (h1 : y ∈ φ.source) (h2 : φ y ∈ W) (h3 : y ∈ ψ.source) (h4 : ψ y ∈ W) :
    sumForm s f φ y = sumForm s f ψ y := by
  have hk := S.mem_source_index y
  have hS (i) := (S.isLocalFrameOn_gauge (S.index y)).contMDiffAt (S.isOpen_source _) hk i
  refine LinearMap.BilinForm.ext_basis ((S.isLocalFrameOn_gauge _).toBasisAt hk) fun i j => ?_
  rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe]
  refine tendsto_nhds_unique_of_frequently_eq
    (contMDiffAt_sumForm hW hf hφ h1 h2 hS i j).continuousAt
    (contMDiffAt_sumForm hW hf hψ h3 h4 hS i j).continuousAt
    ((mem_closure_iff_frequently.1 (dense_regular y)).mp ?_)
  filter_upwards [φ.open_source.mem_nhds h1, (φ.continuousAt h1).eventually_mem
    (hW.isOpen.mem_nhds h2), ψ.open_source.mem_nhds h3, (ψ.continuousAt h3).eventually_mem
    (hW.isOpen.mem_nhds h4)] with z h1 h2 h3 h4 hz
  rw [sumForm_eq_of_regular hW hφ hψ hz h1 h2 h3 h4]

end

/-- The bilinear forms `g` are inner products near a point, smooth in the frames `S`, and the moves
keep them. -/
private structure IsMetricAt (S : InstantonKnot.MetricFrame I (Cover I X) n)
    (g : (y : Cover I X) → LinearMap.BilinForm ℝ (TangentSpace I y)) (y : Cover I X) : Prop where
  symm (u v : TangentSpace I y) : g y u v = g y v u
  pos {v : TangentSpace I y} : v ≠ 0 → 0 < g y v v
  contMDiffAt {k : S.Index} (i j : Fin n) : y ∈ S.source k →
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => g z (S.gauge k i z) (S.gauge k j z)) y
  apply_move {m : Move I X} (u v : TangentSpace I y) : y ∈ (move m).source →
    g (move m y) (mfderiv I I (move m) y u) (mfderiv I I (move m) y v) = g y u v

variable [I.Boundaryless]

/-- Each point has a neighbourhood with a metric. -/
private theorem exists_isMetricAt (S : InstantonKnot.MetricFrame I (Cover I X) n) (x : X) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ g, ∀ y, proj y ∈ U → IsMetricAt S g y := by
  classical
  obtain ⟨W, s, hxW, hWc, hW⟩ := exists_isUniformized_subset
    (chart_source_mem_nhds H (lift x : Cover I X))
  let f (y : Cover I X) : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    toEuclidean (extChartAt I (lift x) y)
  have hf (w) (hw : w ∈ W) :
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ f w :=
    toEuclidean.contDiff.contMDiff.contMDiffAt.comp w (contMDiffAt_extChartAt' (hWc hw))
  have hf0 {w} (hw : w ∈ W) {v : TangentSpace I w} (hv : mvfderiv I f w v = 0) : v = 0 := by
    have h1 : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) f w _ :=
      toEuclidean.hasFDerivAt.hasMFDerivAt.comp w ((contMDiffAt_extChartAt' (I := I) (n := ∞)
        (hWc hw)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (congrArg (fun L : TangentSpace I w →L[ℝ] _ => L v) h1.mfderiv).symm.trans hv
    have : IsManifold I 1 (Cover I X) := IsManifold.of_le (n := ∞) (by simp)
    exact (isInvertible_mfderiv_extChartAt (by rw [extChartAt_source]; exact hWc hw)).injective
      (((toEuclidean (E := E)).injective (h2.trans (map_zero (toEuclidean (E := E))).symm)).trans
        (map_zero _).symm)
  have hm (m : Move I X) : IsMove I (proj : Cover I X → X) (move m) :=
    ⟨contMDiffOn_move m, contMDiffOn_move_symm m, proj_move m⟩
  have hφ {y : Cover I X} (hy : proj y ∈ proj '' W) :
      ∃ φ, IsMove I (proj : Cover I X → X) φ ∧ y ∈ φ.source ∧ φ y ∈ W := by
    obtain ⟨w, hw, e⟩ := hy
    have h1 := (move (base y)).map_source (lift_mem_source y)
    have h2 := (move (base y)).left_inv (lift_mem_source y)
    rw [move_base] at h1 h2
    have h3 := lift_mem_source w
    have h4 := move_base w
    rw [e] at h3 h4
    refine ⟨(move (base y)).symm.trans (move (base w)), (hm _).symm.trans (hm _), ⟨h1, ?_⟩, ?_⟩
    · show (move (base y)).symm y ∈ (move (base w)).source
      rwa [h2]
    · show move (base w) ((move (base y)).symm y) ∈ W
      rwa [h2, h4]
  let g (y : Cover I X) : LinearMap.BilinForm ℝ (TangentSpace I y) :=
    if h : ∃ φ, IsMove I (proj : Cover I X → X) φ ∧ y ∈ φ.source ∧ φ y ∈ W then
      sumForm s f h.choose y else 0
  have hg {φ : OpenPartialHomeomorph (Cover I X) (Cover I X)} (hφ : IsMove I proj φ) {y}
      (h1 : y ∈ φ.source) (h2 : φ y ∈ W) : g y = sumForm s f φ y := by
    have h : ∃ φ, IsMove I (proj : Cover I X → X) φ ∧ y ∈ φ.source ∧ φ y ∈ W := ⟨φ, hφ, h1, h2⟩
    obtain ⟨h3, h4, h5⟩ := h.choose_spec
    exact (dif_pos h).trans (sumForm_eq S hW hf h3 hφ h4 h5 h1 h2)
  refine ⟨proj '' W, isOpenMap_proj W hW.isOpen, ⟨_, hxW, proj_lift x⟩, g, fun y hy => ?_⟩
  obtain ⟨φ, hφ', h1, h2⟩ := hφ hy
  refine ⟨fun u v => ?_, fun {v} hv => ?_, fun {k} i j hk => ?_, fun {m} u v hm' => ?_⟩
  · rw [hg hφ' h1 h2, sumForm_apply, sumForm_apply]
    exact Finset.sum_congr rfl fun m _ => pullInner_comm u v
  · rw [hg hφ' h1 h2, sumForm_apply]
    obtain ⟨m₀, hm₀, -⟩ := hW.surjOn h2 ⟨h2, rfl⟩
    refine Finset.sum_pos (fun m hms => ?_) ⟨m₀, hm₀⟩
    have hχ := hφ'.trans (hm m)
    have h3 : y ∈ (φ.trans (move m)).source := ⟨h1, hW.subset_source hms h2⟩
    have h4 := hW.mapsTo hms h2
    have h5 : (φ.trans (move m)).MDifferentiable I I :=
      ⟨hχ.contMDiffOn.mdifferentiableOn (by simp), hχ.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    have h6 := pullInner_comp (φ := φ.trans (move m)) ((hf _ h4).mdifferentiableAt (by simp))
      (h5.mdifferentiableAt h3) v v
    refine lt_of_lt_of_eq ?_ h6.symm
    rw [pullInner_self]
    refine pow_pos (norm_pos_iff.2 fun h7 => hv (h5.mfderiv_injective h3 ?_)) 2
    exact (hf0 h4 h7).trans (map_zero _).symm
  · refine (contMDiffAt_sumForm hW hf hφ' h1 h2 (fun i => (S.isLocalFrameOn_gauge k).contMDiffAt
      (S.isOpen_source k) hk i) i j).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds h1, (φ.continuousAt h1).eventually_mem
      (hW.isOpen.mem_nhds h2)] with z h1 h2
    rw [hg hφ' h1 h2]
  · have h3 : ContMDiffAt I I ∞ (move m) y :=
      (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm')
    obtain ⟨φ, hφ, h1, h2⟩ := hφ (y := move m y) (by rwa [proj_move m hm'])
    rw [hg hφ h1 h2, hg ((hm m).trans hφ) ⟨hm', h1⟩ h2, sumForm_apply, sumForm_apply]
    exact Finset.sum_congr rfl fun k hk => (pullInner_comp ((contMDiffAt_comp_move hW hf hφ h1 h2
      hk).mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)) u v).symm

/-- **Orbifolds have metrics** of the orientation of given frames, if the moves keep it. -/
theorem exists_metricFrame [T2Space X] {S : InstantonKnot.MetricFrame I (Cover I X) n}
    (hS : ∀ (m : Move I X) {y}, y ∈ (move m).source → y ∈ regular →
      0 < (S.derivMatrix S (move m) y).det) :
    ∃ T : MetricFrame I X n, T.cover.IsPositive S (.refl (Cover I X)) := by
  choose U hU hxU g hg using exists_isMetricAt S
  obtain ⟨ρ, hρ, hρU⟩ := exists_smoothPartition I isClosed_univ U hU fun x _ =>
    mem_iUnion.2 ⟨x, hxU x⟩
  have hρg {x : X} {y : Cover I X} (h : ρ x (proj y) ≠ 0) : IsMetricAt S (g x) y :=
    hg x y (hρU x (subset_tsupport _ h))
  let G (y : Cover I X) : LinearMap.BilinForm ℝ (TangentSpace I y) :=
    ∑ x ∈ ρ.finsupport (proj y), ρ x (proj y) • g x y
  have hG {y : Cover I X} (u v : TangentSpace I y) :
      G y u v = ∑ᶠ x, ρ x (proj y) * g x y u v := by
    refine Eq.trans ?_ (ρ.sum_finsupport_smul_eq_finsum fun x _ => g x y u v)
    simp [G]
  refine (exists_isPositive_cover (g := G) (fun y u v => ?_) (fun y v hv => ?_)
    (fun k i j y hy => ?_) (fun m y hm u v => ?_) hS).imp fun _ h => h.1
  · rw [hG, hG]
    refine finsum_congr fun x => ?_
    by_cases h : ρ x (proj y) = 0
    · rw [h, zero_mul, zero_mul]
    · rw [(hρg h).symm]
  · obtain ⟨x, hx⟩ := ρ.exists_pos (mem_univ (proj y))
    have h1 : G y v v = ∑ x ∈ ρ.finsupport (proj y), ρ x (proj y) * g x y v v := by simp [G]
    rw [h1]
    refine Finset.sum_pos (fun x hx => ?_) ⟨x, (ρ.mem_finsupport _).2 hx.ne'⟩
    have h2 := (ρ.mem_finsupport _).1 hx
    exact mul_pos ((ρ.nonneg _ _).lt_of_ne' h2) ((hρg h2).pos hv)
  · simp only [hG]
    refine (contMDiffAt_finsum ((ρ.locallyFinite.preimage_continuous continuous_proj).subset
      fun x z hz => left_ne_zero_of_mul hz) fun x => ?_).contMDiffWithinAt
    by_cases h : proj y ∈ U x
    · exact (hρ x y).mul ((hg x y h).contMDiffAt i j hy)
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_proj.continuousAt.eventually_mem
        ((isClosed_tsupport (ρ x)).isOpen_compl.mem_nhds fun h' => h (hρU x h'))] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · rw [hG, hG, proj_move m hm]
    refine finsum_congr fun x => ?_
    by_cases h : ρ x (proj y) = 0
    · rw [h, zero_mul, zero_mul]
    · rw [(hρg h).apply_move u v hm]

end FurtherProofs.Orbifold
