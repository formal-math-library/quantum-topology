/-
The orbit space of a subset with orbit slices is a smooth manifold.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.OrbitSlice
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Orbit spaces with orbit slices

Let a subgroup `K` act by diffeomorphisms of a manifold `M`, preserve a subset `S` and have an
orbit slice at every point of `S`. Then the orbit space of `S` is a manifold whose charts are the
coordinates of the slices, and the orbit map is a smooth submersion; its differential vanishes
exactly on the orbit directions when the orbit maps are immersions.

## Main definitions and statements

* `Manifold.IsOrbitMap`: a map out of `S` is the orbit map of `K`.
* `Manifold.IsOrbitMap.chartedSpace`, `Manifold.IsOrbitMap.isManifold`: the smooth structure.
* `Manifold.IsOrbitMap.contMDiff`, `Manifold.IsOrbitMap.surjective_mfderiv`: the submersion.
* `Manifold.IsOrbitMap.mfderiv_eq_zero_iff`: the vertical vectors.
* `Manifold.IsOrbitMap.t2Space`: the orbit space of a compact subgroup is Hausdorff.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {G : Type*} [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M] {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {K : Subgroup G} {S : Set M} {Q : Type*} [TopologicalSpace Q]

/-- The map `q` is the orbit map of `K` on the subset `S`, which `K` preserves by
diffeomorphisms of `M`. -/
structure IsOrbitMap (K : Subgroup G) (S : Set M) (q : S → Q) : Prop where
  /-- The subgroup preserves the set. -/
  smul_mem : ∀ k ∈ K, ∀ z ∈ S, k • z ∈ S
  /-- The elements of the subgroup act smoothly. -/
  contMDiff_smul : ∀ k ∈ K, ContMDiff J J ∞ fun z : M => k • z
  /-- The orbit space carries the quotient topology. -/
  isQuotientMap : Topology.IsQuotientMap q
  /-- The fibres are the orbits. -/
  apply_eq_iff : ∀ z w : S, q z = q w ↔ ∃ k ∈ K, k • (z : M) = w

variable {J} {q : S → Q}

namespace IsOrbitMap

/-- The orbit map is open. -/
theorem isOpenQuotientMap (h : IsOrbitMap J K S q) : IsOpenQuotientMap q := by
  refine ⟨h.isQuotientMap.surjective, h.isQuotientMap.continuous, fun U hU => ?_⟩
  rw [← h.isQuotientMap.isOpen_preimage]
  have he : q ⁻¹' (q '' U) =
      ⋃ k : K, (fun z : S => (⟨k.1 • z.1, h.smul_mem _ k.2 _ z.2⟩ : S)) ⁻¹' U := by
    ext z
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨k, hk, hkz⟩ := (h.apply_eq_iff z w).1 hwz.symm
      exact ⟨⟨k, hk⟩, by rwa [show (⟨k • z.1, h.smul_mem _ hk _ z.2⟩ : S) = w from Subtype.ext hkz]⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, ((h.apply_eq_iff _ _).2 ⟨k.1, k.2, rfl⟩).symm⟩
  rw [he]
  exact isOpen_iUnion fun k => hU.preimage
    (((h.contMDiff_smul _ k.2).continuous.comp continuous_subtype_val).subtype_mk _)

variable (h : IsOrbitMap J K S q)
include h

/-- The coordinate of an orbit slice does not depend on the point of the orbit. -/
theorem proj_eq {p : M} (D : OrbitSliceAt J B K S p) {z w : S} (hz : (z : M) ∈ D.U)
    (hw : (w : M) ∈ D.U) (hzw : q z = q w) : D.proj (z : M) = D.proj w := by
  obtain ⟨hv, k₁, hk₁, h₁⟩ := D.exists_smul_param z ⟨z.2, hz⟩
  obtain ⟨hv', k₂, hk₂, h₂⟩ := D.exists_smul_param w ⟨w.2, hw⟩
  obtain ⟨k, hk, hkz⟩ := (h.apply_eq_iff z w).1 hzw
  refine D.injective _ hv _ hv' (k₂⁻¹ * (k * k₁))
    (mul_mem (inv_mem hk₂) (mul_mem hk hk₁)) ?_
  rw [mul_smul, mul_smul, h₁, hkz, inv_smul_eq_iff, h₂]

open Classical in
/-- The chart of the orbit space given by an orbit slice. -/
def chart {p : S} (D : OrbitSliceAt J B K S (p : M)) : OpenPartialHomeomorph Q B where
  toFun x := if hx : x ∈ q '' (Subtype.val ⁻¹' D.U) then D.proj (hx.choose : M) else 0
  invFun v := if hv : v ∈ D.V then q ⟨D.param v, (D.proj_param v hv).1.1⟩ else q p
  source := q '' (Subtype.val ⁻¹' D.U)
  target := D.V
  map_source' x hx := by
    simpa [hx] using (D.exists_smul_param _ ⟨hx.choose.2, hx.choose_spec.1⟩).1
  map_target' v hv := by
    simp only [hv, ↓reduceDIte]
    exact mem_image_of_mem q (show (⟨D.param v, _⟩ : S) ∈ Subtype.val ⁻¹' D.U from
      (D.proj_param v hv).1.2)
  left_inv' x hx := by
    obtain ⟨hv, k, hk, hkz⟩ := D.exists_smul_param _ ⟨hx.choose.2, hx.choose_spec.1⟩
    simp only [hx, ↓reduceDIte, hv]
    exact ((h.apply_eq_iff _ _).2 ⟨k, hk, hkz⟩).trans hx.choose_spec.2
  right_inv' v hv := by
    have hx : q ⟨D.param v, (D.proj_param v hv).1.1⟩ ∈ q '' (Subtype.val ⁻¹' D.U) :=
      mem_image_of_mem q (show (⟨D.param v, _⟩ : S) ∈ Subtype.val ⁻¹' D.U from
        (D.proj_param v hv).1.2)
    simp only [hv, ↓reduceDIte, hx]
    exact (h.proj_eq D hx.choose_spec.1 (D.proj_param v hv).1.2 hx.choose_spec.2).trans
      (D.proj_param v hv).2
  open_source := h.isOpenQuotientMap.isOpenMap _ (D.isOpen_U.preimage continuous_subtype_val)
  open_target := D.isOpen_V
  continuousOn_toFun := by
    rintro _ ⟨z, hz, rfl⟩
    refine (h.isOpenQuotientMap.continuousAt_comp_iff.1 ?_).continuousWithinAt
    refine ((D.contMDiffOn_proj.continuousOn.continuousAt (D.isOpen_U.mem_nhds hz)).comp
      continuous_subtype_val.continuousAt).congr ?_
    filter_upwards [(D.isOpen_U.preimage continuous_subtype_val).mem_nhds hz] with w hw
    have hx : q w ∈ q '' (Subtype.val ⁻¹' D.U) := mem_image_of_mem q hw
    simp only [Function.comp_apply, hx, ↓reduceDIte]
    exact h.proj_eq D hw hx.choose_spec.1 hx.choose_spec.2.symm
  continuousOn_invFun := by
    have hc : Continuous fun v : D.V => q ⟨D.param v, (D.proj_param v v.2).1.1⟩ :=
      h.isQuotientMap.continuous.comp
        (D.contMDiffOn_param.continuousOn.domRestrict.subtype_mk _)
    refine continuousOn_iff_continuous_domRestrict.2 (hc.congr fun v => ?_)
    simp [v.2]

/-- The chart of an orbit slice at an orbit meeting its domain. -/
theorem chart_apply {p : S} (D : OrbitSliceAt J B K S (p : M)) {z : S} (hz : (z : M) ∈ D.U) :
    h.chart D (q z) = D.proj z := by
  have hx : q z ∈ q '' (Subtype.val ⁻¹' D.U) := mem_image_of_mem q hz
  classical
  show dite _ _ _ = _
  rw [dite_cond_eq_true (eq_true hx)]
  exact h.proj_eq D hx.choose_spec.1 hz hx.choose_spec.2

/-- The inverse of the chart of an orbit slice. -/
theorem chart_symm_apply {p : S} (D : OrbitSliceAt J B K S (p : M)) {v : B} (hv : v ∈ D.V) :
    (h.chart D).symm v = q ⟨D.param v, (D.proj_param v hv).1.1⟩ := by
  simp [chart, hv]

variable (D : ∀ z : S, OrbitSliceAt J B K S (z : M))

/-- The smooth structure of the orbit space: the charts of a choice of orbit slices. -/
@[instance_reducible]
def chartedSpace : ChartedSpace B Q where
  atlas := range fun z => h.chart (D z)
  chartAt x := h.chart (D (Function.surjInv h.isQuotientMap.surjective x))
  mem_chart_source x :=
    ⟨_, (D _).mem_U, Function.surjInv_eq h.isQuotientMap.surjective x⟩
  chart_mem_atlas _ := mem_range_self _

/-- The charts of orbit slices form a smooth atlas. -/
theorem isManifold :
    letI := h.chartedSpace D
    IsManifold 𝓘(ℝ, B) ∞ Q := by
  let _ := h.chartedSpace D
  refine isManifold_of_contDiffOn 𝓘(ℝ, B) ∞ Q ?_
  rintro e e' ⟨p, rfl⟩ ⟨p', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  rintro v ⟨hv, hv'⟩
  change v ∈ (D p).V at hv
  change (h.chart (D p)).symm v ∈ (h.chart (D p')).source at hv'
  rw [h.chart_symm_apply (D p) hv] at hv'
  obtain ⟨z, hz, hqz⟩ := hv'
  obtain ⟨k, hk, hkz⟩ := (h.apply_eq_iff _ _).1 hqz.symm
  have hpar : ContMDiffAt 𝓘(ℝ, B) J ∞ (fun w => k • (D p).param w) v :=
    (h.contMDiff_smul k hk).contMDiffAt.comp v
      ((D p).contMDiffOn_param.contMDiffAt ((D p).isOpen_V.mem_nhds hv))
  have hkv : k • (D p).param v ∈ (D p').U := by rw [hkz]; exact hz
  have hnear : ∀ᶠ w in 𝓝 v, w ∈ (D p).V ∧ k • (D p).param w ∈ (D p').U :=
    ((D p).isOpen_V.eventually_mem hv).and
      (hpar.continuousAt.preimage_mem_nhds ((D p').isOpen_U.mem_nhds hkv))
  have hsm : ContDiffAt ℝ ∞ (fun w => (D p').proj (k • (D p).param w)) v :=
    (((D p').contMDiffOn_proj.contMDiffAt
      ((D p').isOpen_U.mem_nhds hkv)).comp v hpar).contDiffAt
  refine (hsm.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hnear] with w hw
  have hwS := h.smul_mem k hk _ ((D p).proj_param w hw.1).1.1
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  rw [h.chart_symm_apply (D p) hw.1,
    (h.apply_eq_iff _ ⟨_, hwS⟩).2 ⟨k, hk, rfl⟩, h.chart_apply (D p') (z := ⟨_, hwS⟩) hw.2]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : ∀ z : S, SliceAt J F S (z : M))
  [IsManifold J ∞ M]

/-- The orbit map is smooth. -/
theorem contMDiff :
    letI := h.chartedSpace D
    letI := sliceChartedSpace d
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ q := by
  let _ := h.chartedSpace D
  let _ := sliceChartedSpace d
  intro z
  refine contMDiffAt_iff_target.2 ⟨h.isQuotientMap.continuous.continuousAt, ?_⟩
  set p := Function.surjInv h.isQuotientMap.surjective (q z) with hp
  obtain ⟨k, hk, hkz⟩ :=
    (h.apply_eq_iff z p).1 (Function.surjInv_eq h.isQuotientMap.surjective (q z)).symm
  have hk' : ContMDiff 𝓘(ℝ, F) J ∞ fun w : S => k • (w : M) :=
    (h.contMDiff_smul k hk).comp (contMDiff_slice_val d)
  have hkU : k • (z : M) ∈ (D p).U := by rw [hkz]; exact (D p).mem_U
  have hev : ∀ᶠ w : S in 𝓝 z, k • (w : M) ∈ (D p).U :=
    hk'.continuous.continuousAt.preimage_mem_nhds ((D p).isOpen_U.mem_nhds hkU)
  refine (((D p).contMDiffOn_proj.contMDiffAt ((D p).isOpen_U.mem_nhds hkU)).comp z
    (f := fun w : S => k • (w : M)) (hk' z)).congr_of_eventuallyEq ?_
  filter_upwards [hev] with w hw
  show h.chart (D p) (q w) = (D p).proj (k • (w : M))
  rw [(h.apply_eq_iff w ⟨_, h.smul_mem k hk _ w.2⟩).2 ⟨k, hk, rfl⟩, h.chart_apply (D p) hw]

/-- The orbit map is a submersion. -/
theorem surjective_mfderiv (z : S) :
    letI := h.chartedSpace D
    letI := sliceChartedSpace d
    Function.Surjective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) q z) := by
  let _ := h.chartedSpace D
  let _ := sliceChartedSpace d
  have := h.isManifold D
  have := IsManifold.of_le (I := 𝓘(ℝ, B)) (M := Q) (m := 1) (n := ∞) (by simp)
  set p := Function.surjInv h.isQuotientMap.surjective (q z) with hp
  have hqp : q p = q z := Function.surjInv_eq h.isQuotientMap.surjective (q z)
  obtain ⟨hv, g, hg, hgp⟩ := (D p).exists_smul_param p ⟨p.2, (D p).mem_U⟩
  obtain ⟨k, hk, hkp⟩ := (h.apply_eq_iff p z).1 hqp
  set v := (D p).proj (p : M) with hvdef
  classical
  set sec : B → S := fun w => if hw : w ∈ (D p).V then
    ⟨(k * g) • (D p).param w, h.smul_mem _ (mul_mem hk hg) _ ((D p).proj_param w hw).1.1⟩
    else z with hsec
  have hsecv : sec v = z := by
    rw [hsec]
    simp only [hv, ↓reduceDIte]
    refine Subtype.ext ?_
    show (k * g) • (D p).param v = (z : M)
    rw [mul_smul, hgp, hkp]
  have hsecs : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ sec v := by
    refine contMDiffAt_slice_of_comp_val d ?_
    refine (((h.contMDiff_smul _ (mul_mem hk hg)).comp_contMDiffOn
      (D p).contMDiffOn_param).contMDiffAt ((D p).isOpen_V.mem_nhds hv)).congr_of_eventuallyEq ?_
    filter_upwards [(D p).isOpen_V.mem_nhds hv] with w hw
    simp [hsec, hw]
  have hqs : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B) (q ∘ sec) v :=
    ((h.contMDiff D d (sec v)).comp v hsecs).mdifferentiableAt (by simp)
  have hc := mdifferentiable_chart (I := 𝓘(ℝ, B)) (q z)
  have hid : chartAt B (q z) ∘ (q ∘ sec) =ᶠ[𝓝 v] id := by
    filter_upwards [(D p).isOpen_V.mem_nhds hv] with w hw
    show h.chart (D p) (q (sec w)) = w
    have hw' : q ⟨(D p).param w, ((D p).proj_param w hw).1.1⟩ = q (sec w) :=
      (h.apply_eq_iff _ _).2 ⟨k * g, mul_mem hk hg, by simp [hsec, hw]⟩
    rw [← hw', h.chart_apply (D p) (z := ⟨_, _⟩) ((D p).proj_param w hw).1.2,
      ((D p).proj_param w hw).2]
  have hsrc : (q ∘ sec) v ∈ (chartAt B (q z)).source := by
    rw [Function.comp_apply, hsecv]; exact mem_chart_source B (q z)
  have hdid := hid.mfderiv_eq (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, B))
  rw [mfderiv_comp v (hc.mdifferentiableAt hsrc) hqs, mfderiv_id] at hdid
  intro u
  let cd : B →L[ℝ] B := mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (chartAt B (q z)) ((q ∘ sec) v)
  have hcinj : Function.Injective cd :=
    LinearMap.ker_eq_bot.1 (hc.ker_mfderiv_eq_bot hsrc)
  refine ⟨mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) sec v (cd u), hcinj ?_⟩
  have h1 : cd (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (q ∘ sec) v (cd u)) = cd u :=
    DFunLike.congr_fun hdid (cd u)
  exact (congrArg cd (mfderiv_comp_apply_of_eq (g := q) (f := sec) v
    ((h.contMDiff D d z).mdifferentiableAt (by simp))
    (hsecs.mdifferentiableAt (by simp)) hsecv (cd u)).symm).trans h1

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [ContMDiffSMul I J ∞ G M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ A] in
/-- A tangent vector of `S` is killed by the orbit map exactly when it is an orbit direction. -/
theorem mfderiv_eq_zero_iff [FiniteDimensional ℝ F] [FiniteDimensional ℝ B]
    (σ : SliceAt I A (K : Set G) 1) (hm : finrank ℝ F = finrank ℝ A + finrank ℝ B) (z : S)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, A) J (fun a => σ.param a • (z : M)) (σ.proj 1)))
    (v : F) :
    letI := h.chartedSpace D
    letI := sliceChartedSpace d
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) q z v = 0 ↔
      ∃ u : A, (mfderiv 𝓘(ℝ, A) J (fun a => σ.param a • (z : M)) (σ.proj 1) u : E') =
        mfderiv 𝓘(ℝ, F) J (Subtype.val : S → M) z v) := by
  let _ := h.chartedSpace D
  let _ := sliceChartedSpace d
  obtain ⟨ha₀, ha₁⟩ := σ.param_proj 1 ⟨one_mem K, σ.mem_U⟩
  set a₀ := σ.proj 1 with ha₀def
  classical
  set orb : A → S := fun a => if ha : a ∈ σ.V then
    ⟨σ.param a • (z : M), h.smul_mem _ (σ.proj_param a ha).1.1 _ z.2⟩ else z with horb
  have horb₀ : orb a₀ = z := by
    rw [horb]
    simp only [ha₀, ↓reduceDIte]
    refine Subtype.ext ?_
    show σ.param a₀ • (z : M) = z
    rw [ha₁, one_smul]
  have hval : (fun a => σ.param a • (z : M)) =ᶠ[𝓝 a₀] Subtype.val ∘ orb := by
    filter_upwards [σ.isOpen_V.mem_nhds ha₀] with a ha
    simp [horb, ha]
  have horbs : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, F) ∞ orb a₀ :=
    contMDiffAt_slice_of_comp_val d (((σ.contMDiffOn_param.contMDiffAt
      (σ.isOpen_V.mem_nhds ha₀)).smul contMDiffAt_const).congr_of_eventuallyEq hval.symm)
  have hconst : q ∘ orb =ᶠ[𝓝 a₀] fun _ => q z := by
    filter_upwards [σ.isOpen_V.mem_nhds ha₀] with a ha
    exact ((h.apply_eq_iff z (orb a)).2
      ⟨σ.param a, (σ.proj_param a ha).1.1, by simp [horb, ha]⟩).symm
  let Dz : F →L[ℝ] B := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) q z
  let O : A →L[ℝ] F := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, F) orb a₀
  let ι : F →L[ℝ] E' := mfderiv 𝓘(ℝ, F) J (Subtype.val : S → M) z
  have hι : ∀ u, (mfderiv 𝓘(ℝ, A) J (fun a => σ.param a • (z : M)) a₀ u : E') = ι (O u) := by
    intro u
    have h1 := mfderiv_comp_apply_of_eq a₀ ((contMDiff_slice_val d z).mdifferentiableAt (by simp))
      (horbs.mdifferentiableAt (by simp)) horb₀ u
    rw [← hval.mfderiv_eq] at h1
    exact h1
  have hDO : ∀ u, Dz (O u) = 0 := by
    intro u
    have h1 := mfderiv_comp_apply_of_eq a₀ ((h.contMDiff D d z).mdifferentiableAt (by simp))
      (horbs.mdifferentiableAt (by simp)) horb₀ u
    rw [hconst.mfderiv_eq, mfderiv_const] at h1
    exact h1.symm
  have hιinj : Function.Injective ι := injective_mfderiv_slice_val d z
  have hOinj : Function.Injective O := fun u w huw => hinj <| by
    refine (hι u).trans ?_
    rw [huw]
    exact (hι w).symm
  have hrange : LinearMap.range O.toLinearMap = LinearMap.ker Dz.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact hDO u
    · have hsurj : LinearMap.range Dz.toLinearMap = ⊤ :=
        LinearMap.range_eq_top.2 (h.surjective_mfderiv D d z)
      have h1 := LinearMap.finrank_range_add_finrank_ker Dz.toLinearMap
      rw [hsurj, finrank_top] at h1
      rw [LinearMap.finrank_range_of_inj (f := O.toLinearMap) hOinj]
      omega
  constructor
  · intro hv
    obtain ⟨u, hu⟩ : v ∈ LinearMap.range O.toLinearMap := by rw [hrange]; exact hv
    exact ⟨u, (hι u).trans (congrArg ι hu)⟩
  · rintro ⟨u, hu⟩
    rw [hι u] at hu
    rw [← hιinj hu]
    exact hDO u

omit [IsManifold J ∞ M] [ChartedSpace H G] [ContMDiffSMul I J ∞ G M] in
/-- The orbit space of a compact subgroup is Hausdorff. -/
theorem t2Space [ContinuousSMul G M] [T2Space M] (hK : IsCompact (K : Set G)) : T2Space Q := by
  rw [t2Space_iff_of_isOpenQuotientMap h.isOpenQuotientMap]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : IsClosed {p : K × S × S | p.1.1 • (p.2.1 : M) = p.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have he : {p : S × S | q p.1 = q p.2} =
      Prod.snd '' {p : K × S × S | p.1.1 • (p.2.1 : M) = p.2.2} := by
    ext ⟨z, w⟩
    simp only [mem_ofPred_eq, mem_image]
    refine (h.apply_eq_iff z w).trans ⟨fun ⟨k, hk, hkz⟩ => ⟨(⟨k, hk⟩, z, w), hkz, rfl⟩, ?_⟩
    rintro ⟨⟨k, z', w'⟩, hkz, ⟨⟩⟩
    exact ⟨k, k.2, hkz⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ hc

omit [IsManifold J ∞ M] [TopologicalSpace G] [ChartedSpace H G] [ContMDiffSMul I J ∞ G M] in
/-- The orbit space of a second countable set is second countable. -/
theorem secondCountableTopology [SecondCountableTopology M] : SecondCountableTopology Q :=
  h.isQuotientMap.secondCountableTopology h.isOpenQuotientMap.isOpenMap

end IsOrbitMap

end Manifold
