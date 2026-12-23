/-
A hemisphere in Euclidean 4-space over a plane, and the cover of the plane cut along its boundary.
-/
import Canon.InstantonFloer.RegluedDoubleCover
import Canon.Lemmas.Knot.EquatorialSurfaces
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The hemisphere over the coordinate plane

In `X = ℝ⁴` the surface `Σ` is the plane of the points `(a, b, 0, 0)` and `ω` is the hemisphere
`{|x| = 1, x₃ = 0, x₂ ≥ 0}`.  It meets `Σ` only in its boundary, the unit circle of the plane,
and is nowhere tangent to the plane there.  Two copies of the plane with the labels exchanged
outside the circle are the double cover that the circle determines.

## Main results

* `SingularInstanton.HemisphereComplex.normal`: along the circle the hemisphere is nowhere
  tangent to the plane, and `transverse`: it meets the plane in no interior point.
* `SingularInstanton.HemisphereComplex.cover`: the labelled double cover.
* `windingPlane` and `foldedHemisphere`: degenerate maps that keep every property of the position
  except that of being an embedding.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace SingularInstanton.HemisphereComplex

open SeifertSurface.Hemisphere

attribute [local instance] hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold

local instance : CompactSpace Hemi := hemiCompactSpace

/-- The plane `(a, b) ↦ (a, b, 0, 0)`. -/
def plane : E2 →L[ℝ] E4 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) + (EuclideanSpace.proj (1 : Fin 2)).smulRight (e 1)

/-- The coordinates of a point of the plane. -/
theorem plane_apply (w : E2) : plane w 0 = w 0 ∧ plane w 1 = w 1 ∧ plane w 2 = 0 ∧ plane w 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [plane, e]

/-- The point of the plane determines its parameter. -/
theorem plane_injective : Injective plane := fun v w h =>
  E2_ext (by rw [← (plane_apply v).1, h, (plane_apply w).1])
    (by rw [← (plane_apply v).2.1, h, (plane_apply w).2.1])

/-- The plane is smoothly embedded. -/
theorem isSmoothEmbedding_plane : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ plane := by
  refine ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) plane.contMDiff fun x => ?_,
    (LinearMap.isClosedEmbedding_of_injective (f := plane.toLinearMap)
      (LinearMap.ker_eq_bot.2 plane_injective)).isEmbedding⟩
  rw [mfderiv_eq_fderiv, plane.fderiv]
  exact plane_injective

/-- A point of `ℝ⁴` lies in the plane when its last two coordinates vanish. -/
theorem mem_range_plane_iff (p : E4) : p ∈ range plane ↔ p 2 = 0 ∧ p 3 = 0 := by
  refine ⟨?_, fun h => ⟨!₂[p 0, p 1], ?_⟩⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(plane_apply w).2.2.1, (plane_apply w).2.2.2⟩
  · refine E4_ext ?_ ?_ ?_ ?_
    · rw [(plane_apply _).1]; rfl
    · rw [(plane_apply _).2.1]; rfl
    · rw [(plane_apply _).2.2.1, h.1]
    · rw [(plane_apply _).2.2.2, h.2]

/-- The inclusion of the hemisphere in `ℝ⁴`. -/
def hemisphere (x : Hemi) : E4 := x.1.1

/-- The inverse stereographic parametrisation of the hemisphere has injective differential. -/
theorem injective_fderiv_psi (x : Hemi) :
    Injective (fderiv ℝ (psi (idx x)) (phi (idx x) x.1.1)) := by
  set b := idx x
  have hd : HasFDerivAt (psi b) (fderiv ℝ (psi b) (phi b x.1.1)) (phi b x.1.1) :=
    ((contDiff_psi b).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hne : 1 - sg b * psi b (phi b x.1.1) 0 ≠ 0 := by
    rw [psi_phi b (norm_eq_of_mem_sphere x.1) x.2.1 (ne_pole_idx x)]
    exact denom_ne x
  have hφ : HasFDerivAt (phi b) (fderiv ℝ (phi b) (psi b (phi b x.1.1)))
      (psi b (phi b x.1.1)) :=
    ((contDiffAt_phi b hne).differentiableAt (by simp)).hasFDerivAt
  have h1 := hφ.comp _ hd
  have h2 : HasFDerivAt (phi b ∘ psi b) (ContinuousLinearMap.id ℝ E2) (phi b x.1.1) := by
    rw [show phi b ∘ psi b = id from funext (phi_psi b)]
    exact hasFDerivAt_id _
  intro u v huv
  have := congrArg (fun D : E2 →L[ℝ] E2 => D u = D v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, huv, ContinuousLinearMap.id_apply] at this
  simpa using this

/-- The hemisphere is smoothly embedded in `ℝ⁴`. -/
theorem isSmoothEmbedding_hemisphere :
    Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 4) ∞ hemisphere := by
  refine ⟨⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, fun x => ?_⟩,
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal⟩
  set b := idx x
  have hinj := injective_fderiv_psi x
  obtain ⟨q, hq, L, Θ, V, hVo, haV, -, hΘ, hΘs, hV⟩ := Manifold.exists_straightening
    (n := ∞) (by simp) isOpen_univ (mem_univ _) (contDiff_psi b).contDiffOn hinj
  let φ : OpenPartialHomeomorph Hemi (EuclideanHalfSpace 2) :=
    (chartAt (EuclideanHalfSpace 2) x).restr ((chartAt (EuclideanHalfSpace 2) x).source ∩
      chartAt (EuclideanHalfSpace 2) x ⁻¹' (Subtype.val ⁻¹' V))
  have hopen : IsOpen ((chartAt (EuclideanHalfSpace 2) x).source ∩
      chartAt (EuclideanHalfSpace 2) x ⁻¹' (Subtype.val ⁻¹' V)) :=
    (chartAt (EuclideanHalfSpace 2) x).isOpen_inter_preimage (hVo.preimage continuous_subtype_val)
  have hφx : x ∈ φ.source := by
    simp only [φ, OpenPartialHomeomorph.restr_source, hopen.interior_eq]
    exact ⟨mem_chart_source _ x, mem_chart_source _ x, haV⟩
  have hΘx : hemisphere x ∈ Θ.source := by
    have := (hV _ haV).1
    rwa [psi_phi b (norm_eq_of_mem_sphere x.1) x.2.1 (ne_pole_idx x)] at this
  have hΘm : Θ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ E4 :=
    by
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      exacts [contMDiffOn_iff_contDiffOn.2 hΘ, contMDiffOn_iff_contDiffOn.2 hΘs]
  have key : Manifold.IsImmersionAtOfComplement q (𝓡∂ 2) (𝓡 4) ∞ hemisphere x := by
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt L φ Θ hφx hΘx
      (restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 2)) (IsManifold.chart_mem_maximalAtlas x)
        hopen) hΘm ?_
    intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have hu0 : 0 ≤ u 0 := by
      have := hu.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at this
    have hsymm : (𝓡∂ 2).symm u = ⟨u, hu0⟩ := Subtype.ext (symm_val hu0)
    have hut : (⟨u, hu0⟩ : EuclideanHalfSpace 2) ∈ φ.target := hsymm ▸ hu.1
    have huV : u ∈ V := by
      have h1 := φ.map_target hut
      simp only [φ, OpenPartialHomeomorph.restr_source, hopen.interior_eq] at h1
      have h2 := h1.2.2
      simp only [φ, OpenPartialHomeomorph.restr_target] at hut
      have h3 : ((chartAt (EuclideanHalfSpace 2) x)
          ((chartAt (EuclideanHalfSpace 2) x).symm ⟨u, hu0⟩)).1 ∈ V := h2
      rwa [(chartAt (EuclideanHalfSpace 2) x).right_inv hut.1] at h3
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, id]
    rw [hsymm]
    exact (hV u huV).2
  have hdim : Module.finrank ℝ q = Module.finrank ℝ E2 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hq
    rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ (psi b) (phi b x.1.1)).toLinearMap) hinj]
      at h1
    simp only [finrank_euclideanSpace_fin] at h1 ⊢
    omega
  exact key.trans_F (ContinuousLinearEquiv.ofFinrankEq hdim)

/-- The derivative of the hemisphere has no last coordinate. -/
theorem mfderiv_hemisphere_three (x : Hemi) (v : E2) :
    (show E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x v) 3 = 0 :=
  mfderiv_val_three x v

/-- The derivative of the plane is the plane. -/
theorem mfderiv_plane (y u : E2) :
    (show E4 from mfderiv (𝓡 2) (𝓡 4) plane y u) = plane u := by
  rw [mfderiv_eq_fderiv, plane.fderiv]
  rfl

/-- The hemisphere meets the plane only in boundary points. -/
theorem preimage_range_plane :
    hemisphere ⁻¹' range plane = (𝓡∂ 2).boundary Hemi := by
  rw [boundary_hemi]
  ext x
  exact (mem_range_plane_iff _).trans ⟨And.left, fun h => ⟨h, x.2.1⟩⟩

/-- The circle `∂ω` lies on the plane. -/
theorem boundary_subset : hemisphere '' (𝓡∂ 2).boundary Hemi ⊆ range plane := by
  rw [← preimage_range_plane]
  exact image_preimage_subset _ _

/-- There are no crossing points. -/
theorem finite_crossings : (hemisphere ⁻¹' range plane \ (𝓡∂ 2).boundary Hemi).Finite := by
  rw [preimage_range_plane, sdiff_self]
  exact finite_empty

/-- Along the circle the hemisphere is nowhere tangent to the plane. -/
theorem normal (x : Hemi) (y : E2) (_ : hemisphere x = plane y)
    (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    ¬ range (fun v => (mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x v : E4)) ⊆
      range fun u => (mfderiv (𝓡 2) (𝓡 4) plane y u : E4) := by
  intro hsub
  have hx2 : x.1.1 2 = 0 := by
    have : x ∈ (𝓡∂ 2).boundary Hemi := hx
    rwa [boundary_hemi] at this
  obtain ⟨u, hu⟩ := hsub ⟨-EuclideanSpace.single (0 : Fin 2) (1 : ℝ), rfl⟩
  have h1 := mfderiv_val_two_neg x hx2
  have h2 : plane u 2 = 0 := (plane_apply u).2.2.1
  rw [← mfderiv_plane y u] at h2
  exact absurd ((congrArg (fun p : E4 => p 2) hu).symm.trans h2) h1.ne

/-- The hemisphere meets the plane in no interior point, so every crossing is transverse. -/
theorem transverse (x : Hemi) (y : E2) (hxy : hemisphere x = plane y)
    (hx : (𝓡∂ 2).IsInteriorPoint x) (w : E4) : ∃ v u,
      (show E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x v) +
        (show E4 from mfderiv (𝓡 2) (𝓡 4) plane y u) = w := by
  have : x ∈ hemisphere ⁻¹' range plane := ⟨y, hxy.symm⟩
  rw [preimage_range_plane] at this
  exact absurd this ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x |>.1 hx)

/-- The plane as a topological copy of `ℝ²`. -/
def planeHomeo : E2 ≃ₜ range plane :=
  isSmoothEmbedding_plane.isEmbedding.toHomeomorph

/-- The circle `∂ω`, as a subset of the plane. -/
def circles : Set (range plane) := Subtype.val ⁻¹' (hemisphere '' (𝓡∂ 2).boundary Hemi)

/-- The circle `∂ω` is the unit circle of the plane. -/
theorem mem_boundaryCircles_iff (w : E2) :
    planeHomeo w ∈ circles ↔ ‖w‖ = 1 := by
  have hnorm : ‖plane w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_E4, norm_sq_E2, (plane_apply w).1, (plane_apply w).2.1, (plane_apply w).2.2.1,
      (plane_apply w).2.2.2]
    ring
  have hnorm' : ‖plane w‖ = ‖w‖ := by
    nlinarith [norm_nonneg (plane w), norm_nonneg w, hnorm]
  constructor
  · rintro ⟨x, -, hx⟩
    have hx' : plane w = x.1.1 := hx.symm
    rw [← hnorm', hx', norm_eq_of_mem_sphere x.1]
  · intro hw
    refine ⟨⟨⟨plane w, mem_sphere_zero_iff_norm.2 (hnorm'.trans hw)⟩,
      (plane_apply w).2.2.2, (plane_apply w).2.2.1.ge⟩, ?_, rfl⟩
    rw [boundary_hemi]
    exact (plane_apply w).2.2.1

/-- The double cover: two copies of the plane. -/
def cover : C(range plane × ℤˣ, range plane) := ContinuousMap.fst

/-- The labels of the sheets: the number of the copy inside the circle, the opposite outside. -/
def sheet (y : cover ⁻¹' circlesᶜ) : ℤˣ :=
  if ‖planeHomeo.symm y.1.1‖ < 1 then y.1.2 else -y.1.2

/-- The two copies of the plane are the double cover cut along `∂ω` and reglued with the sheets
exchanged. -/
theorem isRegluedDoubleCover :
    IsRegluedDoubleCover circles cover sheet := by
  have hC : ∀ s : range plane,
      s ∈ circles ↔ ‖planeHomeo.symm s‖ = 1 := fun s => by
    rw [← mem_boundaryCircles_iff, Homeomorph.apply_symm_apply]
  have hc1 : Continuous fun y : cover ⁻¹' circlesᶜ =>
      ‖planeHomeo.symm y.1.1‖ :=
    continuous_norm.comp (planeHomeo.symm.continuous.comp
      (continuous_fst.comp continuous_subtype_val))
  have hc2 : Continuous fun y : cover ⁻¹' circlesᶜ => y.1.2 :=
    continuous_snd.comp continuous_subtype_val
  refine ⟨?_, fun s => ?_, ?_, fun y y' h1 h2 => ?_, fun y hy i => ?_⟩
  · exact IsCoveringMap.mk _ (fun _ => ℤˣ) (fun _ =>
      { toOpenPartialHomeomorph := OpenPartialHomeomorph.refl (range plane × ℤˣ)
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by simp
        target_eq := by simp
        proj_toFun := fun _ _ => rfl }) fun x => Set.mem_univ x
  · refine Set.ncard_eq_two.2 ⟨(s, 1), (s, -1), by simp, ?_⟩
    ext ⟨a, u⟩
    show a = s ↔ (a, u) = (s, 1) ∨ (a, u) = (s, -1)
    simp only [Prod.mk.injEq]
    constructor
    · rintro rfl
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> rfl
  · rw [IsLocallyConstant.iff_exists_open]
    intro y
    rcases lt_or_gt_of_ne (fun h => y.2 ((hC y.1.1).2 h)) with h | h
    · refine ⟨{y' | ‖planeHomeo.symm y'.1.1‖ < 1} ∩ {y' | y'.1.2 = y.1.2},
        (isOpen_lt hc1 continuous_const).inter ((isOpen_discrete {y.1.2}).preimage hc2),
        ⟨h, rfl⟩, fun y' hy' => ?_⟩
      rw [sheet, sheet, if_pos h, if_pos (show ‖planeHomeo.symm y'.1.1‖ < 1 from hy'.1), show y'.1.2 = y.1.2 from hy'.2]
    · refine ⟨{y' | 1 < ‖planeHomeo.symm y'.1.1‖} ∩ {y' | y'.1.2 = y.1.2},
        (isOpen_lt continuous_const hc1).inter ((isOpen_discrete {y.1.2}).preimage hc2),
        ⟨h, rfl⟩, fun y' hy' => ?_⟩
      rw [sheet, sheet, if_neg (not_lt.2 h.le),
        if_neg (not_lt.2 (le_of_lt (show 1 < ‖planeHomeo.symm y'.1.1‖ from hy'.1))), show y'.1.2 = y.1.2 from hy'.2]
  · have hy : y.1.1 = y'.1.1 := h1
    refine Subtype.ext (Prod.ext hy ?_)
    simp only [sheet, hy] at h2
    split_ifs at h2
    · exact h2
    · exact neg_injective h2
  · obtain ⟨s, u⟩ := y
    have hz : ‖planeHomeo.symm s‖ = 1 := (hC s).1 hy
    rw [_root_.mem_closure_iff]
    intro o ho hyo
    have hr : {r : ℝ | (planeHomeo (r • planeHomeo.symm s), u) ∈ o} ∈ 𝓝 (1 : ℝ) :=
      (ho.preimage ((planeHomeo.continuous.comp
        (continuous_id.smul continuous_const)).prodMk continuous_const)).mem_nhds (by
          show (planeHomeo ((1 : ℝ) • planeHomeo.symm s), u) ∈ o
          rw [one_smul, Homeomorph.apply_symm_apply]
          exact hyo)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hr
    have hnorm : ∀ r : ℝ, 0 ≤ r →
        ‖planeHomeo.symm (planeHomeo (r • planeHomeo.symm s))‖ = r := fun r h0 => by
      rw [Homeomorph.symm_apply_apply, norm_smul, hz, mul_one, Real.norm_of_nonneg h0]
    obtain ⟨r, hrε, hr0, hr1, hi⟩ : ∃ r : ℝ, r ∈ ball (1 : ℝ) ε ∧ 0 ≤ r ∧ r ≠ 1 ∧
        (if r < 1 then u else -u) = i := by
      by_cases hiu : i = u
      · refine ⟨1 - min ε 1 / 2, ?_, by linarith [min_le_right ε 1], ?_, ?_⟩
        · rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [min_le_left ε 1, lt_min hε one_pos]
        · linarith [lt_min hε one_pos]
        · rw [if_pos (by linarith [lt_min hε one_pos]), hiu]
      · refine ⟨1 + ε / 2, ?_, by linarith, by linarith, ?_⟩
        · rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
        · rw [if_neg (by linarith)]
          rcases Int.units_eq_one_or i with rfl | rfl <;>
            rcases Int.units_eq_one_or u with rfl | rfl <;> first | rfl | exact absurd rfl hiu
    refine ⟨_, hball hrε, ⟨(planeHomeo (r • planeHomeo.symm s), u), fun h1 =>
      hr1 ((hnorm r hr0).symm.trans ((hC _).1 h1))⟩, ?_, rfl⟩
    rw [mem_preimage, mem_singleton_iff, sheet]
    simp only [hnorm r hr0]
    exact hi

/-- The point of the unit circle at the angle `w 0`. -/
def windingParam (w : E2) : E2 := !₂[Real.cos (w 0), Real.sin (w 0)]

/-- The plane wound around the unit circle of `Σ`. -/
def windingPlane (w : E2) : E4 := plane (windingParam w)

/-- The wound plane is not injective. -/
theorem not_injective_windingPlane : ¬ Injective windingPlane := by
  intro h
  have h1 : windingPlane (EuclideanSpace.single 0 (2 * Real.pi)) = windingPlane 0 := by
    refine congrArg plane (E2_ext ?_ ?_) <;> simp [windingParam]
  have h2 := congrArg (fun w : E2 => w 0) (h h1)
  simp [Real.pi_ne_zero] at h2

/-- The image of the wound plane lies in the plane. -/
theorem range_windingPlane_subset : range windingPlane ⊆ range plane := by
  rintro _ ⟨w, rfl⟩
  exact ⟨_, rfl⟩

/-- The circle `∂ω` lies on the wound plane. -/
theorem boundary_subset_windingPlane :
    hemisphere '' (𝓡∂ 2).boundary Hemi ⊆ range windingPlane := by
  rintro _ ⟨x, hx, rfl⟩
  rw [boundary_hemi] at hx
  have h2 : x.1.1 2 = 0 := hx
  have h1 : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = 1 := by
    have h := norm_sq_E4 x.1.1
    rw [norm_eq_of_mem_sphere x.1, h2, x.2.1] at h
    linarith
  let z : ℂ := ⟨x.1.1 0, x.1.1 1⟩
  have hn : ‖z‖ = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z, show z.re = x.1.1 0 from rfl, show z.im = x.1.1 1 from rfl]
  have hz : z ≠ 0 := fun h => by simp [h] at hn
  refine ⟨EuclideanSpace.single 0 (Complex.arg z), ?_⟩
  show plane (windingParam _) = x.1.1
  refine E4_ext ?_ ?_ ?_ ?_
  · rw [(plane_apply _).1]
    simp [windingParam, Complex.cos_arg hz, hn, z]
  · rw [(plane_apply _).2.1]
    simp [windingParam, Complex.sin_arg, hn, z]
  · rw [(plane_apply _).2.2.1, h2]
  · rw [(plane_apply _).2.2.2, x.2.1]

/-- The derivative of the wound plane takes values in the plane. -/
theorem range_mfderiv_windingPlane_subset (y : E2) :
    range (fun u => (mfderiv (𝓡 2) (𝓡 4) windingPlane y u : E4)) ⊆
      range fun u => (mfderiv (𝓡 2) (𝓡 4) plane y u : E4) := by
  rintro _ ⟨u, rfl⟩
  have hq : DifferentiableAt ℝ windingParam y := by
    refine differentiableAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp [windingParam] <;> fun_prop
  refine ⟨fderiv ℝ windingParam y u, ?_⟩
  have hc : HasFDerivAt windingPlane (plane.comp (fderiv ℝ windingParam y)) y :=
    plane.hasFDerivAt.comp y hq.hasFDerivAt
  refine (mfderiv_plane y _).trans ?_
  show _ = (mfderiv (𝓡 2) (𝓡 4) windingPlane y u : E4)
  rw [mfderiv_eq_fderiv, hc.fderiv]
  rfl

/-- The hemisphere meets the wound plane only in boundary points. -/
theorem preimage_range_windingPlane_subset :
    hemisphere ⁻¹' range windingPlane ⊆ (𝓡∂ 2).boundary Hemi :=
  (preimage_mono range_windingPlane_subset).trans preimage_range_plane.le

/-- Along the circle the hemisphere is nowhere tangent to the wound plane. -/
theorem normal_windingPlane (x : Hemi) (y : E2) (hxy : hemisphere x = windingPlane y)
    (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    ¬ range (fun v => (mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x v : E4)) ⊆
      range fun u => (mfderiv (𝓡 2) (𝓡 4) windingPlane y u : E4) := by
  intro h
  refine normal x (windingParam y) hxy hx (h.trans ?_)
  rintro _ ⟨u, rfl⟩
  obtain ⟨u', hu'⟩ := range_mfderiv_windingPlane_subset y ⟨u, rfl⟩
  exact ⟨u', ((mfderiv_plane _ u').trans (mfderiv_plane y u').symm).trans hu'⟩

/-- The fold `(a, b, c, d) ↦ (a, 0, c, 0)`. -/
def fold : E4 →L[ℝ] E4 :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (e 0) +
    (EuclideanSpace.proj (2 : Fin 4)).smulRight (e 2)

/-- The hemisphere folded along its meridian, a map onto a half disc. -/
def foldedHemisphere (x : Hemi) : E4 := fold (hemisphere x)

/-- The folded hemisphere is not injective. -/
theorem not_injective_foldedHemisphere : ¬ Injective foldedHemisphere := by
  intro h
  let a : Hemi := ofCoords !₂[0, 1, 0, 0] (by simp) (by simp) (by simp)
  let b : Hemi := ofCoords !₂[0, -1, 0, 0] (by simp) (by simp) (by simp)
  have h1 : foldedHemisphere a = foldedHemisphere b := by
    refine E4_ext ?_ ?_ ?_ ?_ <;> simp [foldedHemisphere, hemisphere, fold, a, b, ofCoords, e]
  have h2 := congrArg (fun x : Hemi => x.1.1 1) (h h1)
  simp [a, b, ofCoords] at h2
  norm_num at h2

/-- The folded hemisphere meets the plane only in boundary points, and those lie on the plane. -/
theorem preimage_range_plane_foldedHemisphere :
    foldedHemisphere ⁻¹' range plane = (𝓡∂ 2).boundary Hemi := by
  rw [boundary_hemi]
  ext x
  refine (mem_range_plane_iff _).trans ?_
  simp [foldedHemisphere, hemisphere, fold, e]

/-- Along its edge the folded hemisphere is nowhere tangent to the plane. -/
theorem normal_foldedHemisphere (x : Hemi) (y : E2) (_ : foldedHemisphere x = plane y)
    (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    ¬ range (fun v => (mfderiv (𝓡∂ 2) (𝓡 4) foldedHemisphere x v : E4)) ⊆
      range fun u => (mfderiv (𝓡 2) (𝓡 4) plane y u : E4) := by
  intro hsub
  have hx2 : x.1.1 2 = 0 := by
    have : x ∈ (𝓡∂ 2).boundary Hemi := hx
    rwa [boundary_hemi] at this
  let v : E2 := -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  obtain ⟨u, hu⟩ := hsub ⟨v, rfl⟩
  have hd : mfderiv (𝓡∂ 2) (𝓡 4) foldedHemisphere x =
      fold.comp (show E2 →L[ℝ] E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x) := by
    have h := mfderiv_comp x (fold.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((isSmoothEmbedding_hemisphere.contMDiff x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, fold.fderiv] at h
    exact h
  have h1 := mfderiv_val_two_neg x hx2
  have h2 : plane u 2 = 0 := (plane_apply u).2.2.1
  rw [← mfderiv_plane y u] at h2
  have h3 := (congrArg (fun p : E4 => p 2) hu).symm.trans h2
  rw [hd] at h3
  have h4 : ∀ w : E4, fold w 2 = w 2 := fun w => by simp [fold, e]
  exact h1.ne ((h4 _).symm.trans h3)

end SingularInstanton.HemisphereComplex
