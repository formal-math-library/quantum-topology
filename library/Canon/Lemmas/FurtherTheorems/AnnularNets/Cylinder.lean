import Canon.Lemmas.BordismPresentation.StringNet.Normal.SquareLocal
import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map
import Mathlib.Topology.Covering.AddCircle

/-!
# The cylinder

The circle of length one times the line is an oriented piecewise-linear surface: the local inverses
of the quotient map of the plane are its positive charts. Rectangles of width less than one are
discs in it.

## Main definitions and results

* `FurtherTheorems.AnnularNets.Cylinder`, `proj`, `orientation`: the surface.
* `FurtherTheorems.AnnularNets.isEmbeddedDisc_proj`: affine discs.
* `FurtherTheorems.AnnularNets.isPlaneChart_proj`: the quotient map is a chart on narrow sets.
-/

namespace FurtherTheorems.AnnularNets

open Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

/-- The cylinder: pairs of a point of the circle of length one and a height. -/
def Cylinder : Type :=
  AddCircle (1 : ℝ) × ℝ

/-- Its topology, that of the product. -/
noncomputable instance : TopologicalSpace Cylinder :=
  inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ) × ℝ))

instance : T2Space Cylinder :=
  inferInstanceAs (T2Space (AddCircle (1 : ℝ) × ℝ))

/-- The quotient map from the plane. -/
noncomputable def proj (z : ℂ) : Cylinder :=
  ((z.re : AddCircle (1 : ℝ)), z.im)

theorem isLocalHomeomorph_proj : IsLocalHomeomorph proj := by
  refine IsLocalHomeomorph.mk _ fun z => ?_
  obtain ⟨e, he, he'⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) z.re
  refine ⟨Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    e.prod (OpenPartialHomeomorph.refl ℝ), ⟨mem_univ _, he, mem_univ _⟩, fun w _ => ?_⟩
  exact Prod.ext (congrFun he' _) rfl

theorem continuous_proj : Continuous proj :=
  isLocalHomeomorph_proj.continuous

theorem surjective_proj : Function.Surjective proj := by
  rintro ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H x => exact ⟨⟨x, b⟩, rfl⟩

/-- Two points of the plane with one image have one height and differ by an integer. -/
theorem proj_eq_iff {z w : ℂ} : proj z = proj w ↔ (∃ m : ℤ, z.re - w.re = m) ∧ z.im = w.im := by
  refine Prod.ext_iff.trans (and_congr_left fun _ => ?_)
  change (z.re : AddCircle (1 : ℝ)) = w.re ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

/-- The charts of the cylinder: the local inverses of the quotient map. -/
noncomputable instance : ChartedSpace ℂ Cylinder where
  atlas := {e | ∀ p ∈ e.source, proj (e p) = p}
  chartAt p := (isLocalHomeomorph_proj (surjective_proj p).choose).choose.symm
  mem_chart_source p := by
    obtain ⟨h, he⟩ := (isLocalHomeomorph_proj (surjective_proj p).choose).choose_spec
    have := OpenPartialHomeomorph.map_source _ h
    rwa [← congrFun he, (surjective_proj p).choose_spec] at this
  chart_mem_atlas p q hq := by
    obtain ⟨-, he⟩ := (isLocalHomeomorph_proj (surjective_proj p).choose).choose_spec
    exact (congrFun he _).trans (OpenPartialHomeomorph.right_inv _ hq)

/-- The translation by a vector. -/
noncomputable def translation (c : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  AffineMap.id ℝ ℂ + AffineMap.const ℝ ℂ c

theorem translation_apply (c z : ℂ) : translation c z = z + c := by
  simp [translation]

/-- A continuous lift of the quotient map is near a point a translation. -/
theorem eventually_eq_translation {f : ℂ → ℂ} {x : ℂ} (hf : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 x, proj (f y) = proj y) : ∀ᶠ y in 𝓝 x, f y = translation (f x - x) y := by
  obtain ⟨e, hx, he⟩ := isLocalHomeomorph_proj x
  have hg : ContinuousAt (fun y => f y - (f x - x)) x := hf.sub continuousAt_const
  filter_upwards [h, e.open_source.mem_nhds hx,
    hg.preimage_mem_nhds (t := e.source) (e.open_source.mem_nhds (by simpa using hx))]
    with y hy hys hgs
  have hp : proj (f y - (f x - x)) = proj y := by
    obtain ⟨⟨m, hm⟩, hi⟩ := proj_eq_iff.1 hy
    obtain ⟨⟨n, hn⟩, hj⟩ := proj_eq_iff.1 h.self_of_nhds
    refine proj_eq_iff.2 ⟨⟨m - n, ?_⟩, ?_⟩
    · push_cast
      simp only [Complex.sub_re]
      linarith
    · simp only [Complex.sub_im]
      linarith
  rw [translation_apply]
  linear_combination e.injOn hgs hys (by rwa [← he])

/-- The changes of charts are locally translations. -/
theorem transition_eventually {e e' : OpenPartialHomeomorph Cylinder ℂ}
    (he : ∀ p ∈ e.source, proj (e p) = p) (he' : ∀ p ∈ e'.source, proj (e' p) = p) {x : ℂ}
    (hx : x ∈ (e.symm ≫ₕ e').source) :
    ∀ᶠ y in 𝓝 x, (e.symm ≫ₕ e') y = translation ((e.symm ≫ₕ e') x - x) y := by
  refine eventually_eq_translation ((e.symm ≫ₕ e').continuousAt hx) ?_
  filter_upwards [(e.symm ≫ₕ e').open_source.mem_nhds hx] with y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, he' _ hy.2]
  conv_rhs => rw [← e.right_inv hy.1]
  exact (he _ (e.map_target hy.1)).symm

instance : HasGroupoid Cylinder (PL.plGroupoid 𝓘(ℝ, ℂ)) where
  compatible {e e'} he he' := by
    refine PL.mem_plGroupoid.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact PL.isAffineSelectionAt_of_eventually_eq_affine _ (transition_eventually he he' hx)
    · have hx' : x ∈ (e'.symm ≫ₕ e).source := by
        rw [← OpenPartialHomeomorph.symm_source,
            OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm] at hx
        exact hx
      exact PL.isAffineSelectionAt_of_eventually_eq_affine _ (transition_eventually he' he hx')

/-- The orientation of the cylinder: all local inverses of the quotient map are positive. -/
noncomputable def orientation : SurfaceOrientation Cylinder where
  charts := atlas ℂ Cylinder
  subset_maximalAtlas := StructureGroupoid.subset_maximalAtlas _
  exists_chart x := ⟨chartAt ℂ x, chart_mem_atlas ℂ x, mem_chart_source ℂ x⟩
  compatible e he e' he' x hx := by
    have hx' : e x ∈ (e.symm ≫ₕ e').source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨e.map_source hx.1, by rw [mem_preimage, e.left_inv hx.1]; exact hx.2⟩
    refine ⟨_, transition_eventually he he' hx', {translation ((e.symm ≫ₕ e') (e x) - e x)},
      fun a ha => ?_, fun y hy => ⟨_, Finset.mem_singleton_self _, hy⟩⟩
    rw [Finset.mem_singleton] at ha
    subst ha
    simp [translation]

/-- The quotient map read in a chart is near a point a translation. -/
theorem chart_proj_eventually {e : OpenPartialHomeomorph Cylinder ℂ}
    (he : ∀ p ∈ e.source, proj (e p) = p) {z : ℂ} (hz : proj z ∈ e.source) :
    ∀ᶠ y in 𝓝 z, e (proj y) = translation (e (proj z) - z) y := by
  refine eventually_eq_translation (f := fun y => e (proj y))
    ((e.continuousAt hz).comp continuous_proj.continuousAt) ?_
  filter_upwards [continuous_proj.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)]
    with y hy
  exact he _ hy

/-- An affine map into the plane followed by the quotient map is piecewise linear. -/
theorem isPLMap_proj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (P : Set V) (a : V →ᵃ[ℝ] ℂ) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict (proj ∘ a)) := by
  have ha : Continuous a := a.continuous_of_finiteDimensional
  refine ⟨(continuous_proj.comp ha).comp continuous_subtype_val, fun e he p hp => ?_⟩
  have hp₀ := mem_chart_source ℂ (proj (a p))
  have hmem : (chartAt ℂ (proj (a p))).symm ≫ₕ e ∈ PL.plGroupoid 𝓘(ℝ, ℂ) :=
    (PL.plGroupoid _).compatible_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas ℂ _)) he
  have hx : chartAt ℂ (proj (a p)) (proj (a p)) ∈
      ((chartAt ℂ (proj (a p))).symm ≫ₕ e).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨OpenPartialHomeomorph.map_source _ hp₀, by
      rw [mem_preimage, OpenPartialHomeomorph.left_inv _ hp₀]; exact hp⟩
  have hc : ContinuousAt (fun q : P => proj (a q)) p :=
    ((continuous_proj.comp ha).comp continuous_subtype_val).continuousAt
  have hsel : PL.IsAffineSelectionAt (Subtype.val : P → V)
      (fun q => chartAt ℂ (proj (a p)) (proj (a q))) p := by
    refine PL.isAffineSelectionAt_of_eventually_eq_affine
      ((translation (chartAt ℂ (proj (a p)) (proj (a p)) - a p)).comp a) ?_
    exact (ha.comp continuous_subtype_val).continuousAt.eventually
      (chart_proj_eventually (chart_mem_atlas ℂ (proj (a p)) :) hp₀)
  refine ((hmem.1 _ hx).comp (f' := fun q : P => chartAt ℂ (proj (a p)) (proj (a q))) hsel
    (ContinuousAt.comp (g := chartAt ℂ (proj (a p)))
      (OpenPartialHomeomorph.continuousAt _ hp₀) hc)).congr_of_eventuallyEq ?_
  filter_upwards [hc.preimage_mem_nhds ((chartAt ℂ (proj (a p))).open_source.mem_nhds hp₀)]
    with q hq
  exact congrArg e ((chartAt ℂ (proj (a p))).left_inv hq).symm

/-- An affine map of positive determinant followed by the quotient map is positive. -/
theorem isPositiveAt_proj {a : ℂ →ᵃ[ℝ] ℂ} (ha : 0 < LinearMap.det a.linear) (z : ℂ) :
    orientation.IsPositiveAt (proj ∘ a) z := by
  intro e he hz
  refine ⟨_, a.continuous_of_finiteDimensional.continuousAt.eventually
    (chart_proj_eventually he hz), {(translation (e (proj (a z)) - a z)).comp a},
    fun b hb => ?_, fun y hy => ⟨_, Finset.mem_singleton_self _, hy⟩⟩
  rw [Finset.mem_singleton] at hb
  subst hb
  simpa [translation] using ha

/-- Straight paths are piecewise linear. -/
theorem isPLPath_proj (a : ℝ →ᵃ[ℝ] ℂ) : IsPLPath (proj ∘ a) :=
  isPLMap_proj _ a

/-- The quotient map is injective on sets of width less than one. -/
theorem injOn_proj {K : Set ℂ} (hK : ∀ z ∈ K, ∀ w ∈ K, z.re - w.re < 1) : InjOn proj K := by
  intro z hz w hw h
  obtain ⟨⟨m, hm⟩, him⟩ := proj_eq_iff.1 h
  have h₁ := hK z hz w hw
  have h₂ := hK w hw z hz
  have h₃ : m < 1 := by exact_mod_cast hm ▸ h₁
  have h₄ : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
  obtain rfl : m = 0 := by omega
  exact Complex.ext (by simpa [sub_eq_zero] using hm) him

/-- **Affine discs**: an affine map of positive determinant that carries the square to a set of
width less than one. -/
theorem isEmbeddedDisc_proj {a : ℂ →ᵃ[ℝ] ℂ} (ha : 0 < LinearMap.det a.linear) {U : Set Cylinder}
    (hK : ∀ z ∈ unitSquare, ∀ w ∈ unitSquare, (a z).re - (a w).re < 1)
    (hU : MapsTo (proj ∘ a) unitSquare U) : IsEmbeddedDisc orientation U (proj ∘ a) where
  isPLMap := isPLMap_proj _ a
  injOn := by
    obtain ⟨b, rfl, -⟩ := exists_affineEquiv a ha
    refine (injOn_proj (K := b '' unitSquare) ?_).comp b.injective.injOn (mapsTo_image _ _)
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    exact hK z hz w hw
  mapsTo := hU
  positive z _ := isPositiveAt_proj ha z

/-- The quotient map is a plane chart on every open convex set of width less than one. -/
theorem isPlaneChart_proj {O : Set ℂ} (hO : IsOpen O) (hc : Convex ℝ O)
    (hw : ∀ z ∈ O, ∀ w ∈ O, z.re - w.re < 1) : IsPlaneChart orientation proj O where
  isOpen := hO
  convex := hc
  injOn := injOn_proj hw
  isOpen_image := isLocalHomeomorph_proj.isOpenMap _ hO
  disc _ ha hsub := isEmbeddedDisc_proj ha
    (fun _ hz _ hz' => hw _ (hsub (mem_image_of_mem _ hz)) _ (hsub (mem_image_of_mem _ hz')))
    fun _ hz => mem_image_of_mem _ (hsub (mem_image_of_mem _ hz))

end FurtherTheorems.AnnularNets
