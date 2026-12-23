/-
Fields of orientations on the real line with charts that are junk outside of their domains, and on
the half-line.
-/
import Canon.Lemmas.Manifold.ModelSpace
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Fields of orientations of tangent spaces

A chart of a manifold is a function on all of it, of which only the restriction to the domain of
the chart matters.  On the line of this file the chart at `x ≠ 0` is the identity on a short
interval about `x` that misses the origin, and the reflection `y ↦ -y` outside of it.  All changes
of charts are restrictions of the identity, so this is the real line, and a field of orientations
that is constant near every point when read in charts is constant.  This would fail if the changes
of tangent coordinates were read at the centre of the chart they lead to.  On the half-line it would
fail if nothing were asked at the boundary point.

## Main definition and results

* `Manifold.ShortChartLine`: the line.
* `Manifold.ShortChartLine.eq_of_eventually_map_tangentCoordChange`: its fields of orientations.
* `Manifold.ShortChartLine.exists_ne_of_centre`: a field that changes its sign at the origin.
* `Manifold.exists_halfLine_ne_of_interior`: a field that changes its sign at the boundary point.
-/

open scoped Manifold Topology
open Set Filter Module

noncomputable section

namespace Manifold

/-- A copy of the real line, with the charts `ShortChartLine.chart`. -/
def ShortChartLine : Type := ℝ

namespace ShortChartLine

instance : TopologicalSpace ShortChartLine := inferInstanceAs (TopologicalSpace ℝ)

instance : PreconnectedSpace ShortChartLine := inferInstanceAs (PreconnectedSpace ℝ)

/-- A real number as a point of the line. -/
def of (x : ℝ) : ShortChartLine := x

/-- The domain of the chart at `x`: a short interval about `x` that misses the origin, and the
whole line for `x = 0`. -/
def domain (x : ℝ) : Set ℝ := {y | |y - x| < |x| / 2 ∨ x = 0}

theorem isOpen_domain (x : ℝ) : IsOpen (domain x) :=
  (isOpen_lt (f := fun y : ℝ => |y - x|) (by fun_prop) continuous_const).union isOpen_const

theorem mem_domain (x : ℝ) : x ∈ domain x := by
  by_cases h : x = 0
  · exact .inr h
  · exact .inl (by simpa using abs_pos.2 h)

open Classical in
/-- The coordinate at `x`: the identity on its domain, and the reflection outside. -/
def coord (x y : ℝ) : ℝ := if y ∈ domain x then y else -y

theorem coord_of_mem {x y : ℝ} (h : y ∈ domain x) : coord x y = y := if_pos h

/-- The chart at `x`, the identity of its domain. -/
def chart (x : ℝ) : OpenPartialHomeomorph ShortChartLine ℝ where
  toFun := coord x
  invFun := coord x
  source := domain x
  target := domain x
  map_source' y hy := by rwa [coord_of_mem hy]
  map_target' y hy := by rwa [coord_of_mem hy]
  left_inv' y hy := by rw [coord_of_mem hy, coord_of_mem hy]
  right_inv' y hy := by rw [coord_of_mem hy, coord_of_mem hy]
  open_source := isOpen_domain x
  open_target := isOpen_domain x
  continuousOn_toFun := continuousOn_id.congr fun _ hy => coord_of_mem hy
  continuousOn_invFun := continuousOn_id.congr fun _ hy => coord_of_mem hy

instance : ChartedSpace ℝ ShortChartLine where
  atlas := range chart
  chartAt := chart
  mem_chart_source := mem_domain
  chart_mem_atlas := mem_range_self

instance : IsManifold 𝓘(ℝ, ℝ) 1 ShortChartLine := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  refine contDiffOn_id.congr fun z hz => ?_
  have h : z ∈ domain x ∧ coord x z ∈ domain y := hz.1
  show coord y (coord x z) = z
  rw [coord_of_mem h.2, coord_of_mem h.1]

/-- Where two charts are defined they have the same tangent coordinates. -/
theorem tangentCoordChange_of_mem {x y z : ℝ} (hx : z ∈ domain x) (hy : z ∈ domain y) (v : ℝ) :
    tangentCoordChange 𝓘(ℝ, ℝ) (of x) (of y) (of z) v = v := by
  rw [tangentCoordChange_def]
  have e : extChartAt 𝓘(ℝ, ℝ) (of x) (of z) = z := coord_of_mem hx
  have h : extChartAt 𝓘(ℝ, ℝ) (of y) ∘ (extChartAt 𝓘(ℝ, ℝ) (of x)).symm =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_domain x).mem_nhds hx, (isOpen_domain y).mem_nhds hy] with w hw hw'
    show coord y (coord x w) = w
    rw [coord_of_mem hw, coord_of_mem hw']
  rw [e, modelWithCornersSelf_coe, range_id, fderivWithin_univ, h.fderiv_eq, fderiv_id]
  rfl

/-- At the origin, which is outside of their domains, the formulas of the other charts reverse the
tangent coordinates. -/
theorem tangentCoordChange_zero {x : ℝ} (hx : x ≠ 0) (v : ℝ) :
    tangentCoordChange 𝓘(ℝ, ℝ) (of x) (of 0) (of 0) v = -v := by
  rw [tangentCoordChange_def]
  have hn : ∀ᶠ w in 𝓝 (0 : ℝ), coord x w = -w := by
    filter_upwards [(isOpen_lt (f := fun _ : ℝ => |x| / 2) (g := fun y : ℝ => |y - x|)
      continuous_const (by fun_prop)).mem_nhds (by simpa using abs_pos.2 hx)] with w hw
    exact if_neg (by rintro (h | h); exacts [lt_asymm h hw, hx h])
  have e : extChartAt 𝓘(ℝ, ℝ) (of x) (of 0) = 0 := hn.self_of_nhds.trans neg_zero
  have h : extChartAt 𝓘(ℝ, ℝ) (of 0) ∘ (extChartAt 𝓘(ℝ, ℝ) (of x)).symm =ᶠ[𝓝 0] fun w => -w := by
    filter_upwards [hn] with w hw
    show coord 0 (coord x w) = -w
    rw [hw, coord_of_mem (.inr rfl)]
  rw [e, modelWithCornersSelf_coe, range_id, fderivWithin_univ, h.fderiv_eq, fderiv_fun_neg,
    fderiv_fun_id]
  rfl

/-- A field of orientations of the tangent spaces that is locally constant when read in charts is
constant. -/
theorem eq_of_eventually_map_tangentCoordChange
    (f : ∀ x : ShortChartLine, Orientation ℝ (TangentSpace 𝓘(ℝ, ℝ) x) (Fin (finrank ℝ ℝ)))
    (hf : ∀ x₀ : ShortChartLine, ∀ᶠ x in 𝓝 x₀,
      ∃ A : TangentSpace 𝓘(ℝ, ℝ) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) x₀,
        (∀ v, A v = tangentCoordChange 𝓘(ℝ, ℝ) x x₀ x v) ∧
          Orientation.map (Fin (finrank ℝ ℝ)) A (f x) = f x₀)
    (x y : ShortChartLine) : f x = f y := by
  let g : ShortChartLine → Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := f
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x₀
    filter_upwards [hf x₀, (isOpen_domain x₀).mem_nhds (mem_domain x₀)] with x ⟨A, hA, hx⟩ hxd
    have hA' : A = LinearEquiv.refl ℝ ℝ := LinearEquiv.ext fun v =>
      (hA v).trans (tangentCoordChange_of_mem (mem_domain x) hxd v)
    rw [hA'] at hx
    exact (DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := ℝ) (Fin (finrank ℝ ℝ)))
      (g x)).symm.trans hx
  exact hg.apply_eq_of_preconnectedSpace x y

/-- With the changes of tangent coordinates read at `x₀` in place of `x`, a field of orientations
could change its sign at the origin. -/
theorem exists_ne_of_centre :
    ∃ f : ∀ x : ShortChartLine, Orientation ℝ (TangentSpace 𝓘(ℝ, ℝ) x) (Fin (finrank ℝ ℝ)),
      (∀ x₀ : ShortChartLine, ∀ᶠ x in 𝓝 x₀,
        ∃ A : TangentSpace 𝓘(ℝ, ℝ) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) x₀,
          (∀ v, A v = tangentCoordChange 𝓘(ℝ, ℝ) x x₀ x₀ v) ∧
            Orientation.map (Fin (finrank ℝ ℝ)) A (f x) = f x₀) ∧
      f (of 0) ≠ f (of 1) := by
  classical
  obtain ⟨c⟩ := nonempty_orientation_fin_finrank ℝ
  have hneg : Orientation.map (Fin (finrank ℝ ℝ)) (LinearEquiv.neg ℝ) c = -c := by
    refine (Orientation.map_eq_neg_iff_det_neg c _ (Fintype.card_fin _)).2 ?_
    rw [LinearMap.det_ring]
    norm_num
  have hid : ∀ w, Orientation.map (Fin (finrank ℝ ℝ)) (LinearEquiv.refl ℝ ℝ) w = w :=
    DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := ℝ) (Fin (finrank ℝ ℝ)))
  let s : ℝ → Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := fun x => if x = 0 then -c else c
  have h0 : s 0 = -c := if_pos rfl
  have hs : ∀ {x : ℝ}, x ≠ 0 → s x = c := fun hx => if_neg hx
  have ho : ∀ x₀ : ℝ, ∀ᶠ x : ℝ in 𝓝 x₀, ∃ A : ℝ ≃ₗ[ℝ] ℝ,
      (∀ v, A v = tangentCoordChange 𝓘(ℝ, ℝ) (of x) (of x₀) (of x₀) v) ∧
        Orientation.map (Fin (finrank ℝ ℝ)) A (s x) = s x₀ := fun x₀ => by
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x = 0
      · subst hx
        exact ⟨.refl ℝ ℝ, fun v =>
          (tangentCoordChange_of_mem (mem_domain 0) (mem_domain 0) v).symm, hid _⟩
      · exact ⟨.neg ℝ, fun v => (tangentCoordChange_zero hx v).symm, by rw [hs hx, hneg, h0]⟩
    · filter_upwards [(isOpen_lt (f := fun x : ℝ => |x₀ - x|) (g := fun x => |x| / 2) (by fun_prop)
        (by fun_prop)).mem_nhds (by simpa using abs_pos.2 hx₀),
        isOpen_compl_singleton.mem_nhds hx₀] with x hx hx0
      exact ⟨.refl ℝ ℝ, fun v => (tangentCoordChange_of_mem (.inl hx) (mem_domain x₀) v).symm,
        by rw [hid, hs hx0, hs hx₀]⟩
  exact ⟨s, ho, fun h => Module.Ray.ne_neg_self c ((hs one_ne_zero).symm.trans (h.symm.trans h0))⟩

end ShortChartLine

/-- A field of orientations of the tangent spaces of the half-line that is constant near every
interior point could change its sign at the boundary point. -/
theorem exists_halfLine_ne_of_interior :
    ∃ f : ∀ x : EuclideanHalfSpace 1, Orientation ℝ (TangentSpace (𝓡∂ 1) x)
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))),
      (∀ x₀ : EuclideanHalfSpace 1, (𝓡∂ 1).IsInteriorPoint x₀ → ∀ᶠ x in 𝓝 x₀,
        ∃ A : TangentSpace (𝓡∂ 1) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x₀,
          (∀ v, A v = tangentCoordChange (𝓡∂ 1) x x₀ x v) ∧
            Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) A (f x) = f x₀) ∧
      f ⟨0, le_rfl⟩ ≠ f ⟨EuclideanSpace.single 0 1, by simp⟩ := by
  obtain ⟨c⟩ := nonempty_orientation_fin_finrank (EuclideanSpace ℝ (Fin 1))
  have hid := DFunLike.congr_fun (Orientation.map_refl (R := ℝ)
    (M := EuclideanSpace ℝ (Fin 1)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))))
  let s : EuclideanHalfSpace 1 → Orientation ℝ (EuclideanSpace ℝ (Fin 1))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := fun x => if 0 < x.1 0 then c else -c
  refine ⟨s, fun x₀ hx₀ => ?_, fun h => ?_⟩
  · have h₀ : 0 < x₀.1 0 := by
      have h : x₀.1 ∈ interior (range (𝓡∂ 1)) := hx₀
      rwa [show range (𝓡∂ 1) = _ from range_euclideanHalfSpace 1, interior_halfSpace] at h
    have hc : Continuous fun x : EuclideanHalfSpace 1 => x.1 0 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h₀)] with x hx
    refine ⟨LinearEquiv.refl ℝ _, fun v => (tangentCoordChange_modelSpace (𝓡∂ 1) x x₀ v).symm, ?_⟩
    have e : s x = s x₀ := by simp only [s, if_pos hx, if_pos h₀]
    exact (hid _).trans e
  · have h' : s ⟨EuclideanSpace.single 0 1, by simp⟩ = s ⟨0, le_rfl⟩ := h.symm
    simp only [s] at h'
    rw [if_pos (by simp), if_neg (by simp)] at h'
    exact Module.Ray.ne_neg_self c h'

end Manifold

end
