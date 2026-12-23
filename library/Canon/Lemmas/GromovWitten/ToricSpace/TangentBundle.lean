/-
Holomorphic sections of the pulled back tangent bundle of a toric threefold.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.TangentPoles
import Canon.Lemmas.GromovWitten.ToricSpace.ChangeOfFrame
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The pulled back tangent bundle and vector fields along a map

Let `f` be a holomorphic map of a nodal curve `C` to the toric threefold `X` of a triangulation.
The sections of `f^*TX` are given by coefficients in the frames of the charts.  They are the
holomorphic vector fields along `f`, that is, the holomorphic maps `s` from `C` to the tangent
bundle of `X` such that `s y` is a tangent vector at `f y`.

## Main definitions

* `GromovWitten.ToricTriangulation.fieldsAlong`: the holomorphic vector fields along a map.
* `GromovWitten.ToricTriangulation.tangentSectionEquiv`: they are the sections of `f^*TX`.
-/

open Set
open scoped Manifold Topology

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The change of trivialisations of the tangent bundle is the change of frames. -/
theorem trivializationAt_eq_changeOfFrame (x : X.ComplexPoints)
    (z : TangentBundle 𝓘(ℂ, Fin 3 → ℂ) X.ComplexPoints) :
    (trivializationAt (Fin 3 → ℂ) (TangentSpace 𝓘(ℂ, Fin 3 → ℂ)) x z).2 =
      changeOfFrame (triangleAt z.1) (triangleAt x) z.1 z.2 := by
  rw [TangentBundle.trivializationAt_apply]
  simp [changeOfFrame, fderivWithin_univ]
  rfl

/-- The differential of a chart is the change of frames. -/
theorem mfderiv_chart {σ : Fin X.numTriangles} {x : X.ComplexPoints} (h : x ∈ (chart σ).source) :
    mfderiv 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) (chart σ) x = changeOfFrame (triangleAt x) σ x := by
  refine (mdifferentiableAt_chart (by rwa [← chart_source])).mfderiv.trans ?_
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- Tangent vectors at the same point are equal if they have the same coordinates. -/
theorem tangentBundle_mk_eq_iff {x y : X.ComplexPoints} (h : x = y)
    {v : TangentSpace 𝓘(ℂ, Fin 3 → ℂ) x} {w : TangentSpace 𝓘(ℂ, Fin 3 → ℂ) y} :
    (⟨x, v⟩ : TangentBundle 𝓘(ℂ, Fin 3 → ℂ) X.ComplexPoints) = ⟨y, w⟩ ↔
      (show Fin 3 → ℂ from v) = (show Fin 3 → ℂ from w) := by
  subst h
  exact Bundle.TotalSpace.mk_inj

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {node : κ → Y × Y}
  {f : Y → X.ComplexPoints}

/-- When a vector field along a map is holomorphic. -/
theorem mdifferentiable_fieldAlong_iff (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    {s : ∀ y, TangentSpace 𝓘(ℂ, Fin 3 → ℂ) (f y)} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ).tangent
        (fun y => (⟨f y, s y⟩ : TangentBundle 𝓘(ℂ, Fin 3 → ℂ) X.ComplexPoints)) ↔
      ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) (fun x =>
        changeOfFrame (triangleAt (f x)) (triangleAt (f y)) (f x) (s x)) y := by
  refine forall_congr' fun y => (mdifferentiableAt_totalSpace _ _).trans ?_
  refine (and_iff_right (hf y)).trans ?_
  simp only [trivializationAt_eq_changeOfFrame]

/-- The **holomorphic vector fields along a map** `f` of a nodal curve: a tangent vector at `f y`
for every point `y` of the normalisation, so that the map to the tangent bundle is holomorphic and
has equal values at the two branches of a node. -/
def fieldsAlong (node : κ → Y × Y) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (node k).1 = f (node k).2) :
    Submodule ℂ (∀ y, TangentSpace 𝓘(ℂ, Fin 3 → ℂ) (f y)) where
  carrier := {s | MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ).tangent
      (fun y => (⟨f y, s y⟩ : TangentBundle 𝓘(ℂ, Fin 3 → ℂ) X.ComplexPoints)) ∧
    ∀ k, (⟨f (node k).1, s (node k).1⟩ : TangentBundle 𝓘(ℂ, Fin 3 → ℂ) X.ComplexPoints) =
      ⟨f (node k).2, s (node k).2⟩}
  zero_mem' := ⟨(mdifferentiable_fieldAlong_iff hf).2 fun y => by
      refine (mdifferentiableAt_const (c := (0 : Fin 3 → ℂ))).congr_of_eventuallyEq
        (.of_forall fun x => map_zero _),
    fun k => (tangentBundle_mk_eq_iff (hn k)).2 rfl⟩
  add_mem' {s t} hs ht := ⟨(mdifferentiable_fieldAlong_iff hf).2 fun y =>
      (((mdifferentiable_fieldAlong_iff hf).1 hs.1 y).add
        ((mdifferentiable_fieldAlong_iff hf).1 ht.1 y)).congr_of_eventuallyEq
          (.of_forall fun x => map_add _ _ _),
    fun k => (tangentBundle_mk_eq_iff (hn k)).2 (congrArg₂ (· + ·)
      ((tangentBundle_mk_eq_iff (hn k)).1 (hs.2 k)) ((tangentBundle_mk_eq_iff (hn k)).1 (ht.2 k)))⟩
  smul_mem' c s hs := ⟨(mdifferentiable_fieldAlong_iff hf).2 fun y =>
      (((mdifferentiable_fieldAlong_iff hf).1 hs.1 y).const_smul c).congr_of_eventuallyEq
          (.of_forall fun x => map_smul (changeOfFrame _ _ _) c (s x)),
    fun k => (tangentBundle_mk_eq_iff (hn k)).2 (congrArg (c • ·)
      ((tangentBundle_mk_eq_iff (hn k)).1 (hs.2 k)))⟩

/-- Vector-valued functions are holomorphic if their coordinates are. -/
theorem mdifferentiableAt_coordinates {g : Y → Fin 3 → ℂ} {y : Y} :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) g y ↔
      ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g · i) y := by
  simp only [mdifferentiableAt_iff, continuousAt_pi, forall_and, writtenInExtChartAt,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
  exact and_congr_right fun _ => differentiableWithinAt_pi

open scoped Classical in
/-- The coordinates of a tangent vector in the chart of a triangle, set to `0` off the chart. -/
def tangentCoordinate (σ : Fin X.numTriangles) (i : Fin 3)
    (z : TangentBundle 𝓘(ℂ, Fin 3 → ℂ) X.ComplexPoints) : ℂ :=
  if z.1 ∈ (chart σ).source then
    (mfderiv 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) (chart σ) z.1 z.2 : Fin 3 → ℂ) i else 0

theorem tangentCoordinate_apply {σ : Fin X.numTriangles} {x : X.ComplexPoints}
    (h : x ∈ (chart σ).source) (w : Fin 3 → ℂ) :
    (tangentCoordinate σ · ⟨x, w⟩) = changeOfFrame (triangleAt x) σ x w :=
  funext fun i => (if_pos h).trans (by rw [mfderiv_chart h]; rfl)

theorem tangentCoordinate_eq_zero {σ : Fin X.numTriangles} {x : X.ComplexPoints}
    (h : x ∉ (chart σ).source) (w : Fin 3 → ℂ) (i : Fin 3) : tangentCoordinate σ i ⟨x, w⟩ = 0 :=
  if_neg h

/-- **The sections of the pulled back tangent bundle** are the holomorphic vector fields along the
map: the coefficients in the frame of a triangle are the coordinates in its chart. -/
def tangentSectionEquiv (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (node k).1 = f (node k).2) :
    fieldsAlong node hf hn ≃ₗ[ℂ] tangentSections node f where
  toFun s := ⟨fun σ i y => tangentCoordinate σ i ⟨f y, s.1 y⟩, by
    refine ⟨fun σ i y => ⟨fun h => ?_, fun h => tangentCoordinate_eq_zero h _ i⟩,
      fun σ τ y h h' => ?_, fun σ i k => congrArg (tangentCoordinate σ i) (s.2.2 k)⟩
    · have h1 := (mdifferentiable_fieldAlong_iff hf).1 s.2.1 y
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ))
          (fun x => changeOfFrame (triangleAt (f y)) σ (f x)) y :=
        (((contDiffAt_chart_chartMap (mem_source_triangleAt _) h).fderiv_right (m := 1)
          le_top).differentiableAt (by norm_num)).mdifferentiableAt.comp y
            ((mdifferentiableAt_chart (by
              rw [← chart_source]
              exact mem_source_triangleAt _)).comp y (hf y))
      refine (mdifferentiableAt_coordinates.1 (h2.clm_apply h1) i).congr_of_eventuallyEq ?_
      filter_upwards [eventually_mem_source hf.continuous (mem_source_triangleAt (f y)),
        eventually_mem_source hf.continuous h] with x hx hx'
      exact congrFun ((tangentCoordinate_apply hx' _).trans
        (changeOfFrame_changeOfFrame (mem_source_triangleAt _) hx hx' _).symm) i
    · exact (tangentCoordinate_apply h' _).trans ((changeOfFrame_changeOfFrame
        (mem_source_triangleAt _) h h' _).symm.trans
          (congrArg _ (tangentCoordinate_apply h _)).symm)⟩
  map_add' s t := Subtype.ext <| funext₃ fun σ i y => by
    by_cases h : f y ∈ (chart σ).source
    · exact congrFun ((tangentCoordinate_apply h _).trans ((map_add _ _ _).trans
        (congrArg₂ (· + ·) (tangentCoordinate_apply h _) (tangentCoordinate_apply h _)).symm)) i
    · exact (tangentCoordinate_eq_zero h _ i).trans ((add_zero 0).symm.trans (congrArg₂ (· + ·)
        (tangentCoordinate_eq_zero h _ i) (tangentCoordinate_eq_zero h _ i)).symm)
  map_smul' c s := Subtype.ext <| funext₃ fun σ i y => by
    by_cases h : f y ∈ (chart σ).source
    · exact congrFun ((tangentCoordinate_apply h _).trans
        ((map_smul (changeOfFrame _ _ _) c (show Fin 3 → ℂ from s.1 y)).trans
          (congrArg (c • ·) (tangentCoordinate_apply h _)).symm)) i
    · exact (tangentCoordinate_eq_zero h _ i).trans
        ((smul_zero c).symm.trans (congrArg (c • ·) (tangentCoordinate_eq_zero h _ i)).symm)
  invFun v := ⟨fun y i => v.1 (triangleAt (f y)) i y, by
    refine ⟨(mdifferentiable_fieldAlong_iff hf).2 fun y => ?_, fun k => ?_⟩
    · refine (mdifferentiableAt_coordinates.2 fun i => (v.2.1 (triangleAt (f y)) i y).1
        (mem_source_triangleAt _)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_mem_source hf.continuous (mem_source_triangleAt (f y))] with x hx
      exact (v.2.2.1 _ _ x (mem_source_triangleAt _) hx).symm
    · refine (tangentBundle_mk_eq_iff (hn k)).2 (funext fun i => ?_)
      exact (v.2.2.2 _ i k).trans (congrArg (fun x => v.1 (triangleAt x) i (node k).2) (hn k))⟩
  left_inv s := by
    refine Subtype.ext (funext fun y => ?_)
    refine (tangentCoordinate_apply (mem_source_triangleAt (f y)) (s.1 y)).trans ?_
    rw [changeOfFrame_self]
    rfl
  right_inv v := by
    refine Subtype.ext (funext₃ fun σ i y => ?_)
    by_cases h : f y ∈ (chart σ).source
    · exact congrFun ((tangentCoordinate_apply h _).trans
        (v.2.2.1 _ _ y (mem_source_triangleAt _) h).symm) i
    · exact (tangentCoordinate_eq_zero h _ i).trans ((v.2.1 σ i y).2 h).symm

end GromovWitten.ToricTriangulation
