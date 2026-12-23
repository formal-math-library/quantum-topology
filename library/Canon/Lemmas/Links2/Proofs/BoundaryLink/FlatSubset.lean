/-
The smooth structure of a subset of a manifold which charts flatten onto a model with boundary.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Subsets flattened by charts

Let `S` be a subset of a smooth manifold `M` over the normed space `W`, and let the model `I` of
manifolds with boundary lie in `W` by a linear inclusion `A` with a linear retraction `B`.  If
near each of its points some chart of `M` carries `S` onto the model, then `S` is a smooth
manifold with boundary, and its inclusion into `M` is smooth with injective differentials.

## Main results

* `Published2.Links.BoundaryLink.exists_chart`: the chart of `S` given by a chart of `M`.
* `Published2.Links.BoundaryLink.exists_chartedSpace`: the smooth structure.
-/

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Published2.Links.BoundaryLink

variable {E H W M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace M]
  {S C : Set M} {A : E →L[ℝ] W} {B : W →L[ℝ] E}

open Classical in
/-- A chart `φ` of the surrounding space which carries the set `S` onto the model, included by
`A`, gives a chart of `S` with values in the model. -/
theorem exists_chart (hBA : ∀ v, B (A v) = v) {x : S} {φ : OpenPartialHomeomorph M W}
    (hφ : ∀ y ∈ φ.source, y ∈ S ↔ φ y ∈ A '' range I) :
    ∃ e : OpenPartialHomeomorph S H, e.source = Subtype.val ⁻¹' φ.source ∧
      e.target = {h | A (I h) ∈ φ.target} ∧ (∀ y ∈ e.source, A (I (e y)) = φ y) ∧
      ∀ h ∈ e.target, (e.symm h : M) = φ.symm (A (I h)) := by
  have hS : ∀ h, A (I h) ∈ φ.target → φ.symm (A (I h)) ∈ S := fun h hh =>
    (hφ _ (φ.map_target hh)).2 ⟨I h, mem_range_self h, (φ.right_inv hh).symm⟩
  let inv : H → S := fun h => if hh : A (I h) ∈ φ.target then ⟨_, hS h hh⟩ else x
  have hinv : ∀ h, A (I h) ∈ φ.target → (inv h : M) = φ.symm (A (I h)) := fun h hh => by
    simp only [inv, dif_pos hh]
  have hto : ∀ y : S, (y : M) ∈ φ.source → A (I (I.symm (B (φ y)))) = φ y := fun y hy => by
    obtain ⟨_, ⟨h, rfl⟩, hh⟩ := (hφ _ hy).1 y.2
    rw [← hh, hBA, I.left_inv]
  have hval : Continuous (Subtype.val : S → M) := continuous_subtype_val
  refine ⟨{
    toFun := fun y => I.symm (B (φ y))
    invFun := inv
    source := Subtype.val ⁻¹' φ.source
    target := {h | A (I h) ∈ φ.target}
    map_source' := fun y hy => by
      rw [mem_ofPred_eq, hto y hy]
      exact φ.map_source hy
    map_target' := fun h hh => by
      rw [mem_preimage, hinv h hh]
      exact φ.map_target hh
    left_inv' := fun y hy => Subtype.ext (by
      rw [hinv _ (by rw [hto y hy]; exact φ.map_source hy), hto y hy, φ.left_inv hy])
    right_inv' := fun h hh => by
      rw [hinv h hh, φ.right_inv hh, hBA, I.left_inv]
    open_source := φ.open_source.preimage hval
    open_target := φ.open_target.preimage (A.continuous.comp I.continuous)
    continuousOn_toFun := I.continuous_symm.comp_continuousOn (B.continuous.comp_continuousOn
      (φ.continuousOn.comp hval.continuousOn fun _ hy => hy))
    continuousOn_invFun := by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      exact (φ.continuousOn_symm.comp (A.continuous.comp I.continuous).continuousOn
        fun _ hh => hh).congr fun h hh => hinv h hh }, rfl, rfl, hto, hinv⟩

variable [ChartedSpace W M]

/-- **A subset flattened by charts is a manifold with boundary.**  If near each point of `S` a
chart of `M` carries `S` onto the model, then `S` has a smooth structure for which its inclusion
is smooth with injective differentials.  If these charts carry exactly the points of `C` to the
boundary of the model, then `C` is the boundary. -/
theorem exists_chartedSpace (hBA : ∀ v, B (A v) = v)
    (h : ∀ x : S, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, W) ∞ M, (x : M) ∈ φ.source ∧
      (∀ y ∈ φ.source, y ∈ S ↔ φ y ∈ A '' range I) ∧
      (B (φ x) ∈ frontier (range I) ↔ (x : M) ∈ C)) :
    ∃ (_ : ChartedSpace H S) (_ : IsManifold I ∞ S),
      ContMDiff I 𝓘(ℝ, W) ∞ (Subtype.val : S → M) ∧
      (∀ x : S, Injective (mfderiv I 𝓘(ℝ, W) (Subtype.val : S → M) x)) ∧
      I.boundary S = Subtype.val ⁻¹' C := by
  choose φ hφ hxφ hφS hφC using h
  choose e hes het he hei using fun x : S => exists_chart hBA (x := x) (hφS x)
  let cs : ChartedSpace H S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := fun x => by rw [hes]; exact hxφ x
      chart_mem_atlas := fun x => mem_range_self x }
  have hIe : ∀ x, ∀ y ∈ (e x).source, I (e x y) = B (φ x y) := fun x y hy => by
    rw [← he x y hy, hBA]
  have hAs : ∀ x u, u ∈ range I → I.symm u ∈ (e x).target → A u ∈ (φ x).target := by
    rintro x _ ⟨h, rfl⟩ hh
    rw [I.left_inv, het] at hh
    exact hh
  have hm : IsManifold I ∞ S := by
    refine isManifold_of_contDiffOn I ∞ S ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have h1 : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ (φ b ∘ (φ a).symm)
        ((φ a).target ∩ (φ a).symm ⁻¹' (φ b).source) :=
      (contMDiffOn_of_mem_maximalAtlas (hφ b)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (hφ a)).mono inter_subset_left) fun u hu => hu.2
    refine ((B.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h1)).comp
      A.contDiff.contDiffOn fun u hu => ?_).congr fun u hu => ?_
    · obtain ⟨hu1, hur⟩ := hu
      have hu2 := hAs a u hur hu1.1
      refine ⟨hu2, ?_⟩
      have h2 := hei a _ hu1.1
      rw [I.right_inv hur] at h2
      have h3 : (e a).symm (I.symm u) ∈ (e b).source := hu1.2
      rw [hes, mem_preimage, h2] at h3
      exact h3
    · obtain ⟨hu1, hur⟩ := hu
      have h2 := hei a _ hu1.1
      rw [I.right_inv hur] at h2
      have h3 : (e a).symm (I.symm u) ∈ (e b).source := hu1.2
      show I (e b ((e a).symm (I.symm u))) = B (φ b ((φ a).symm (A u)))
      rw [hIe b _ h3, h2]
  have hext : ∀ x : S, ∀ y ∈ (e x).source, extChartAt I x y = B (φ x y) := fun x y hy => hIe x y hy
  have hval : ∀ x : S, ContMDiffAt I 𝓘(ℝ, W) ∞ (Subtype.val : S → M) x := fun x => by
    have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x) x := contMDiffAt_extChartAt
    have h2 : ContMDiffAt I 𝓘(ℝ, W) ∞ (A ∘ extChartAt I x) x := A.contMDiff.contMDiffAt.comp x h1
    have hx : x ∈ (e x).source := mem_chart_source H x
    have h3 : ∀ y ∈ (e x).source, A (extChartAt I x y) = φ x y := fun y hy => he x y hy
    refine ((contMDiffAt_symm_of_mem_maximalAtlas (hφ x) ?_).comp x h2).congr_of_eventuallyEq ?_
    · show A (extChartAt I x x) ∈ (φ x).target
      rw [h3 x hx]
      exact (φ x).map_source (hxφ x)
    · filter_upwards [(e x).open_source.mem_nhds hx] with y hy
      rw [hes] at hy
      show (y : M) = (φ x).symm (A (extChartAt I x y))
      rw [h3 y (by rw [hes]; exact hy), (φ x).left_inv hy]
  refine ⟨cs, hm, hval, fun x => ?_, ?_⟩
  · have hx : x ∈ (e x).source := mem_chart_source H x
    have h1 : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, E) (B ∘ φ x) (x : M) :=
      (B.contMDiff.contMDiffAt.comp (x : M)
        (contMDiffAt_of_mem_maximalAtlas (hφ x) (hxφ x))).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp x h1 ((hval x).mdifferentiableAt (by simp))
    have h3 : (B ∘ φ x) ∘ (Subtype.val : S → M) =ᶠ[𝓝 x] extChartAt I x := by
      filter_upwards [(e x).open_source.mem_nhds hx] with y hy
      exact (hext x y hy).symm
    rw [h3.mfderiv_eq] at h2
    have h4 : Injective (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x) :=
      (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective
    rw [h2] at h4
    exact Injective.of_comp h4
  · ext x
    rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      hext x x (mem_chart_source H x)]
    exact hφC x

end Published2.Links.BoundaryLink

end
