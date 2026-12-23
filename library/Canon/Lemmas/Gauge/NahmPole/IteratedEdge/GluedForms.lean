/-
Forms with values in the adjoint bundle on the interior, given in charts.
-/
import Canon.Lemmas.Gauge.MatrixBundle.CovariantComplex
import Canon.Lemmas.Gauge.NahmPole.AdaptedChart
import Canon.Lemmas.Gauge.NahmPole.Components

/-!
# Adjoint forms given in charts

Forms in the coordinates of the oriented charts, each inside a member of the trivialising cover,
that obey the rules of change of coordinates and of the trivialisation, are those of one form on the
interior with values in the adjoint bundle.

## Main result

* `ComparisonTheorems.IteratedEdge.exists_adjointForm`: that form.
-/

open Set Filter KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace ComparisonTheorems.IteratedEdge

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The coordinates of the points of the interior. -/
def interiorCoords (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (x : interiorOpens W) :
    Coord :=
  coords φ x

/-- They are smooth. -/
theorem contMDiffAt_interiorCoords (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {x : interiorOpens W} (hx : (x : W) ∈ φ.source) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, Coord) ∞ (interiorCoords φ) x :=
  ((contMDiffOn_coords hφ).contMDiffAt (φ.open_source.mem_nhds hx)).comp x
    contMDiff_subtype_val.contMDiffAt

/-- The coordinates of an interior point are those with `y > 0`. -/
theorem interiorCoords_mem (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {x : interiorOpens W}
    (hx : (x : W) ∈ φ.source) : interiorCoords φ x ∈ domain φ ∩ {z | 0 < z 3} :=
  ⟨coords_mem_domain hx, (param_mem_interior_iff hφ (coords_mem_domain hx)).1 (by
    rw [param_coords hx]; exact x.2)⟩

/-- Their differential takes the coordinate frame to the standard one. -/
theorem mfderiv_interiorCoords_frame (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) (h : param φ z ∈ interiorOpens W) (μ : Fin 4) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Coord) (interiorCoords φ) ⟨param φ z, h⟩ (frame φ z μ) =
      (Pi.single μ 1 : Coord) := by
  have hz3 := (param_mem_interior_iff hφ hz).1 h
  have hdn : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hz3⟩) inter_subset_left
  have hc : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, Coord) (coords φ) (param φ z) :=
    ((contMDiffOn_coords hφ).contMDiffAt
      (φ.open_source.mem_nhds (param_mem_source hz))).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (⟨param φ z, h⟩ : interiorOpens W) hc
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rw [Manifold.mfderiv_opens_subtype_val] at h1
  have h2 := mfderiv_comp_mfderivWithin z hc
    (((contMDiffOn_param hφ) z hz).mdifferentiableWithinAt (by simp))
    ((uniqueDiffOn_domain φ z hz).uniqueMDiffWithinAt)
  have h3 : mfderivWithin 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) (coords φ ∘ param φ) (domain φ) z =
      ContinuousLinearMap.id ℝ Coord := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds hdn]
    refine (EventuallyEq.fderiv_eq (f := fun w => w) ?_).trans fderiv_fun_id
    filter_upwards [hdn] with w hw using coords_param hw
  rw [h2] at h3
  have h4 := DFunLike.congr_fun h3 (Pi.single μ 1 : Coord)
  refine Eq.trans ?_ h4
  exact DFunLike.congr_fun h1 (frame φ z μ)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {k : ℕ}

/-- The form on the interior with the expression `β` in a chart. -/
def formOfCoords (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (β : Coord → Coord [⋀^Fin k]→L[ℝ] 𝔸) :
    (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin k]→L[ℝ] 𝔸 :=
  Manifold.pullback (𝓡∂ 4) 𝓘(ℝ, Coord) (interiorCoords φ) β

/-- Its values. -/
theorem formOfCoords_apply (β : Coord → Coord [⋀^Fin k]→L[ℝ] 𝔸) (x : interiorOpens W)
    (v : Fin k → TangentSpace (𝓡∂ 4) x) : formOfCoords φ β x v =
      β (interiorCoords φ x) fun a => (mfderiv (𝓡∂ 4) 𝓘(ℝ, Coord) (interiorCoords φ) x (v a) :) :=
  rfl

/-- It is smooth when the expression is. -/
theorem contDiffWithinAt_formOfCoords (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {β : Coord → Coord [⋀^Fin k]→L[ℝ] 𝔸} (hβ : ContDiffOn ℝ ∞ β (domain φ ∩ {z | 0 < z 3}))
    {x : interiorOpens W} (hx : (x : W) ∈ φ.source) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) x (formOfCoords φ β)) (range (𝓡∂ 4))
      (extChartAt (𝓡∂ 4) x x) := by
  let γ : (z : Coord) → TangentSpace 𝓘(ℝ, Coord) z [⋀^Fin k]→L[ℝ] 𝔸 := β
  refine Manifold.contDiffWithinAt_formInChart_pullback (η := γ) ?_ ?_
  · filter_upwards [(φ.open_source.preimage continuous_subtype_val).mem_nhds hx] with y hy
      using contMDiffAt_interiorCoords hφ hy
  · rw [Manifold.formInChart_modelSpace (I := 𝓘(ℝ, Coord)) (interiorCoords φ x) γ]
    exact (hβ.contDiffAt ((isOpen_domain_inter_pos φ).mem_nhds
      (interiorCoords_mem hφ hx))).contDiffWithinAt

/-- Expressions in two charts that are related by the change of coordinates are those of the same
form. -/
theorem formOfCoords_eq (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {β γ : Coord → Coord [⋀^Fin k]→L[ℝ] 𝔸}
    {x : interiorOpens W} (hx : (x : W) ∈ φ.source) (hx' : (x : W) ∈ ψ.source)
    (h : β (coords φ x) = (γ (coords ψ x)).compContinuousLinearMap
      (fderiv ℝ (coords ψ ∘ param φ) (coords φ x))) :
    formOfCoords φ β x = formOfCoords ψ γ x := by
  ext v
  obtain ⟨hz, hz3⟩ := interiorCoords_mem hφ hx
  have hn : domain φ ∩ param φ ⁻¹' ψ.source ∈ 𝓝 (interiorCoords φ x) := by
    have hdn := (isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hz3⟩
    refine inter_mem (mem_of_superset hdn inter_subset_left) ?_
    refine ((contMDiffOn_param hφ).contMDiffAt (mem_of_superset hdn
      inter_subset_left)).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds ?_)
    rwa [interiorCoords, param_coords hx]
  have hT : DifferentiableAt ℝ (coords ψ ∘ param φ) (interiorCoords φ x) :=
    ((contDiffOn_coords_param hφ hψ).contDiffAt hn).differentiableAt (by simp)
  have h1 := mfderiv_comp x hT.mdifferentiableAt
    ((contMDiffAt_interiorCoords hφ hx).mdifferentiableAt (by simp))
  have h2 : mfderiv (𝓡∂ 4) 𝓘(ℝ, Coord) ((coords ψ ∘ param φ) ∘ interiorCoords φ) x =
      mfderiv (𝓡∂ 4) 𝓘(ℝ, Coord) (interiorCoords ψ) x := by
    refine EventuallyEq.mfderiv_eq ?_
    filter_upwards [(φ.open_source.preimage continuous_subtype_val).mem_nhds hx] with y hy
    simp only [Function.comp_apply, interiorCoords, param_coords hy]
  rw [h2, mfderiv_eq_fderiv] at h1
  rw [formOfCoords_apply, formOfCoords_apply, h1]
  exact DFunLike.congr_fun h _

/-- **Adjoint forms given in charts.**  Forms in coordinates, one for each oriented chart inside a
member of the cover, that obey the rules of change are those of one form with values in the adjoint
bundle. -/
theorem exists_adjointForm (o : Manifold.Orientation (𝓡∂ 4) W)
    {β : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → P.ι → Coord → Coord [⋀^Fin k]→L[ℝ] 𝔸}
    (hs : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
      ContDiffOn ℝ ∞ (β φ i) (domain φ ∩ {z | 0 < z 3}) ∧
        ∀ z ∈ domain φ, 0 < z 3 → ∀ v, β φ i z v ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hc : ∀ φ ψ, IsOrientedChart o φ → IsOrientedChart o ψ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
      ψ.source ⊆ P.baseSet i → ∀ z ∈ domain φ, 0 < z 3 → param φ z ∈ ψ.source →
        β φ i z = (β ψ i (coords ψ (param φ z))).compContinuousLinearMap
          (fderiv ℝ (coords ψ ∘ param φ) z))
    (hg : ∀ φ, IsOrientedChart o φ → ∀ i j : P.ι, φ.source ⊆ P.baseSet i →
      φ.source ⊆ P.baseSet j → ∀ z ∈ domain φ, 0 < z 3 → ∀ v, β φ j z v =
        P.transition j i (param φ z) * β φ i z v * P.transition i j (param φ z)) :
    ∃ η : (interiorBundle P).adjointForms k, ∀ φ, IsOrientedChart o φ → ∀ i : P.ι,
      φ.source ⊆ P.baseSet i → ∀ z ∈ domain φ, ∀ h : param φ z ∈ interiorOpens W,
        ∀ s : Fin k → Fin 4, η.1 i ⟨param φ z, h⟩ (fun a => frame φ z (s a)) =
          β φ i z fun a => Pi.single (s a) 1 := by
  classical
  have hch : ∀ (i : P.ι) (x : interiorOpens W), (x : W) ∈ P.baseSet i →
      ∃ φ, (x : W) ∈ φ.source ∧ φ.source ⊆ P.baseSet i ∧ IsOrientedChart o φ := fun i x hx =>
    exists_isOrientedChart_subset o ((P.isOpen_baseSet i).mem_nhds hx)
  choose φ₀ hx₀ hi₀ ho₀ using hch
  set η : P.ι → (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin k]→L[ℝ] 𝔸 := fun i x =>
    if hx : (x : W) ∈ P.baseSet i then formOfCoords (φ₀ i x hx) (β (φ₀ i x hx) i) x else 0 with hη
  have key : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
      ∀ x : interiorOpens W, (x : W) ∈ φ.source → η i x = formOfCoords φ (β φ i) x := by
    intro φ hφ i hi x hx
    have hz := interiorCoords_mem hφ.1 hx
    rw [hη]
    simp only [dif_pos (hi hx)]
    refine (formOfCoords_eq hφ.1 (ho₀ i x (hi hx)).1 hx (hx₀ i x (hi hx)) ?_).symm
    have h := hc φ _ hφ (ho₀ i x (hi hx)) i hi (hi₀ i x (hi hx)) _ hz.1 hz.2 (by
      rw [interiorCoords, param_coords hx]; exact hx₀ i x (hi hx))
    rwa [interiorCoords, param_coords hx] at h
  refine ⟨⟨η, fun i => Gauge.MatrixBundle.contDiffOn_chartDomain_iff.2 fun x hx => ?_,
    fun i x v => ?_, fun i x hx => dif_neg hx, fun i j x hx v => ?_⟩, fun φ hφ i hi z hz h s => ?_⟩
  · have he := Manifold.formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x)
      (η := η i) (η' := formOfCoords (φ₀ i x hx) (β (φ₀ i x hx) i)) (by
        rw [extChartAt_to_inv]
        filter_upwards [((φ₀ i x hx).open_source.preimage continuous_subtype_val).mem_nhds
          (hx₀ i x hx)] with y hy using key _ (ho₀ i x hx) i (hi₀ i x hx) y hy)
    exact (contDiffWithinAt_formOfCoords (ho₀ i x hx).1 (hs _ (ho₀ i x hx) i (hi₀ i x hx)).1
      (hx₀ i x hx)).congr_of_eventuallyEq he (he.self_of_nhdsWithin (mem_range_self _))
  · by_cases hx : (x : W) ∈ P.baseSet i
    · have hz := interiorCoords_mem (ho₀ i x hx).1 (hx₀ i x hx)
      rw [key _ (ho₀ i x hx) i (hi₀ i x hx) x (hx₀ i x hx), formOfCoords_apply]
      exact (hs _ (ho₀ i x hx) i (hi₀ i x hx)).2 _ hz.1 hz.2 _
    · rw [show η i x = 0 from dif_neg hx]
      exact zero_mem _
  · obtain ⟨φ, hxφ, hφs, hφ⟩ := exists_isOrientedChart_subset o
      (((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hx)
    have hz := interiorCoords_mem hφ.1 hxφ
    have h := hg φ hφ i j (fun y hy => (hφs hy).1) (fun y hy => (hφs hy).2) _ hz.1 hz.2 fun a =>
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, Coord) (interiorCoords φ) x (v a) :)
    show η j x v = _ * η i x v * _
    rw [key φ hφ j (fun y hy => (hφs hy).2) x hxφ, key φ hφ i (fun y hy => (hφs hy).1) x hxφ,
      formOfCoords_apply, formOfCoords_apply, h, interiorCoords, param_coords hxφ]
    rfl
  · show η i ⟨param φ z, h⟩ _ = _
    rw [key φ hφ i hi ⟨param φ z, h⟩ (param_mem_source hz)]
    refine (formOfCoords_apply _ _ _).trans (congrArg₂ (fun z => (β φ i z : (Fin k → Coord) → 𝔸))
      (coords_param hz) (funext fun a => mfderiv_interiorCoords_frame hφ.1 hz h (s a)))

end ComparisonTheorems.IteratedEdge

end
