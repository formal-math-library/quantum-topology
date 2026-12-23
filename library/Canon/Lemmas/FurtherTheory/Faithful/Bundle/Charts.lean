/-
Manifolds from local homeomorphisms to a manifold with smooth changes.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Charts from local homeomorphisms

A space with a cover by local homeomorphisms to a manifold `X`, whose changes are smooth, is a
manifold, and these local homeomorphisms are diffeomorphisms onto open sets.  The model may be
changed by a diffeomorphism.

## Main result

* `FurtherTheory.Faithful.exists_chartedSpace_of_openPartialHomeomorph`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace FurtherTheory.Faithful

/-- A space with a cover by local homeomorphisms to a manifold, whose changes are smooth, is a
manifold for which these are diffeomorphisms onto open sets. -/
theorem exists_chartedSpace_of_openPartialHomeomorph {E E' H X Q ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [TopologicalSpace Q] (φ : H ≃ₜ E') (hφ : ContMDiff I 𝓘(ℝ, E') ∞ φ)
    (hφ' : ContMDiff 𝓘(ℝ, E') I ∞ φ.symm) (T : ι → OpenPartialHomeomorph Q X)
    (hcover : ∀ q, ∃ i, q ∈ (T i).source)
    (hT : ∀ i j, ContMDiffOn I I ∞ (fun x => T j ((T i).symm x)) ((T i).symm ≫ₕ T j).source) :
    ∃ (_ : ChartedSpace E' Q) (_ : IsManifold 𝓘(ℝ, E') ∞ Q),
      ∀ i, ContMDiffOn 𝓘(ℝ, E') I ∞ (T i) (T i).source ∧
        ContMDiffOn I 𝓘(ℝ, E') ∞ (T i).symm (T i).target := by
  choose k hk using hcover
  set e : ι → X → OpenPartialHomeomorph Q E' := fun i x =>
    T i ≫ₕ chartAt H x ≫ₕ φ.toOpenPartialHomeomorph with he
  have hT' : ∀ i j x, x ∈ (T i).target → (T i).symm x ∈ (T j).source →
      ContMDiffAt I I ∞ (fun x => T j ((T i).symm x)) x := fun i j x hx hx' =>
    (hT i j).contMDiffAt (((T i).symm ≫ₕ T j).open_source.mem_nhds
      (by simpa [OpenPartialHomeomorph.trans_source] using ⟨hx, hx'⟩))
  have hsymm : ∀ (x : X) (z : E'), φ.symm z ∈ (chartAt H x).target →
      ContMDiffAt 𝓘(ℝ, E') I ∞ (fun z => (chartAt H x).symm (φ.symm z)) z := fun x z hz =>
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt H x).open_target.mem_nhds hz)).comp z
      hφ'.contMDiffAt
  have hchart : ∀ x y : X, y ∈ (chartAt H x).source →
      ContMDiffAt I 𝓘(ℝ, E') ∞ (fun z => φ (chartAt H x z)) y := fun x y hy =>
    hφ.contMDiffAt.comp y
      (contMDiffOn_chart.contMDiffAt ((chartAt H x).open_source.mem_nhds hy))
  have hchange : ∀ i x j y, ContDiffOn ℝ ∞ ((e i x).symm ≫ₕ e j y)
      ((e i x).symm ≫ₕ e j y).source := by
    intro i x j y
    rw [← contMDiffOn_iff_contDiffOn]
    intro z hz
    simp only [he, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage] at hz
    simp at hz
    have h := (hchart y _ hz.2.2).comp z ((hT' i j _ hz.1.2 hz.2.1).comp z (hsymm x z hz.1.1))
    exact h.contMDiffWithinAt
  let ch : ChartedSpace E' Q :=
    { atlas := Set.range fun p : ι × X => e p.1 p.2
      chartAt := fun q => e (k q) (T (k q) q)
      mem_chart_source := fun q => by simp [he, hk]
      chart_mem_atlas := fun q => ⟨(k q, T (k q) q), rfl⟩ }
  have hman : IsManifold 𝓘(ℝ, E') ∞ Q := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨⟨i, x⟩, rfl⟩ ⟨⟨j, y⟩, rfl⟩
    simpa using hchange i x j y
  have key : ∀ q : Q, φ.symm (chartAt E' q q) = chartAt H (T (k q) q) (T (k q) q) := fun q =>
    φ.symm_apply_apply _
  refine ⟨ch, hman, fun i => ⟨fun q hq => ?_, fun x hx => ?_⟩⟩
  · have hq' : q ∈ (chartAt E' q).source := mem_chart_source E' q
    have h₁ : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ (chartAt E' q) q :=
      contMDiffOn_chart.contMDiffAt ((chartAt E' q).open_source.mem_nhds hq')
    have h₂ : ContMDiffAt 𝓘(ℝ, E') I ∞
        (fun z => (chartAt H (T (k q) q)).symm (φ.symm z)) (chartAt E' q q) :=
      hsymm _ _ (by rw [key]; exact (chartAt H _).map_source (mem_chart_source H _))
    have h₃ : (chartAt H (T (k q) q)).symm (φ.symm (chartAt E' q q)) = T (k q) q := by
      rw [key, (chartAt H (T (k q) q)).left_inv (mem_chart_source H _)]
    have h₄ : ContMDiffAt I I ∞ (fun x => T i ((T (k q)).symm x))
        ((chartAt H (T (k q) q)).symm (φ.symm (chartAt E' q q))) := by
      rw [h₃]
      exact hT' _ _ _ ((T (k q)).map_source (hk q)) (by rwa [(T (k q)).left_inv (hk q)])
    refine (((ContMDiffAt.comp (chartAt E' q q) h₄ h₂).comp q h₁).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [(chartAt E' q).open_source.mem_nhds hq'] with p hp
    have hp' : (T (k q)).symm ((chartAt H (T (k q) q)).symm (φ.symm (chartAt E' q p))) = p :=
      (chartAt E' q).left_inv hp
    simp only [Function.comp_apply, hp']
  · set q := (T i).symm x with hq
    have hqi : q ∈ (T i).source := (T i).map_target hx
    have hx' : T i q = x := (T i).right_inv hx
    have h₁ : ContMDiffAt I I ∞ (fun x => T (k q) ((T i).symm x)) x := hT' _ _ _ hx (hk q)
    have h₂ : ContMDiffAt I 𝓘(ℝ, E') ∞ (fun z => φ (chartAt H (T (k q) q) z)) (T (k q) q) :=
      hchart _ _ (mem_chart_source H _)
    have h₃ : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ (chartAt E' q).symm (chartAt E' q q) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E' q).open_target.mem_nhds
        ((chartAt E' q).map_source (mem_chart_source E' q)))
    have h₄ : ContMDiffAt I 𝓘(ℝ, E') ∞
        (fun z => φ (chartAt H (T (k q) q) (T (k q) ((T i).symm z)))) x :=
      ContMDiffAt.comp x (g := fun z => φ (chartAt H (T (k q) q) z)) h₂ h₁
    refine ((ContMDiffAt.comp x (g := (chartAt E' q).symm) h₃ h₄).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [((T i).symm.continuousAt hx).preimage_mem_nhds
      ((chartAt E' q).open_source.mem_nhds (mem_chart_source E' q))] with p hp
    exact ((chartAt E' q).left_inv hp).symm

end FurtherTheory.Faithful
