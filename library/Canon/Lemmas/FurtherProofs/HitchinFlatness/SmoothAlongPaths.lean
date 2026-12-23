/-
Families of functions on a manifold that are smooth along all smooth paths of parameters.
-/
import Canon.Lemmas.LowDimensionalTopology.Boman.Theorem
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Families that are smooth along paths

A family of complex functions on a manifold is smooth in the parameters and in the point together
when it is so along every smooth path of parameters.  This is Boman's theorem in a chart.

## Main result

* `FurtherProofs.HitchinFlatness.contMDiff_of_smooth_paths`
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.HitchinFlatness

/-- A complex function on an open set of a finite dimensional space is smooth when it is smooth
along every smooth curve in the set. -/
theorem contDiffOn_of_smooth_curves {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → ℂ} {U : Set V} (hU : IsOpen U)
    (h : ∀ c : ℝ → V, ContDiff ℝ ∞ c → (∀ t, c t ∈ U) → ContDiff ℝ ∞ fun t => f (c t)) :
    ContDiffOn ℝ ∞ f U := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  have key : ∀ r : ℂ →L[ℝ] ℝ, ContDiffOn ℝ ∞ (fun x => r (f x)) U := fun r => by
    have h1 := LowDimensionalTopology.Boman.contDiffOn_of_curves (f := fun y => r (f (e.symm y)))
      (hU.preimage e.symm.continuous) fun c hc hcU =>
        r.contDiff.comp (h _ (e.symm.contDiff.comp hc) hcU)
    refine (h1.comp e.contDiff.contDiffOn fun x hx => ?_).congr fun x _ => ?_
    · simpa using hx
    · simp
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn (key Complex.reCLM)).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (key Complex.imCLM)).mul
      (contDiffOn_const (c := Complex.I)))).congr fun x _ => ?_
  exact (Complex.re_add_im (f x)).symm

/-- **A family of functions is smooth** in the parameters and in the point together when it is so
along every smooth path of parameters. -/
theorem contMDiff_of_smooth_paths {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {f : F × P → ℂ}
    (h : ∀ z : ℝ → F, ContDiff ℝ ∞ z →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × P => f (z q.1, q.2)) :
    ContMDiff (𝓘(ℝ, F).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ f := by
  rintro ⟨z₀, p₀⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) p₀
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hes : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have h1 : ContDiffOn ℝ ∞ (fun y : F × EuclideanSpace ℝ (Fin n) => f (y.1, e.symm y.2))
      (univ ×ˢ e.target) := contDiffOn_of_smooth_curves (isOpen_univ.prod e.open_target)
    fun c hc hcU => by
      have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => e.symm (c t).2 :=
        contMDiffOn_univ.1 (hes.comp (contDiff_snd.comp hc).contMDiff.contMDiffOn
          fun t _ => (hcU t).2)
      exact contMDiff_iff_contDiff.1 ((h _ (contDiff_fst.comp hc)).comp (contMDiff_id.prodMk h2))
  have hp : p₀ ∈ e.source := mem_chart_source _ p₀
  have h3 : ContMDiffAt (𝓘(ℝ, F).prod (𝓡 n)) 𝓘(ℝ, F × EuclideanSpace ℝ (Fin n)) ∞
      (fun q : F × P => (q.1, e q.2)) (z₀, p₀) := by
    refine contMDiffAt_fst.prodMk_space ?_
    exact (he.contMDiffAt (e.open_source.mem_nhds hp)).comp (z₀, p₀) contMDiffAt_snd
  have h4 := (h1.contDiffAt ((isOpen_univ.prod e.open_target).mem_nhds
    ⟨mem_univ z₀, e.map_source hp⟩)).contMDiffAt.comp (z₀, p₀) h3
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds
    (show (z₀, p₀) ∈ Prod.snd ⁻¹' e.source from hp)] with q hq
  simp [e.left_inv hq]

end FurtherProofs.HitchinFlatness
