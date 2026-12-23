/-
Gauge equivalence of fields is an equivalence relation.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeSize
import Canon.FurtherNotions.NahmPole.GaugeEquivalence

/-!
# Lemmas on gauge equivalence of fields

## Main results

* `FurtherNotions.NahmPole.Carries.isGaugeEquivalent`: the condition at the boundary, in terms of sizes.
* `FurtherNotions.NahmPole.IsGaugeEquivalent.refl`, `FurtherNotions.NahmPole.IsGaugeEquivalent.symm` and
  `FurtherNotions.NahmPole.IsGaugeEquivalent.trans`: it is an equivalence relation.
* `FurtherNotions.NahmPole.IsGaugeEquivalent.isSolution`: it keeps solutions.
-/

open Set Filter Gauge KapustinWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F F' F'' : Fields P}

variable [CompleteSpace 𝔸]

/-- A gauge transformation that is the identity at the boundary carries fields to equivalent
ones. -/
theorem Carries.isGaugeEquivalent
    {h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ} (hF : Carries h F F')
    (hh : ∀ x ∈ (𝓡∂ 4).boundary W, IsTrivialAt h x) : IsGaugeEquivalent F F' :=
  ⟨h, hF, fun i x hx => isTrivialAt_iff.1 (hh x hx.2) i hx.1⟩

/-- Equivalent fields are carried to each other by a gauge transformation that is the identity at
the boundary. -/
theorem IsGaugeEquivalent.exists_carries (hF : IsGaugeEquivalent F F') :
    ∃ h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ, Carries h F F' ∧
      ∀ x ∈ (𝓡∂ 4).boundary W, IsTrivialAt h x :=
  hF.imp fun _ h => ⟨h.1, fun x hx => isTrivialAt_iff.2 fun i hi => h.2 i x ⟨hi, hx⟩⟩

/-- Gauge equivalence is transitive. -/
theorem IsGaugeEquivalent.trans (hF : IsGaugeEquivalent F F') (hF' : IsGaugeEquivalent F' F'') :
    IsGaugeEquivalent F F'' := by
  obtain ⟨h, h1, h2⟩ := hF.exists_carries
  obtain ⟨h', h1', h2'⟩ := hF'.exists_carries
  exact (Carries.product h1 h1').isGaugeEquivalent fun x hx => (h2 x hx).product (h2' x hx)

/-- Gauge equivalence is symmetric. -/
theorem IsGaugeEquivalent.symm (hF : IsGaugeEquivalent F F') : IsGaugeEquivalent F' F := by
  obtain ⟨h, h1, h2⟩ := hF.exists_carries
  exact (Carries.inverse h1).isGaugeEquivalent fun x hx => (h2 x hx).inverse

/-- Gauge equivalence is reflexive. -/
theorem IsGaugeEquivalent.refl (F : Fields P) : IsGaugeEquivalent F F := by
  set e := ofLocal (Q := interiorBundle P) (fun _ _ => (1 : 𝔸)) (fun _ _ => 1)
    (fun _ => contMDiffOn_const) (fun _ _ _ => by simp [G.one_mem])
    fun i j x hx => by rw [mul_one, transition_inverse j i hx.symm]
  have he : ∀ i, ∀ x ∈ (interiorBundle P).baseSet i, e.toFun i i x = 1 := fun i x hx =>
    ofLocal_toFun hx
  refine (carries_iff (h := e).2 fun i x hx v => ?_).isGaugeEquivalent fun x hx φ hφ hxφ i hi =>
    tendsto_const_nhds.congr' ?_
  · rw [gauged_congr (g := fun _ => 1)
      (mem_of_superset (((interiorBundle P).isOpen_baseSet i).mem_nhds hx) (he i)), he i x hx]
    simp [gauged, mvfderiv_const]
  · filter_upwards [preimage_mem_comap (φ.open_source.mem_nhds hxφ),
      preimage_mem_comap ((P.isOpen_baseSet i).mem_nhds hi)] with y hy hyi
    exact (gaugeSize_eq_zero hφ isClosed_empty (fun x hx _ => he i x hx) (coords_mem_domain hy)
      (readIn_coords hφ e hy hyi).1 (by rwa [param_coords hy]) (notMem_empty _)).symm

/-- Fields gauge equivalent to a solution of the Kapustin–Witten equations are a solution. -/
theorem IsGaugeEquivalent.isSolution
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W}
    (hF : IsGaugeEquivalent F F') (hs : IsSolution g o F) : IsSolution g o F' :=
  hF.elim fun _ h => Carries.isSolution h.1 hs

end FurtherNotions.NahmPole

end
