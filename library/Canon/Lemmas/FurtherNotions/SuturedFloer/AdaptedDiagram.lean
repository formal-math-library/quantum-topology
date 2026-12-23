/-
The decomposed diagram of an adapted balanced diagram.
-/
import Canon.Lemmas.FurtherNotions.SuturedFloer.Corners
import Canon.Lemmas.FurtherNotions.SuturedFloer.DoubledDiagram
import Canon.Lemmas.FurtherNotions.SuturedFloer.EndCrossings
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.EndFunctionEdges
import Canon.Lemmas.Sutured.Decomposition.OuterGenerators

/-!
# Decomposed diagrams of adapted diagrams

On a balanced diagram adapted to a good decomposing surface the region is a closed subsurface with
corners.  A balanced diagram whose surface is identified with the doubled one, so that its circles
are the lifted ones, is then the decomposed diagram of the region.

## Main results

* `FurtherNotions.isSubsurface_region`: the region is a closed subsurface.
* `FurtherNotions.hasCorners_region`: it has corners.
* `FurtherNotions.exists_decomposedDiagram_of_isAdaptedTo`: the decomposed diagram.
-/

open scoped Manifold ContDiff Topology
open Set Sutured

noncomputable section

namespace FurtherNotions

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {D : BalancedDiagram γ}
  {C : SurfaceCut D.Surface}

/-- The region of an adapted diagram is a closed subsurface. -/
theorem isSubsurface_region (h : D.IsAdaptedTo C S) : IsSubsurface C.region := by
  refine ⟨C.isClosed_region, fun q hq => ?_⟩
  obtain ⟨E, hE, hqE⟩ : ∃ E, (E = C.edgeA ∨ E = C.edgeB) ∧ q ∈ E := by
    rw [h.frontier_eq] at hq
    exact hq.elim (fun hq => ⟨_, Or.inl rfl, hq⟩) fun hq => ⟨_, Or.inr rfl, hq⟩
  obtain ⟨O, φ, v, hO, hqO, hφ, hE', hv, -, hpos⟩ :=
    h.edge_smooth E hE _ (subset_closure ⟨q, hqE, rfl⟩)
  have hφq := hφ.contMDiffAt (hO.mem_nhds hqO)
  obtain ⟨a, ha⟩ := D.exists_mfderiv_inclusion_eq hv
  refine ⟨φ ∘ D.inclusion, hφq.comp q (D.contMDiff q), fun h0 => ?_,
    Filter.mem_of_superset (D.contMDiff.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hqO))
      fun p hp => (hE' p hp).2⟩
  rw [mfderiv_comp q (hφq.mdifferentiableAt (by simp))
    ((D.contMDiff q).mdifferentiableAt (by simp))] at h0
  have h1 := congrArg (fun L => L a) h0
  rw [← ha] at hpos
  exact hpos.ne' h1

/-- Under a good surface it has corners. -/
theorem hasCorners_region (h : D.IsAdaptedTo C S) (hS : S.IsGood) :
    HasCorners C.region C.edgeA C.edgeB := by
  obtain ⟨G, -, σ, hσ, hG⟩ := FarFloer.Sutured.exists_straightEnds h
  exact hasCorners_of_straightEnds G (fun i => h.inside_ne_univ hS G (hσ i) (hG i))
    fun i a b hab hb hin c => h.not_same_kind G (hσ i) (hG i) hab hb hin

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {D' : BalancedDiagram γ'}

/-- Families that agree along a bijection of the indices have the same range. -/
theorem range_eq_range_cast {X : Type*} {d d' : ℕ} (hd : d' = d) {f : Fin d' → X} {g : Fin d → X}
    (h : ∀ k, f k = g (Fin.cast hd k)) : range f = range g := by
  subst hd
  exact congrArg range (funext h)

/-- **The decomposed diagram.**  A balanced diagram on the doubled surface with the lifted circles
is the decomposed diagram of the region. -/
theorem exists_decomposedDiagram_of_isAdaptedTo (h : D.IsAdaptedTo C S) (hS : S.IsGood)
    (hd : D'.size = D.size) (e : D'.Surface ≃ₜ C.Decomposed)
    (he : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (C.proj ∘ e))
    (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
    (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k)) :
    ∃ Q : DecomposedDiagram (range ∘ D.lower) (range ∘ D.upper) (range ∘ D'.lower)
      (range ∘ D'.upper), Q.region = C.region ∧ Q.proj = C.proj ∘ e := by
  refine ⟨DecomposedDiagram.ofCut C (isSubsurface_region h) h.frontier_eq (hasCorners_region h hS)
    h.disjoint_lower h.disjoint_upper e he (range_eq_range_cast hd fun k => ?_)
    (range_eq_range_cast hd fun k => ?_), rfl, rfl⟩
  · exact (preimage_image_eq _ e.injective).symm.trans (congrArg _ (hel k))
  · exact (preimage_image_eq _ e.injective).symm.trans (congrArg _ (heu k))

end FurtherNotions
