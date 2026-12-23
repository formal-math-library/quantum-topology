/-
The product ends of a framed four-manifold contain tubes which go to infinity.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.CylinderTube
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd

/-!
# Tubes in product ends

A small ball in the closed three-manifold, times the half line, is a tube in a product end which
goes to infinity and is disjoint from its translates.  So on a connected manifold with a product
end, functions to the unit quaternions extend from a neighbourhood of a small hole to its whole
complement.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_isTube`: the tube.
* `FurtherProofs.PropertyP.IsProductEnd.hasOuterExtension`: extension from small holes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [J.Boundaryless] {G : Type*} [Group G] [MulAction G N] [MulAction G M] [Finite G] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

omit [FiniteDimensional ℝ E] in
/-- **A product end contains a tube** over any neighbourhood of a point. -/
theorem IsProductEnd.exists_isTube (h : IsProductEnd G f e τ R j) (hτ : Continuous τ)
    (ht : IsTwist e q) {y₀ : N} {U : Set N} (hU : U ∈ 𝓝 y₀) :
    ∃ k : OpenPartialHomeomorph M (ℝ × E'), IsTube I G k ∧
      ∃ t > 0, ∃ y ∈ U, k.symm 0 = j (t, y) := by
  obtain ⟨V, -, hVo, hV0, hV⟩ := exists_disjoint_translates ht (x := j (2, y₀)) univ_mem
  have hjc : Continuous fun y : N => j (2, y) := continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (f := fun y : N => ((2 : ℝ), y))
      (h.contMDiffAt (p := (2, y)) two_pos).continuousAt (by fun_prop)
  have hs (p : ℝ × N) : p ∈ j.source ↔ 0 < p.1 := by simp [h.source_eq]
  have hj (x : M) (hx : x ∈ j.target) : 0 < τ x ∧ j (τ x, (j.symm x).2) = x := by
    have h1 := h.height _ ((hs _).1 (j.map_target hx))
    rw [j.right_inv hx] at h1
    refine ⟨?_, by rw [h1, Prod.mk.eta, j.right_inv hx]⟩
    rw [h.target_eq] at hx
    exact hx
  refine (exists_isTube_of_end (G := G) (fun p hp => (h.contMDiffAt
    ((hs p).1 hp)).contMDiffWithinAt) h.contMDiffOn_symm hs (fun c hc => ?_)
    (inter_mem ((hVo.preimage hjc).mem_nhds hV0) hU) fun g x hx hgx h1 h2 => ?_).imp
    fun k ⟨hk, hkU⟩ => ⟨hk, ?_⟩
  · convert isClosed_le continuous_const hτ using 1
    ext x
    refine ⟨fun ⟨p, hp, hpx⟩ => ?_, fun hx => ?_⟩
    · exact (show c ≤ p.1 from hp).trans_eq (hpx ▸ (h.height p (hc.trans_le hp)).symm)
    · have h1 : x ∈ j.target := by
        rw [h.target_eq]
        exact hc.trans_le hx
      exact ⟨_, hx, (hj x h1).2⟩
  · refine hV g _ h1.1 ?_
    have h3 : j.symm (g • x) = (τ x, g • (j.symm x).2) := by
      conv_lhs => rw [← (hj x hx).2, ← h.smul g _ _ (hj x hx).1]
      exact j.left_inv (h.mem_source (hj x hx).1)
    rw [← h.smul g _ _ two_pos]
    exact (congrArg Prod.snd h3 ▸ h2.1 :)
  · obtain ⟨h0, h1⟩ := hkU _ (k.map_target (hk.subset_target ⟨by simp, by simp⟩ : 0 ∈ k.target))
    exact ⟨_, (hj _ h0).1, _, h1.2, (hj _ h0).2.symm⟩

/-- **Unit functions extend from small holes** at all points of a manifold with a product end and
connected quotient. -/
theorem IsProductEnd.hasOuterExtension [Nonempty N] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] (h : IsProductEnd G f e τ R j)
    (hτ : Continuous τ) (ht : IsTwist e q) (x : M) : HasOuterExtension I q x := by
  obtain ⟨k, hk, -⟩ := h.exists_isTube hτ ht (y₀ := Classical.arbitrary N) univ_mem
  exact (hk.hasOuterExtension ht).of_preconnectedSpace ht x

end FurtherProofs.PropertyP
