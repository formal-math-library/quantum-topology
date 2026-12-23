/-
Closed curves that are changed in a simply connected part of a three-manifold.
-/
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Crossings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Signs

/-!
# Local changes of closed curves

Two closed curves that agree outside a closed part of a simply connected open set have the same
class modulo two.

## Main results

* `FurtherProofs.InstantonKnot.HasSign.of_simplyConnectedSpace`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open InstantonFloer.Admissible

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {w w' : Set N}
  {n n' : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {c' : Fin n' → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

/-- A closed curve, with no condition on transversality. -/
theorem IsCircles.isTransverseCurve_neg_one [IsManifold (𝓡 3) ∞ N] (hc : IsCircles w c) :
    IsTransverseCurve (𝓡 3) (fun _ => -1) w :=
  ⟨n, c, hc.isEmbedding, hc.pairwise_disjoint, hc.eq_iUnion, fun k t =>
    ⟨hc.mfderiv_ne_zero k t, fun h => absurd h (by norm_num)⟩⟩

/-- **Local changes of a closed curve** do not change the values of double covers. -/
theorem HasSign.of_simplyConnectedSpace [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (hc : IsCircles w c) (hc' : IsCircles w' c') {P K : Set N} [SimplyConnectedSpace P]
    (hP : IsOpen P) (hK : IsClosed K) (hKP : K ⊆ P) (h : ∀ x ∉ K, x ∈ w' ↔ x ∈ w)
    {ρ : PathTransport N ℤˣ} {ε : ℤˣ} (hε : HasSign ρ w ε) : HasSign ρ w' ε := by
  obtain ⟨s, hs⟩ := ρ.exists_isPotentialOn P
  obtain ⟨F, _, _, _, g, -, -, -, hgK, hgc, hsign⟩ := exists_dualSurface ρ hK (s := s)
    (fun z hz => ⟨P, hP.mem_nhds (hKP hz), fun x y p hp => by
      rw [hs p hp, Int.units_inv_eq_self]⟩)
    (c := fun k t => c k (Circle.exp t)) (W := fun _ => univ) (fun _ => isOpen_univ) fun k =>
      ((c k).contMDiff.comp contMDiff_circleExp).contMDiffOn
  have hg (a : F) : g a ∉ K := disjoint_left.1 hgK ⟨a, rfl⟩
  have h1 {v : Set N} (hv : IsLocalCurve v) (hvw : ∀ x ∉ K, x ∈ v ↔ x ∈ w) :
      CrossesTransversely (𝓡 3) g v := by
    refine crossesTransversely_of_exists hv fun a ha => ?_
    obtain ⟨k, z, hz⟩ := mem_iUnion.1 (hc.eq_iUnion ▸ (hvw _ (hg a)).1 ha)
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have h2 := (c k).contMDiff.comp contMDiff_circleExp
    refine ⟨fun t => c k (Circle.exp t), t, hz.symm, h2.mdifferentiable (by simp) t, ?_,
      hgc k t (mem_univ t) a hz.symm⟩
    filter_upwards [h2.continuous.continuousAt.eventually_mem
      (hK.isOpen_compl.mem_nhds (show c k (Circle.exp t) ∈ Kᶜ from hz ▸ hg a))] with r hr
    exact (hvw _ hr).2 (hc.eq_iUnion ▸ mem_iUnion.2 ⟨k, _, rfl⟩)
  have h2 := hsign _ w hc.isTransverseCurve_neg_one (h1 hc.isLocalCurve fun _ _ => .rfl)
  have h3 := hsign _ w' hc'.isTransverseCurve_neg_one (h1 hc'.isLocalCurve h)
  rw [show g ⁻¹' w' = g ⁻¹' w from ext fun a => h _ (hg a), h2.unique hε] at h3
  exact h3

end FurtherProofs.InstantonKnot

end
