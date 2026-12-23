/-
Every bordered diagram has a tame one with the same curves.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.BallCutWeak
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.CarriedCurves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Collar
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Taming
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.BallCutClosing

/-!
# Taming of bordered diagrams

The piece at the boundary of a bordered diagram, with a collar of its surface added, is a weak
compression body that lies in three-space, so it is a tame one.  This makes a bordered diagram tame
without changing its curves up to a homeomorphism of the surfaces.

The same is shown in `Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Exists` with the help
of the Poincaré conjecture.

## Main results

* `FurtherProofs.ImmersedCurves.exists_isTameDiagram`
-/

open Set Metric Topology BorderedFloer
open scoped Manifold ContDiff
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {l : Fin 2 → Circle → M}

/-- **Taming.** -/
theorem exists_isTameDiagram (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) {g : ℕ}
    {C U : Set M} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
    (hd : IsBorderedDiagramOf ((𝓡∂ 3).boundary M) φ g C U a b l) :
    ∃ (C' U' : Set M) (h : ↥(C ∩ U) ≃ₜ ↥(C' ∩ U')) (a' : Fin g → Circle → M)
      (b' : Fin (g + 1) → Circle → M) (l' : Fin 2 → Circle → M),
      IsTameDiagram ((𝓡∂ 3).boundary M) φ g C' U' a' b' l' ∧
        IsCarried h a a' ∧ IsCarried h b b' ∧ IsCarried h l l' := by
  obtain ⟨C', U', h, a', b', l', B, K, D, G, hcov, hC, hU, hUbd, hcol, ⟨e, he⟩, hb, ha, hb', hl,
    hball, hW, hbW⟩ := exists_ballCut hφ hd
  obtain ⟨hda, hdal, hdl, hl1⟩ := hd.lower_disjoint
  have hl1' : l' 1 1 = l' 0 1 := by
    obtain ⟨x, hx, hx'⟩ := hl 1 1
    obtain ⟨y, hy, hy'⟩ := hl 0 1
    rw [← hx', ← hy', show x = y from Subtype.ext (hx.trans (hl1.trans hy.symm))]
  have hweak := hball.isWeakCompressionBody hφ.continuous hφ.range_eq hφ.apply_eq_iff hW hbW
    (isOfType_inter_of_handlebody e he)
    ⟨fun i => ha.isEmbedding i (hd.lower_isEmbedding.1 i).1,
      fun s => hl.isEmbedding s (hd.lower_isEmbedding.2 s).1⟩
    ⟨fun i j hij => ha.disjoint ha (hda hij), fun i s => ha.disjoint hl (hdal i s),
      hl.inter_eq_singleton hdl, hl1'⟩
    (hl.exists_crossingChart hd.transverse.1)
  obtain ⟨j, hj, hj'⟩ := NearSpheres.exists_injOn_of_isBallCut hφ hball hweak
  obtain ⟨e₀, P, hP⟩ :=
    ContactClass.DualCore.exists_isTameCompressionBody_of_injOn hφ hweak hj hj'
  have hmem : ∀ y ∈ C', (y ∈ C' ∩ U' ↔ y ∈ U') := fun y hy => ⟨And.right, And.intro hy⟩
  have hPC : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, P (x, r) ∈ C' := fun x r hr =>
    (hP.image_eq ▸ mem_image_of_mem P (mk_mem_prod (mem_univ x) hr) :).1
  refine ⟨C', U', h, a', b', l', ⟨hcov, ⟨hC, hU⟩, hUbd, hcol, ⟨e, he⟩, hb, e₀, P,
    { hP with
      slab_mem_iff := fun i w => ?_
      top_iff := fun x r hr => ?_ }⟩, ha, hb', hl⟩
  · rw [← hmem _ ((hP.slab_isEmbedding i).2 (mem_range_self w)).1]
    exact hP.slab_mem_iff i w
  · rw [← hmem _ (hPC x r hr)]
    exact hP.top_iff x r hr

end FurtherProofs.ImmersedCurves

end
