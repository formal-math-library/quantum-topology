/-
One-cycles of a surface that bound in the handlebody of a system of circles.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.ClosedDomain
import Canon.Lemmas.FloerTheory.CobordismDegree.HandlebodyClass
import Canon.Lemmas.FloerTheory.CobordismDegree.MeridianClass
import Canon.Lemmas.HeegaardFloer.TripleManifold.Basic
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# One-cycles that bound in a handlebody

A one-cycle of the surface that bounds in the handlebody of a system of attaching circles is
homologous in the surface to a combination of the circles.

## Main results

* `FloerAnalysis.TripleManifold.IsHandlebodyOf.exists_eq_sum_loopChain_add`.
-/

open AlgebraicTopology Bruschlinsky FloerTheory.AbsoluteGrading FundamentalGroup Set
open FloerTheory.CobordismDegree

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- Every one-cycle of a path connected space is homologous to a closed curve. -/
theorem exists_eq_loopChain_add_boundary {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {z : singularChain X 1} (hz : singularChainBoundary X 1 z = 0) :
    ∃ (c : C(Circle, X)) (w : singularChain X 2),
      z = loopChain c + singularChainBoundary X 2 w := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨g, hg⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) x
    (cycleClass ℤ (singularChainComplexB ℤ X) 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm z))
  obtain ⟨c, hc⟩ := exists_representsLoop_self g.toMul
  obtain ⟨w, hw⟩ := (cycleClass_symm_eq_iff z (loopChain c) hz
    (singularChainBoundary_loopChain c)).1 (hg.symm.trans (cycleClass_loopChain hc).symm)
  exact ⟨c, w, by rw [hw, add_sub_cancel]⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a : Fin d → Circle → S} {z : S}

/-- **A one-cycle that bounds in the handlebody** of a system of attaching circles is homologous in
the surface to a combination of the circles. -/
theorem IsHandlebodyOf.exists_eq_sum_loopChain_add {ι : C(S, Manifold3.handlebody d)}
    (hι : IsHandlebodyOf a ι) (hS : Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    {γ : singularChain S 1} (hγ : singularChainBoundary S 1 γ = 0)
    {w : singularChain (Manifold3.handlebody d) 2}
    (hw : singularChainBoundary _ 2 w = singularChainPush 1 ι γ) :
    ∃ (j : Fin d → ℤ) (v : singularChain S 2),
      γ = ∑ i, j i • loopChain (circleMap (ha.1 i)) + singularChainBoundary S 2 v := by
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  obtain ⟨v, hv⟩ := exists_dual_maps ha
  obtain ⟨c, w', rfl⟩ := exists_eq_loopChain_add_boundary hγ
  have hdeg : ∀ i k, degree (circleMap (ha.1 k)) (cls (v i)) = if i = k then 1 else 0 := fun i k =>
    (degree_cls _ _).trans (hv i k)
  obtain ⟨p, hp⟩ := exists_boundary_eq_of_forall_degree hS Finset.univ
    (fun o : Option (Fin d) => o.elim 1 fun i => -degree c (cls (v i)))
    (fun o => o.elim c fun i => circleMap (ha.1 i)) fun u => by
      obtain ⟨s, hs⟩ := exists_evalLoop_eq_degree_smul
        (u - ∑ k, degree (circleMap (ha.1 k)) u • cls (v k)) (1 : ℤ)
      obtain ⟨x, hx⟩ := exists_map_eq_of_isEmbedding
        (ι := ⟨fun p => (ι p : ℂ × ℝ), continuous_subtype_val.comp hι.isEmbedding.continuous⟩)
        (Topology.IsEmbedding.subtypeVal.comp hι.isEmbedding) (fun p => (ι p).2)
        (Homeomorph.refl _) (fun x => Iff.trans ⟨fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩, fun ⟨p, hp⟩ =>
          ⟨p, congrArg Subtype.val hp⟩⟩ (hι.mem_range_iff x)) hS (fun i => circleMap (ha.1 i))
        (fun i => by
          obtain ⟨F, hF, -, hb⟩ := hι.bounds i
          exact ⟨fun w => F w, continuous_subtype_val.comp hF.continuous,
            range_subset_iff.2 fun w => (F w).2, fun w u h => congrArg _ (hb w u h)⟩) v hv (s := s)
        fun i => by
          rw [hs, map_sub, map_sum]
          simp [hdeg]
      have h1 : degree c (u - ∑ k, degree (circleMap (ha.1 k)) u • cls (v k)) = 0 := by
        obtain ⟨κ, rfl⟩ := singularCohomologyB.exists_mk_eq x
        have h2 := (hs c).symm
        rw [smul_eq_mul, mul_one, ← hx] at h2
        refine h2.trans ((singularCohomologyB.evalLoop_map ι (circleLoop c) _).trans ?_)
        have h3 : singularChainBoundary _ 2 (w - singularChainPush 2 ι w') =
            loopChain (ι.comp c) := by
          rw [map_sub, hw, singularChainBoundary_singularChainPush, map_add, add_sub_cancel_right]
          exact lmapDomain_loopChain ι c
        have h4 := linearCombination_singularCoboundary_eq (R := ℤ) 1 κ.1
          (w - singularChainPush 2 ι w')
        rw [h3, mem_singularCocycles_iff.1 κ.2, loopChain_eq_single,
          Finsupp.linearCombination_single, one_smul] at h4
        refine Eq.trans ?_ (h4.symm.trans (by simp))
        rfl
      rw [Fintype.sum_option]
      simp only [map_sub, map_sum, map_smul, smul_eq_mul] at h1
      simp only [Option.elim]
      rw [one_mul, ← h1, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  refine ⟨fun i => degree c (cls (v i)), p + w', ?_⟩
  rw [Fintype.sum_option] at hp
  simp only [Option.elim, one_smul, neg_smul, Finset.sum_neg_distrib] at hp
  rw [map_add, hp]
  abel

end FloerAnalysis.TripleManifold
