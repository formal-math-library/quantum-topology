/-
The product of a Kähler submanifold with planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Planes

/-!
# Products of Kähler submanifolds with planes

A Kähler embedding and the identity of the planes, which may be scaled, give a Kähler embedding of
the product.

## Main definitions and results

* `SymplecticKhovanov.planesEquiv`: the splitting of the ambient space.
* `SymplecticKhovanov.range_planesEmbedding`: the image.
* `SymplecticKhovanov.differentialAt_planesEmbedding`: the derivative.
* `SymplecticKhovanov.isKahlerEmbedding_planesEmbedding`
-/

open Set EmbeddedKahler HeegaardFloer SeidelSmith Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : M → E} {s : ℝ}

/-- The image of the product with the planes. -/
theorem range_planesEmbedding (hs : s ≠ 0) :
    range (planesEmbedding s N ι) = overPlanes (range ι) N := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, rfl⟩
  · rintro ⟨m, hm⟩
    refine ⟨(m, s⁻¹ • p.snd.ofLp), ?_⟩
    rw [planesEmbedding, smul_inv_smul₀ hs]
    exact congrArg (fun y => planePoint (N := N) y p.snd.ofLp) hm

variable (N E) in
/-- The splitting of the product, where the planes are scaled by `s`. -/
def planesEquiv (hs : s ≠ 0) : (E × (Fin N → ℂ)) ≃L[ℝ] PlaneSpace E N :=
  ((ContinuousLinearEquiv.refl ℝ E).prodCongr ((ContinuousLinearEquiv.smulLeft
    (Units.mk0 s hs)).trans (PiLp.continuousLinearEquiv 2 ℝ fun _ => ℂ).symm)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).symm

variable [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The derivative of the product with the planes, as a linear map. -/
theorem hasMFDerivAt_planesEmbedding (hs : s ≠ 0) (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (p : M × (Fin N → ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, PlaneSpace E N) (planesEmbedding s N ι) p
      ((planesEquiv N E hs : (E × (Fin N → ℂ)) →L[ℝ] PlaneSpace E N).comp
        (((differentialAt ι p.1).comp (joinSplitting d N).fst).prod (joinSplitting d N).snd)) := by
  have h1 := ((hι p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_joinFst (d := d) (n := N) p)
  have h2 := hasMFDerivAt_joinSnd (d := d) (n := N) p
  exact (planesEquiv N E hs).hasFDerivAt.hasMFDerivAt.comp p
    (show HasMFDerivAt 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, E × (Fin N → ℂ))
      (fun p : M × (Fin N → ℂ) => (ι p.1, p.2)) p _ from ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩)

/-- The derivative of the product with the planes. -/
theorem differentialAt_planesEmbedding (hs : s ≠ 0)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) (p : M × (Fin N → ℂ))
    (v : (Fin d → ℂ) × (Fin N → ℂ)) :
    differentialAt (planesEmbedding s N ι) p (joinEquiv d N v) =
      planePoint (differentialAt ι p.1 v.1) (s • v.2) := by
  rw [differentialAt, (hasMFDerivAt_planesEmbedding hs hι p).mfderiv]
  show planePoint (differentialAt ι p.1 ((joinEquiv d N).symm (joinEquiv d N v)).1)
    (s • ((joinEquiv d N).symm (joinEquiv d N v)).2) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The product with the planes is smooth. -/
theorem contMDiff_planesEmbedding (hs : s ≠ 0) (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) :
    ContMDiff 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, PlaneSpace E N) ∞ (planesEmbedding (M := M) s N ι) :=
  (planesEquiv N E hs).contDiff.contMDiff.comp
    (((hι.comp contMDiff_fst).prodMk_space contMDiff_snd).comp contMDiff_ofJoined)

/-- The product of an immersion with the planes is one. -/
theorem isImmersion_planesEmbedding [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] (hs : s ≠ 0)
    (h : IsImmersion 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) :
    IsImmersion 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, PlaneSpace E N) ∞ (planesEmbedding (M := M) s N ι) := by
  have hsm := contMDiff_planesEmbedding (N := N) hs h.contMDiff
  obtain ⟨F, _, _, h⟩ := h
  refine IsImmersionOfComplement.isImmersion (F := F) fun p => ?_
  have hp := h p.1
  refine IsImmersionAtOfComplement.mk_of_continuousAt hsm.continuous.continuousAt
    (((joinEquiv d N).symm.prodCongr (.refl ℝ F)).trans
      (((ContinuousLinearEquiv.prodAssoc ℝ (Fin d → ℂ) (Fin N → ℂ) F).trans
        ((ContinuousLinearEquiv.refl ℝ _).prodCongr (.prodComm ℝ _ _))).trans
          ((ContinuousLinearEquiv.prodAssoc ℝ (Fin d → ℂ) F (Fin N → ℂ)).symm.trans
            ((hp.equiv.prodCongr (.refl ℝ _)).trans (planesEquiv N E hs)))))
    ((hp.domChart.prod (OpenPartialHomeomorph.refl (Fin N → ℂ))).transHomeomorph
      (joinEquiv d N).toHomeomorph)
    ((planesEquiv N E hs).symm.toHomeomorph.transOpenPartialHomeomorph
      ((hp.codChart.prod (OpenPartialHomeomorph.refl (Fin N → ℂ))).transHomeomorph
        (planesEquiv N E hs).toHomeomorph)) ?_ ?_ ?_ ?_ ?_
  · exact ⟨hp.mem_domChart_source, mem_univ _⟩
  · refine ⟨?_, mem_univ _⟩
    show ((planesEquiv N E hs).symm (planesEquiv N E hs (ι p.1, p.2))).1 ∈ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hp.mem_codChart_source
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (joinEquiv d N).contDiff.contMDiff.comp_contMDiffOn
        ((((contMDiffOn_of_mem_maximalAtlas hp.domChart_mem_maximalAtlas).comp
          contMDiff_fst.contMDiffOn fun q hq => hq).prodMk_space contMDiff_snd.contMDiffOn).comp
            contMDiff_ofJoined.contMDiffOn fun q hq => hq.1)
    · exact contMDiff_toJoined.comp_contMDiffOn
        (((contMDiffOn_symm_of_mem_maximalAtlas hp.domChart_mem_maximalAtlas).comp
          (contDiff_fst.comp (joinEquiv d N).symm.contDiff).contMDiff.contMDiffOn
            fun q hq => hq.1).prodMk
              (contDiff_snd.comp (joinEquiv d N).symm.contDiff).contMDiff.contMDiffOn)
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (planesEquiv N E hs).contDiff.contMDiff.comp_contMDiffOn
        (((contMDiffOn_of_mem_maximalAtlas hp.codChart_mem_maximalAtlas).comp
          (contDiff_fst.comp (planesEquiv N E hs).symm.contDiff).contMDiff.contMDiffOn
            fun q hq => hq.1).prodMk_space
              (contDiff_snd.comp (planesEquiv N E hs).symm.contDiff).contMDiff.contMDiffOn)
    · exact (planesEquiv N E hs).contDiff.contMDiff.comp_contMDiffOn
        (((contMDiffOn_symm_of_mem_maximalAtlas hp.codChart_mem_maximalAtlas).comp
          (contDiff_fst.comp (planesEquiv N E hs).symm.contDiff).contMDiff.contMDiffOn
            fun q hq => hq.1).prodMk_space
              (contDiff_snd.comp (planesEquiv N E hs).symm.contDiff).contMDiff.contMDiffOn)
  · intro x hx
    obtain ⟨v, rfl⟩ := (joinEquiv d N).surjective x
    have h1 : v.1 ∈ (hp.domChart.extend 𝓘(ℝ, Fin d → ℂ)).target := by
      simpa using hx
    have h2 : hp.codChart (ι (hp.domChart.symm v.1)) = hp.equiv (v.1, 0) := hp.writtenInCharts h1
    have h3 : ∀ w : (Fin d → ℂ) × (Fin N → ℂ), planesEquiv N E hs
        (hp.codChart ((planesEquiv N E hs).symm (planesEquiv N E hs
          (ι (hp.domChart.symm w.1), w.2))).1, ((planesEquiv N E hs).symm (planesEquiv N E hs
            (ι (hp.domChart.symm w.1), w.2))).2) =
        planesEquiv N E hs (hp.codChart (ι (hp.domChart.symm w.1)), w.2) := fun w => by
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have h4 : (joinEquiv d N).symm (joinEquiv d N v) = v := (joinEquiv d N).symm_apply_apply v
    refine (h3 ((joinEquiv d N).symm (joinEquiv d N v))).trans ?_
    show _ = planesEquiv N E hs (hp.equiv (((joinEquiv d N).symm (joinEquiv d N v)).1, 0),
      ((joinEquiv d N).symm (joinEquiv d N v)).2)
    rw [h4, h2]

/-- **The product of a Kähler embedding with planes is one.** -/
theorem isKahlerEmbedding_planesEmbedding [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] (hs : 0 < s)
    (hι : IsKahlerEmbedding (d := d) ι) :
    IsKahlerEmbedding (d := d + N) (planesEmbedding s N ι) := by
  refine ⟨⟨isImmersion_planesEmbedding hs.ne' hι.1.isImmersion, ?_⟩, ?_, fun p v => ?_⟩
  · exact (planesEquiv N E hs.ne').toHomeomorph.isEmbedding.comp
      (hι.1.isEmbedding.prodMap Topology.IsEmbedding.id)
  · rw [range_planesEmbedding hs.ne']
    exact hι.2.1.preimage (WithLp.prod_continuous_ofLp 2 E (EuclideanSpace ℂ (Fin N))).fst
  · obtain ⟨v, rfl⟩ := (joinEquiv d N).surjective v
    rw [← joinEquiv_smul, differentialAt_planesEmbedding hs.ne' hι.1.contMDiff,
      differentialAt_planesEmbedding hs.ne' hι.1.contMDiff]
    rw [Prod.smul_fst, Prod.smul_snd, hι.2.2, smul_comm]
    rfl

end SymplecticKhovanov
