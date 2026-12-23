import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.DiagramSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.OneSurface
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Spread

/-!
# Absolute gradings agree

The vanishing of a defect at some realisation passes between any two admissible pairs on a pointed
surface, hence between the two diagrams of one genus of rational homology spheres; a last step to
a dual partner and back gives it at the given diagram.  So every defect vanishes, and two absolute
gradings agree.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.spreadsAlong_of_isDefect`: the spread along
  a surface.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.agree_of_isAbsoluteGrading`: absolute
  gradings agree. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FloerAnalysis Manifold3 FloerTheory.GradingDefect
  FurtherProofs.DInvariant.FloerTheory.GradingDefect

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

/-- **Vanishing spreads along a surface**: of two diagrams of rational homology spheres on one
pointed oriented surface, a defect vanishes on the second once it does on the first. -/
theorem spreadsAlong_of_isDefect {f : DegreeFamily} (hf : IsDefect f) : SpreadsAlong f := by
  intro Y _ _ _ _ _ Y' _ _ _ _ _ o o' hY hY' D D' e hg hgen he hz hzero t y hy
  obtain ⟨hS, -, -, -⟩ := isAttachingFamily_diagram D
  have : CompactSpace D.Surface := hS.compactSpace
  have h0 : D.genus + 1 - 1 = D.genus + 1 - 1 := rfl
  have h' : D.genus + 1 - 1 = D'.genus + 1 - 1 := by omega
  set E : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface := Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞
  have hE : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E x : ℂ →L[ℝ] ℂ).det := fun x => by
    simp [E, mfderiv_id, ContinuousLinearMap.det]
  have hab := isAdmissiblePair_read hY D h0 E rfl
  have hab' := isAdmissiblePair_read hY' D' h' e hz
  set a' := fun i => ⇑e.symm ∘ D'.lower (Fin.cast h' i) with ha'def
  set b' := fun i => ⇑e.symm ∘ D'.upper (Fin.cast h' i) with hb'def
  have hg' : 2 ≤ D.genus + 1 - 1 := by omega
  have hV' : VanishesSomewhere f a' b' D.basepoint 1 :=
    (iff_of_steps (V := fun a b => VanishesSomewhere f a b D.basepoint 1) hS
      (fun _ _ _ => vanishesSomewhere_stepRight hf hS hg')
      (fun _ _ _ => vanishesSomewhere_stepLeft hf hS hg') hab hab').1
      ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, D, hY,
        isRealisedBy_read D h0 E hE rfl, hzero⟩
  -- to a dual partner and back
  obtain ⟨hA, hB, hAB⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram
    (a := D'.lower) (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  have hfin : (circleSet a' ∩ circleSet b').Finite := by
    refine ((finite_curves_inter hA hB hAB).preimage e.injective.injOn).subset fun x hx => ?_
    simp only [ha'def, hb'def, circleSet, mem_inter_iff, mem_iUnion, mem_range, comp_apply] at hx
    obtain ⟨⟨i, u, rfl⟩, j, v, hv⟩ := hx
    exact ⟨mem_iUnion.2 ⟨_, u, (e.apply_symm_apply _).symm⟩, mem_iUnion.2 ⟨_, v,
      (e.apply_symm_apply _).symm.trans (congrArg e hv)⟩⟩
  obtain ⟨c, -, hdual, hdis, hc⟩ := exists_dual_partner hS hab'.upper
    (F := fun _ : Fin 1 => a') (fun _ => hab'.lower) (fun _ => hab'.symm.transverse) hfin
  have hac := (hc 0).symm
  have htriple : circleSet a' ∩ circleSet b' ∩ circleSet c = ∅ := disjoint_iff_inter_eq_empty.1 hdis
  have hVc := vanishesSomewhere_stepRight hf hS hg' hab' hac ⟨1, hdual⟩ htriple hV'
  have hat : VanishesAt f a' b' D.basepoint 1 := vanishesAt_of_dualPair hf hg' hac hab' (σ := 1)
    hdual.symm (by rwa [inter_right_comm]) hVc
  exact hat hY' D' (isRealisedBy_read D' h' e he hz) t y hy

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **Two absolute gradings agree** on the diagrams of rational homology spheres. -/
theorem agree_of_isAbsoluteGrading (o : Manifold.Orientation (𝓡 3) Y)
    (hY : IsRationalHomologySphere (𝓡 3) Y) (t : Manifold.VectorFieldClass (𝓡 3) Y)
    {deg deg' : DegreeFamily} (hdeg : IsAbsoluteGrading deg) (hdeg' : IsAbsoluteGrading deg')
    (D : AnalyticDiagram o) (hg : 0 < D.genus) : ∀ x ∈ D.spinGenerators t, deg D x = deg' D x :=
  agree_of_forall_spreadsInGenus
    (fun _ hf => spreadsInGenus_of_spreadsAlong (spreadsAlong_of_isDefect hf)) o hY t deg deg'
    hdeg hdeg' D hg

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
