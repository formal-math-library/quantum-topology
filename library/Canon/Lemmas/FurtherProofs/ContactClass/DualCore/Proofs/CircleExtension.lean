/-
Maps of a Heegaard surface to the circle extend over the body of the upper circles.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualStep
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.CirclesSpan
import Canon.Lemmas.FurtherProofs.GradingAgreement.Proofs.SystemChain

/-!
# Circle maps extend over the upper body

A map of the surface of a Heegaard diagram to the circle of degree zero along the upper circles
has the windings of a map of the upper body, hence differs from its restriction by the exponential
of a real function, and that extends by the theorem of Tietze.

## Main results

* `FurtherProofs.ContactClass.DualCore.exists_extension`: the extension.
-/

open scoped Manifold ContDiff
open Set Topology HeegaardFloer Bruschlinsky Manifold3

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- **Circle maps extend.**  A circle map on the surface of a diagram of degree zero on the upper
circles extends over the upper body. -/
theorem exists_extension {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (w : C(D.Surface, Circle))
    {b : Fin (D.genus + 1 - 1) → C(Circle, D.Surface)} (hb : ∀ i, ⇑(b i) = D.upper i)
    (hw : ∀ i, Circle.degree (w.comp (b i)) = 0) :
    ∃ V : C(D.upperBody, Circle), ∀ (x : D.Surface) (y : D.upperBody), (y : M) = D.inclusion x →
      V y = w x := by
  have hD := D.isDiagram.isPointed
  obtain ⟨hS, -, hB, -⟩ := FloerTheory.GradingAgreement.isAttachingFamily_diagram D
  have := hS.compactSpace
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace D.Surface := ChartedSpace.locallyPathConnectedSpace ℂ _
  have : PathConnectedSpace D.Surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let j : D.Surface ≃ₜ ↥(D.lowerBody ∩ D.upperBody) :=
    D.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr D.isDiagram.complexStructure.range_eq)
  let jC : C(D.Surface, ↥(D.lowerBody ∩ D.upperBody)) := j
  let kC : C(↥(D.lowerBody ∩ D.upperBody), D.Surface) := j.symm
  have hkj : kC.comp jC = .id _ := ContinuousMap.ext j.symm_apply_apply
  let incl : C(↥(D.lowerBody ∩ D.upperBody), D.upperBody) :=
    ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  -- dual classes of the upper circles
  obtain ⟨d, hd, hdual⟩ := GradingAgreement.exists_dual_system hS hB
  obtain ⟨v, hv, -⟩ := hdual.exists_dual_classes hB hd
  obtain ⟨e, he⟩ := hD.isHeegaardSplitting.exists_homeomorph_snd
  obtain ⟨L, hL⟩ := FloerAnalysis.CLS.exists_linearMap_eq_add
    (inter_subset_right : D.lowerBody ∩ D.upperBody ⊆ D.upperBody) e
    (fun x => (and_iff_left x.2).trans (he x)) (hS.of_homeomorph j) (a := fun i => jC.comp (b i))
    (fun i => (hD.upper_bounds i).imp fun F hF => ⟨hF.1.continuous, hF.2.1, fun z u hz =>
      (hF.2.2.2 z u hz).trans (congrArg D.inclusion (congrFun (hb i) u).symm)⟩)
    (v := fun i => pullback kC (v i)) fun i i' => by
      rw [degree_pullback, ← ContinuousMap.comp_assoc, hkj, ContinuousMap.id_comp, ← hv i i']
      exact congrArg (fun γ => degree γ (v i')) (ContinuousMap.ext (congrFun (hb i)))
  obtain ⟨V, hV⟩ := cls_surjective (L (cls (w.comp kC)))
  -- the restriction has the windings of the given map
  have hcls : cls w = cls (V.comp (incl.comp jC)) := by
    obtain ⟨x₀⟩ := D.nonemptySurface
    refine sub_eq_zero.1 (eq_zero_of_loopPairing_eq_zero x₀ _ fun a => ?_)
    have h := hL (((loopPairing x₀).flip a).toIntLinearMap ∘ₗ pullback jC) (cls (w.comp kC))
    have h0 : ∀ i, degree (jC.comp (b i)) (cls (w.comp kC)) = 0 := fun i => by
      rw [degree_cls, ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc kC, hkj,
        ContinuousMap.id_comp, hw]
    simp only [h0, zero_mul, Finset.sum_const_zero, add_zero, ← hV] at h
    rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero]
    refine Eq.trans ?_ h
    show _ = loopPairing x₀ (cls ((w.comp kC).comp jC)) a
    rw [ContinuousMap.comp_assoc, hkj, ContinuousMap.comp_id]
  obtain ⟨θ, hθ⟩ := cls_eq_cls_iff.1 hcls
  have : CompactSpace (handlebody D.genus) := isCompact_iff_compactSpace.1 (isCompact_handlebody _)
  have : CompactSpace D.upperBody := e.symm.compactSpace
  have hcl : IsClosedEmbedding (incl.comp jC) := (incl.comp jC).continuous.isClosedEmbedding
    ((inclusion_injective inter_subset_right).comp j.injective)
  obtain ⟨Θ, hΘ⟩ := θ.exists_extension hcl
  refine ⟨V * (Circle.exp : C(ℝ, Circle)).comp Θ, fun x y hxy => ?_⟩
  obtain rfl : incl (jC x) = y := Subtype.ext hxy.symm
  have h1 := hθ x
  rw [← hΘ] at h1
  exact (div_eq_iff_eq_mul'.1 h1).symm

end FurtherProofs.ContactClass.DualCore

end
