/-
A circle of a ball with an empty disc in its level cuts the ball into two balls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Half
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Tangency
import Canon.Other.Proofs.Lemmas.Knot.Alexander.SphereCircles

/-!
# Cutting a ball along a circle

If the boundary of a ball meets the box of a cut only in the vertical cylinder, the cut divides
the ball into two balls closed off by standard caps.

## Main results

* `HandleCalculus.Gamma4.isBall_image`: the image of the unit ball under any diffeomorphism is a
  ball.
* `HandleCalculus.Gamma4.Cut.exists_divides`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (roundSphere cylinder capAbove capBelow cutBox conjFst)

/-- The image of the unit ball under any diffeomorphism is a ball: a mirror may be put first. -/
theorem isBall_image (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : IsBall (φ '' unitBall) := by
  set D : ((ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) → ℂ × ℝ → ℝ := fun f x =>
    LinearMap.det ((fderiv ℝ f x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ)
  have hne : ∀ x, D φ x ≠ 0 := fun x h0 => by
    have h1 : (fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x) =
        ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
      rw [← fderiv_comp x (φ.symm.contDiff.differentiable (by simp) _)
        (φ.contDiff.differentiable (by simp) _)]
      have e : ⇑φ.symm ∘ ⇑φ = id := funext φ.symm_apply_apply
      rw [e]
      exact fderiv_id
    have h2 := congrArg
      (fun L : (ℂ × ℝ) →L[ℝ] ℂ × ℝ => LinearMap.det (L : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ)) h1
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h2
    simp only [D] at h0
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  have hc : Continuous (D φ) := ContinuousLinearMap.continuous_det.comp
    (φ.contDiff.continuous_fderiv (by simp))
  by_cases h : ∀ x, 0 < D φ x
  · exact ⟨φ, h, rfl⟩
  push Not at h
  obtain ⟨x₀, hx₀⟩ := h
  have hneg : ∀ x, D φ x < 0 := fun x => by
    by_contra hx
    obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x₀) (mem_univ x)
      hc.continuousOn ⟨hx₀, not_lt.1 hx⟩
    exact hne y hy
  refine ⟨conjFst.trans φ, fun x => ?_, ?_⟩
  · have hd : fderiv ℝ (conjFst.trans φ) x = (fderiv ℝ φ (conjFst x)).comp
        ((Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) :
          (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) := by
      rw [Diffeomorph.coe_trans, fderiv_comp x (φ.contDiff.differentiable (by simp) _)
        (conjFst.contDiff.differentiable (by simp) _)]
      congr 1
      exact (Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).fderiv
    have hm : (((Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) :
        (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) =
        LinearMap.prodMap Complex.conjAe.toLinearEquiv.toLinearMap LinearMap.id := rfl
    rw [hd, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hm, LinearMap.det_prodMap,
      Complex.det_conjAe, LinearMap.det_id]
    have h1 := hneg (conjFst x)
    simp only [D] at h1
    linarith
  · rw [image_trans]
    congr 1
    have hn : ∀ p, Canon.Alexander.sqNorm (conjFst p) = Canon.Alexander.sqNorm p := fun p => by
      simp [Canon.Alexander.sqNorm]
    ext p
    refine ⟨fun ⟨q, hq, e⟩ => e ▸ (hn q).trans_le hq, fun hp => ⟨conjFst p, (hn p).trans_le hp, ?_⟩⟩
    simp

namespace Cut

variable {c : Cut}

/-- **Cuts divide balls into balls.** -/
theorem exists_divides {B : Set (ℂ × ℝ)} (hB : IsBall B) {κ : ℝ} (hκ : 0 < κ)
    (hbox : c.map ⁻¹' frontier B ∩ cutBox κ = cylinder (Icc (-5) 5)) :
    ∃ B₁ B₂, c.Divides B B₁ B₂ := by
  obtain ⟨φ, hpos, rfl⟩ := id hB
  -- in the chart of the cut the boundary is a sphere with a function
  set Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := φ.trans c.map.symm
  set S : Set (ℂ × ℝ) := c.map ⁻¹' frontier (φ '' unitBall) with hSdef
  have hS : S = frontier (Φ '' unitBall) := by
    rw [hSdef, frontier_image, frontier_image]
    show _ = (c.map.symm ∘ φ) '' _
    rw [image_comp]
    exact (c.map.toEquiv.image_symm_eq_preimage _).symm
  have huS : ∀ p, p ∈ S ↔ ballFun Φ p = 0 := fun p => by
    rw [hS, frontier_image_unitBall]; rfl
  have hu' : ∀ p ∈ S, fderiv ℝ (ballFun Φ) p ≠ 0 := fun p hp =>
    fderiv_ballFun_ne_zero Φ ((huS p).1 hp)
  have hsep : Canon.Alexander.SeparatedByCircles S := by
    rw [hS, frontier_image]
    exact Canon.Alexander.separatedByCircles_image Φ.continuous.continuousOn Φ.injective.injOn
  have hSc : IsCompact S := hS ▸ isCompact_frontier_image_unitBall Φ
  have hSconn : IsConnected S := by
    rw [hS, frontier_image]
    exact Canon.Alexander.isConnected_roundSphere.image _ Φ.continuous.continuousOn
  obtain ⟨P, Q, hP, hQ, hPQ, hPb, hQb, he, hPc, hQc⟩ := exists_parts hSc hSconn hsep hκ hbox
  obtain ⟨F₂, hF₂⟩ := isRoundable_half (contDiff_ballFun Φ) huS hu' hsep hκ hP hQ hPQ hPb hQb hPc
    hQc hbox he
  -- the other part, seen upside down
  have hfp : Continuous flipPoint :=
    (conjPlane.continuous.comp continuous_fst).prodMk continuous_snd.neg
  have hfi : Injective flipPoint := LeftInverse.injective flipPoint_flipPoint
  set Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := φ.trans c.flip.map.symm
  set S' : Set (ℂ × ℝ) := c.flip.map ⁻¹' frontier (φ '' unitBall) with hS'def
  have hS' : S' = frontier (Ψ '' unitBall) := by
    rw [hS'def, frontier_image, frontier_image]
    show _ = (c.flip.map.symm ∘ φ) '' _
    rw [image_comp]
    exact (c.flip.map.toEquiv.image_symm_eq_preimage _).symm
  have huS' : ∀ p, p ∈ S' ↔ ballFun Ψ p = 0 := fun p => by
    rw [hS', frontier_image_unitBall]; rfl
  have hsep' : Canon.Alexander.SeparatedByCircles S' := by
    rw [hS', frontier_image]
    exact Canon.Alexander.separatedByCircles_image Ψ.continuous.continuousOn Ψ.injective.injOn
  have hbox' : S' ∩ cutBox κ = cylinder (Icc (-5) 5) := by
    rw [hS'def, preimage_flip, ← image_flipPoint_cutBox κ, ← image_inter hfi, hbox,
      image_flipPoint_cylinder]
    congr 1; ext z; simp [and_comm, neg_le]
  have hPb' : flipPoint '' Q ∩ cutBox κ = cylinder (Icc 2 5) := by
    rw [← image_flipPoint_cutBox κ, ← image_inter hfi, hQb, image_flipPoint_cylinder]
    congr 1; ext z; simp
  have hQb' : flipPoint '' P ∩ cutBox κ = cylinder (Icc (-5) (-2)) := by
    rw [← image_flipPoint_cutBox κ, ← image_inter hfi, hPb, image_flipPoint_cylinder]
    congr 1; ext z; simp [and_comm, neg_le, le_neg]
  have he' : S' = flipPoint '' Q ∪ cylinder (Icc (-2) 2) ∪ flipPoint '' P := by
    rw [hS'def, preimage_flip, ← hSdef, he, image_union, image_union, image_flipPoint_cylinder,
      show Neg.neg ⁻¹' Icc (-2 : ℝ) 2 = Icc (-2) 2 by ext z; simp [and_comm, neg_le]]
    rw [union_comm _ (flipPoint '' Q), union_comm (flipPoint '' P), ← union_assoc]
  obtain ⟨F₁, hF₁⟩ := isRoundable_half (contDiff_ballFun Ψ) huS'
    (fun p hp => fderiv_ballFun_ne_zero Ψ ((huS' p).1 hp)) hsep' hκ (hQ.image hfp) (hP.image hfp)
    ((disjoint_image_iff hfi).2 hPQ.symm) hPb' hQb' (hQc.image _ hfp.continuousOn)
    (hPc.image _ hfp.continuousOn) hbox' he'
  refine ⟨(F₁.trans c.flip.map) '' unitBall, (F₂.trans c.map) '' unitBall, hB, isBall_image _,
    isBall_image _, κ, hκ, P, Q, hP, hQ, hPQ, hPb, hQb, he, ?_, ?_⟩
  · rw [frontier_image]
    apply hfi.image_injective
    rw [← preimage_flip, Diffeomorph.coe_trans, image_comp, hF₁,
      Function.Injective.preimage_image (f := ⇑c.flip.map) c.flip.map.injective, image_union,
          image_flipPoint_capAbove, neg_neg]
  · rw [frontier_image, Diffeomorph.coe_trans, image_comp, hF₂,
      Function.Injective.preimage_image (f := ⇑c.map) c.map.injective]

end Cut

end HandleCalculus.Gamma4

end
