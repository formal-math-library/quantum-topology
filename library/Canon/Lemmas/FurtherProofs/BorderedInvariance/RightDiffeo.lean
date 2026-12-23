/-
Diffeomorphisms of a glued surface read on its right piece.
-/
import Canon.Lemmas.BorderedFloer.Invariance.DiagramEquiv.Generic
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FurtherProofs.BorderedGlue.RightSystems

/-!
# Diffeomorphisms of the right piece

A diffeomorphism of the glued surface that fixes the fixed side is, read on the right piece, a
diffeomorphism that is the identity on the chart at the puncture.  When it keeps the glued lower
circles and carries one system of the right piece to another one, it identifies the bordered
diagrams of the two systems.

## Main definitions

* `FurtherProofs.BorderedGlue.onRight`: a map of the glued surface read on the right piece.

## Main results

* `FurtherProofs.BorderedGlue.IsRightSystem.nonempty_diagramEquiv`: the identification.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

open scoped Classical in
/-- A map of the glued surface read on the right piece. -/
def onRight (F : GluedSurface L H → GluedSurface L H) (y : H.Surface) : H.Surface :=
  if y ∈ (right L H).source then (right L H).symm (F (right L H y)) else y

/-- The closure of the chart at the puncture is on the fixed side. -/
theorem right_mem_fixedSide {y : H.Surface} (hy : y ∈ (right L H).source)
    (hc : y ∈ closure H.endChart.source) : right L H y ∈ fixedSide L H := by
  rintro ⟨y', hy', he⟩
  exact hy' ((right L H).injOn (mem_source_of_notMem_closure L H hy') hy he ▸ hc)

section Maps

variable {F G : GluedSurface L H → GluedSurface L H}

/-- An injective map that fixes the fixed side keeps the image of the piece. -/
theorem apply_mem_target (hF : Injective F) (hfix : EqOn F id (fixedSide L H))
    {p : GluedSurface L H} (hp : p ∈ (right L H).target) : F p ∈ (right L H).target := by
  by_cases hps : p ∈ fixedSide L H
  · rwa [hfix hps]
  · refine (symm_notMem_closure L H fun h => hps ?_).1
    rwa [← hF (hfix h)]

/-- On the closure of the chart it is the identity. -/
theorem onRight_of_mem_closure (hfix : EqOn F id (fixedSide L H)) {y : H.Surface}
    (hy : y ∈ closure H.endChart.source) : onRight F y = y := by
  by_cases hs : y ∈ (right L H).source
  · rw [onRight, if_pos hs, hfix (right_mem_fixedSide hs hy)]
    exact (right L H).left_inv hs
  · exact if_neg hs

/-- The maps of the piece compose. -/
theorem onRight_onRight (hF : Injective F) (hfix : EqOn F id (fixedSide L H)) (y : H.Surface) :
    onRight G (onRight F y) = onRight (G ∘ F) y := by
  by_cases hs : y ∈ (right L H).source
  · have ht := apply_mem_target hF hfix ((right L H).map_source hs)
    rw [onRight, onRight, onRight, if_pos hs, if_pos hs, if_pos ((right L H).map_target ht),
      (right L H).right_inv ht]
    rfl
  · rw [onRight, onRight, onRight, if_neg hs, if_neg hs, if_neg hs]

/-- The maps of the piece are smooth. -/
theorem contMDiff_onRight (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F) (hi : Injective F)
    (hfix : EqOn F id (fixedSide L H)) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (onRight F) := by
  obtain ⟨he, he'⟩ := mdifferentiableOn_right L H
  intro y
  by_cases hs : y ∈ (right L H).source
  · have ht := apply_mem_target hi hfix ((right L H).map_source hs)
    have h1 := (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
      (right L H).open_source he).contMDiffAt ((right L H).open_source.mem_nhds hs)
    have h2 := (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
      (right L H).open_target he').contMDiffAt ((right L H).open_target.mem_nhds ht)
    refine (h2.comp y ((hF _).comp y h1)).congr_of_eventuallyEq ?_
    filter_upwards [(right L H).open_source.mem_nhds hs] with z hz
    exact if_pos hz
  · have hy : y ∈ H.endChart.source := by
      by_contra h
      exact hs (mem_piece' L H (notMem_disc H h (Metric.ball_subset_ball (by norm_num))))
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [H.endChart.open_source.mem_nhds hy] with z hz
    exact onRight_of_mem_closure hfix (subset_closure hz)

end Maps

section Arcs

variable {F : GluedSurface L H → GluedSurface L H}

/-- A map that keeps a glued arc keeps the arc of the piece. -/
theorem onRight_mem_arc (hi : Injective F) (hfix : EqOn F id (fixedSide L H)) {i : Fin (2 * k)}
    (hlow : MapsTo F (range (lowerCircle L H (.inr i))) (range (lowerCircle L H (.inr i))))
    {y : H.Surface} (hy : y ∈ range (H.arc i)) : onRight F y ∈ range (H.arc i) := by
  have hball := Metric.ball_subset_ball (x := (0 : ℂ)) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  by_cases hys : y ∈ H.endChart.source
  · rwa [onRight_of_mem_closure hfix (subset_closure hys)]
  have hs : y ∈ (right L H).source := mem_piece' L H (notMem_disc H hys hball)
  have hr : range (lowerCircle L H (.inr i)) = gluedArc L H i := range_gluedArcCircle L H i
  rw [hr] at hlow
  have hm := hlow ((mem_gluedArc_iff L H i _).2
    (.inr (.inl ⟨y, ⟨hy, notMem_disc H hys hball⟩, rfl⟩)))
  rw [onRight, if_pos hs]
  by_cases hp : F (right L H y) ∈ fixedSide L H
  · rwa [hi (hfix hp), (right L H).left_inv hs]
  obtain ⟨y', hy', he⟩ := not_not.1 hp
  have hs' := mem_source_of_notMem_closure L H hy'
  have hys' : y' ∉ H.endChart.source := fun h => hy' (subset_closure h)
  rw [← he, (right L H).left_inv hs']
  rw [← he] at hm
  rcases (mem_gluedArc_iff L H i _).1 hm with ⟨x, hx, h⟩ | ⟨y₂, hy₂, h⟩ | ⟨q, -, r, hr, h⟩
  · exact absurd h (right_ne_left L H hys' (mem_piece L H hx.2))
  · exact (right L H).injOn (mem_piece' L H hy₂.2) hs' h ▸ hy₂.1
  · exact absurd h.symm (disjoint_parts L H (rayPoint_half_mem L q).2
      (notMem_disc H hys' hball) q hr).2.2

end Arcs

variable (F : GluedSurface L H ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ GluedSurface L H)

/-- The inverse of a diffeomorphism that fixes the fixed side fixes it. -/
theorem eqOn_symm {F : GluedSurface L H ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ GluedSurface L H}
    (hfix : EqOn F id (fixedSide L H)) : EqOn F.symm id (fixedSide L H) := fun x hx =>
  (congrArg F.symm (hfix hx).symm).trans (F.symm_apply_apply x)

/-- The identity of the glued surface is that of the piece. -/
theorem onRight_id (y : H.Surface) : onRight (L := L) id y = y := by
  by_cases hs : y ∈ (right L H).source
  · exact (if_pos hs).trans ((right L H).left_inv hs)
  · exact if_neg hs

/-- The diffeomorphism of the piece. -/
def onRightDiffeo (hfix : EqOn F id (fixedSide L H)) :
    H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface where
  toFun := onRight F
  invFun := onRight F.symm
  left_inv y := by
    rw [onRight_onRight (F := F) F.injective hfix, show F.symm ∘ F = id from
      funext F.symm_apply_apply, onRight_id]
  right_inv y := by
    rw [onRight_onRight (F := F.symm) F.symm.injective (eqOn_symm hfix), show F ∘ F.symm = id from
      funext F.apply_symm_apply, onRight_id]
  contMDiff_toFun := contMDiff_onRight F.contMDiff F.injective hfix
  contMDiff_invFun := contMDiff_onRight F.symm.contMDiff F.symm.injective (eqOn_symm hfix)

/-- It preserves the orientation. -/
theorem det_onRight_pos (hfix : EqOn F id (fixedSide L H))
    (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x : ℂ →L[ℝ] ℂ).det) (y : H.Surface) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (onRightDiffeo F hfix) y : ℂ →L[ℝ] ℂ).det := by
  have he : (right L H).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := mdifferentiableOn_right L H
  by_cases hs : y ∈ (right L H).source
  · have ht := apply_mem_target F.injective hfix ((right L H).map_source hs)
    have hev : onRightDiffeo F hfix =ᶠ[𝓝 y] (right L H).symm ∘ F ∘ right L H := by
      filter_upwards [(right L H).open_source.mem_nhds hs] with z hz
      exact if_pos hz
    rw [hev.mfderiv_eq]
    have h1 := (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
      (right L H).open_source he.1).contMDiffAt ((right L H).open_source.mem_nhds hs)
    have h2 := (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
      (right L H).open_target he.2).contMDiffAt ((right L H).open_target.mem_nhds ht)
    exact BP.det_mfderiv_comp_pos (f := F ∘ right L H)
      (((F.contMDiff _).comp y h1).mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
      (BP.det_mfderiv_comp_pos (h1.mdifferentiableAt (by simp))
        ((F.contMDiff _).mdifferentiableAt (by simp))
        (BP.det_mfderiv_pos_of_complex (he.mdifferentiableAt hs) (he.mfderiv_injective hs))
        (hpos _))
      (BP.det_mfderiv_pos_of_complex (he.mdifferentiableAt_symm ht) (he.symm.mfderiv_injective ht))
  · have hy : y ∈ H.endChart.source := by
      by_contra h
      exact hs (mem_piece' L H (notMem_disc H h (Metric.ball_subset_ball (by norm_num))))
    have hev : onRightDiffeo F hfix =ᶠ[𝓝 y] id := by
      filter_upwards [H.endChart.open_source.mem_nhds hy] with z hz
      exact onRight_of_mem_closure hfix (subset_closure hz)
    rw [hev.mfderiv_eq, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]

variable {c c' : Fin H.genus → Circle → GluedSurface L H}

/-- **Systems carried by a diffeomorphism.**  A diffeomorphism of the glued surface that fixes the
fixed side, keeps the glued lower circles and carries one system of the right piece to another
one identifies their diagrams. -/
theorem IsRightSystem.nonempty_diagramEquiv (h : IsRightSystem L H c) (hx : CrossesLower L H c)
    (h' : IsRightSystem L H c') (hx' : CrossesLower L H c') (hfix : EqOn F id (fixedSide L H))
    (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x : ℂ →L[ℝ] ℂ).det)
    (hlow : ∀ q, F '' range (lowerCircle L H q) = range (lowerCircle L H q))
    (hc : range (fun j => range (F ∘ c j)) = range (range ∘ c')) :
    Nonempty (DiagramEquiv (rightDiagram h hx) (rightDiagram h' hx')) := by
  have hpiece : ∀ A ⊆ (right L H).source, onRight F '' A =
      (right L H).symm '' (F '' (right L H '' A)) := fun A hA => by
    rw [image_image, image_image]
    exact image_congr fun y hy => if_pos (hA hy)
  have hβ : ∀ {d : Fin H.genus → Circle → GluedSurface L H}, IsRightSystem L H d → ∀ j,
      range ((right L H).symm ∘ d j) ⊆ (right L H).source ∧
        right L H '' range ((right L H).symm ∘ d j) = range (d j) := fun hd j => by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact (right L H).map_target (hd.mem_target j s).1
    · rw [← range_comp]
      exact congrArg range (funext fun s => (right L H).right_inv (hd.mem_target j s).1)
  have hF : Injective F := F.injective
  have hinj : Injective fun j => range (F ∘ c j) := fun i j hij =>
    Transport.injective_range_of_disjoint h.disjoint (hF.image_injective
      (by simpa only [range_comp] using hij))
  obtain ⟨τ, hτ⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint h'.disjoint) hinj hc.symm
  refine ⟨{
    map := onRightDiffeo F hfix
    positive := det_onRight_pos F hfix hpos
    angle_eq := rfl
    chart_image := ?_
    chart_eq := fun a ha => congrArg H.endChart (onRight_of_mem_closure hfix (subset_closure ha))
    alphaPerm := Equiv.refl _
    betaPerm := τ
    alpha_image := fun i => ?_
    beta_image := fun j => ?_
    arc_image := fun i => ?_ }⟩
  · exact (image_congr fun a ha => onRight_of_mem_closure hfix (subset_closure ha)).trans
      (image_id _)
  · show onRight F '' range (H.alpha i) = range (H.alpha i)
    have hs : range (H.alpha i) ⊆ (right L H).source := by
      rintro _ ⟨s, rfl⟩
      exact mem_piece' L H (notMem_disc H (alpha_notMem H i s)
        (Metric.ball_subset_ball (by norm_num)))
    have h1 := hlow (.inl (.inr i))
    rw [show lowerCircle L H (.inl (.inr i)) = right L H ∘ H.alpha i from rfl, range_comp] at h1
    rw [hpiece _ hs, h1, image_image]
    exact (image_congr fun y hy => (right L H).left_inv (hs hy)).trans (image_id _)
  · show onRight F '' range ((right L H).symm ∘ c j) = range ((right L H).symm ∘ c' (τ j))
    rw [hpiece _ (hβ h j).1, (hβ h j).2, ← range_comp, hτ j, ← range_comp]
  · show onRight F '' range (H.arc i) = range (H.arc i)
    have h1 := hlow (.inr i)
    refine subset_antisymm (image_subset_iff.2 fun y hy => ?_) fun y hy => ?_
    · exact onRight_mem_arc hF hfix (fun p hp => h1.le ⟨p, hp, rfl⟩) hy
    · refine ⟨onRight F.symm y, onRight_mem_arc (F := F.symm) F.symm.injective (eqOn_symm hfix)
        (fun p hp => ?_) hy, (onRightDiffeo F hfix).apply_symm_apply y⟩
      obtain ⟨p', hp', rfl⟩ := h1.ge hp
      rwa [F.symm_apply_apply]

end FurtherProofs.BorderedGlue

end
