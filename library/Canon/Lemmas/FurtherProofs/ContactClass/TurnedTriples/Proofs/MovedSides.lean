import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BendOff
import Canon.Lemmas.Knot.TubeBoundary

/-!
# Moves off a tube in the surgered manifold

Surgery on a knot does not change its exterior.  So a flow that fixes a neighbourhood of the closed
tube is a flow of the surgered manifold that fixes the tube of the dual knot.

## Main result

* `FurtherProofs.ContactClass.exists_isotopy_preimage`
-/

open Set Filter Function Topology FloerAnalysis Canon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {L L' : Set X.carrier}

/-- The core of a tube is in its closed tube. -/
theorem range_core_subset_closedTube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) :
    range (K 0) ⊆ T.closedTube := by
  rintro _ ⟨t, rfl⟩
  rw [← T.core 0 t]
  exact T.apply_mem_closedTube_iff.2 (by simp)

/-- Points near the dual tube go to points near the tube. -/
theorem eventually_toBase_mem {N : Set X.carrier} (hN : ∀ x ∈ T.closedTube, N ∈ 𝓝 x)
    {y : X₀.carrier} (hy : y ∈ E.tube.closedTube) : ∀ᶠ z in 𝓝 y, E.toBase z ∈ N := by
  by_cases hc : y ∈ range (E.knot 0)
  · have h1 : E.tube.closedTube ∈ 𝓝 y := by
      rw [← mem_interior_iff_mem_nhds, E.tube.interior_closedTube]
      obtain ⟨t, rfl⟩ := hc
      rw [← E.tube.core 0 t]
      exact E.tube.apply_mem_openTube_iff.2 (by simp)
    filter_upwards [h1] with z hz
    exact mem_of_mem_nhds (hN _ ((E.toBase_mem_closedTube_iff z).2 hz))
  · exact (E.contMDiffAt_toBase y hc).continuousAt (hN _ ((E.toBase_mem_closedTube_iff y).2 hy))

/-- The flow of a field that vanishes near the tube, read in the surgered manifold. -/
theorem contMDiff_flow_toBase {ψ : ℝ → X.carrier → X.carrier}
    {Y : X.carrier → EuclideanSpace ℝ (Fin 3)}
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) X.carrier)))
    (hψ : IsFlowOf ψ Y) (hK : ∀ x ∈ T.closedTube, Y =ᶠ[𝓝 x] fun _ => 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun a : ℝ × X₀.carrier => E.toBase.symm (ψ a.1 (E.toBase a.2)) := by
  rintro ⟨t, y⟩
  have hfix {x : X.carrier} (hx : Y x = 0) (t : ℝ) : ψ t x = x :=
    hψ.eq_self_of_field_eq_zero hY hx t
  by_cases hy : y ∈ E.tube.closedTube
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have h1 := eventually_toBase_mem (E := E) (N := {x | Y x = 0}) hK hy
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually h1] with a ha
    rw [hfix ha, Equiv.symm_apply_apply]
  · have h1 : y ∉ range (E.knot 0) := fun h => hy (range_core_subset_closedTube E.tube h)
    have h2 : ψ t (E.toBase y) ∉ T.closedTube := fun h => hy <| by
      have h3 := hψ.map_add (-t) t (E.toBase y)
      rw [neg_add_cancel, hψ.map_zero, hfix (hK _ h).self_of_nhds] at h3
      exact (E.toBase_mem_closedTube_iff y).1 (h3 ▸ h)
    have h3 : E.toBase.symm (ψ t (E.toBase y)) ∉ range (E.knot 0) := fun h => h2 <| by
      have h4 := (E.toBase_mem_core_iff _).2 h
      rw [Equiv.apply_symm_apply] at h4
      exact range_core_subset_closedTube T h4
    have h4 := DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (E.isLocalDiffeomorphAt_toBase h3)
    exact h4.comp (t, y) (hψ.contMDiff.contMDiffAt.comp (t, y)
      (contMDiffAt_fst.prodMk ((E.contMDiffAt_toBase y h1).comp (t, y) contMDiffAt_snd)))

/-- **Moves off the tube are isotopies of the surgered manifold** which fix the tube of the dual
knot. -/
theorem exists_isotopy_preimage (h : HandleCalculus.IsFlowMovableOff 3 T.closedTube L L') :
    ∃ H : ℝ → X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × X₀.carrier => H a.1 a.2) ∧
      (∀ y, H 0 y = y) ∧ (∀ t, ∀ y ∈ E.tube.closedTube, H t y = y) ∧
      H 1 '' (E.toBase ⁻¹' (closure L)ᶜ) = E.toBase ⁻¹' (closure L')ᶜ := by
  induction h with
  | refl =>
    exact ⟨fun _ => Diffeomorph.refl (𝓡 3) _ ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      image_id _⟩
  | tail _ hs ih =>
    obtain ⟨H, hH, h0, hT, h1⟩ := ih
    obtain ⟨ψ, Y, hY, hψ, hK, rfl⟩ := hs
    have hc := contMDiff_flow_toBase (E := E) hY hψ hK
    have hinv (t : ℝ) (x : X.carrier) : ψ (-t) (ψ t x) = x := by
      rw [← hψ.map_add, neg_add_cancel, hψ.map_zero]
    let F (t : ℝ) : X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier :=
      { toFun y := E.toBase.symm (ψ t (E.toBase y))
        invFun y := E.toBase.symm (ψ (-t) (E.toBase y))
        left_inv y := by simp [hinv]
        right_inv y := by simpa using congrArg E.toBase.symm (hinv (-t) (E.toBase y))
        contMDiff_toFun := hc.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := hc.comp (contMDiff_const.prodMk contMDiff_id) }
    refine ⟨fun t => (H t).trans (F t), hc.comp (contMDiff_fst.prodMk hH), fun y => ?_,
      fun t y hy => ?_, ?_⟩
    · change E.toBase.symm (ψ 0 (E.toBase (H 0 y))) = y
      rw [hψ.map_zero, h0, Equiv.symm_apply_apply]
    · change E.toBase.symm (ψ t (E.toBase (H t y))) = y
      rw [hT t y hy, hψ.eq_self_of_field_eq_zero hY
        (hK _ ((E.toBase_mem_closedTube_iff y).2 hy)).self_of_nhds, Equiv.symm_apply_apply]
    · have h2 (A : Set X.carrier) : (closure (ψ 1 '' A))ᶜ = ψ 1 '' (closure A)ᶜ :=
        (congrArg compl ((hψ.timeDiffeo 1).toHomeomorph.image_closure A).symm).trans
          ((hψ.timeDiffeo 1).toHomeomorph.image_compl _).symm
      change F 1 ∘ H 1 '' _ = _
      rw [image_comp, h1, h2, ← E.toBase.image_symm_eq_preimage, ← E.toBase.image_symm_eq_preimage,
        image_image, image_image]
      exact image_congr fun x _ => congrArg (fun x => E.toBase.symm (ψ 1 x)) (by simp)

end FurtherProofs.ContactClass

end
