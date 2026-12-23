/-
Isotopies through affine maps have maps.
-/
import Canon.Lemmas.FloerLinks.Moved.MovedMap
import Canon.Lemmas.FloerLinks.TraceMatching.Composites
import Canon.Lemmas.FoamCategories.Lasagna.TracingEvent

/-!
# Slides, turns and other affine isotopies

An isotopy of the plane through affine maps that keep the orientation moves every diagram along.
Over a short time it has a map, as little is moved; so it has one over all the time.

## Main results

* `FloerLinks.OrientedAffine.exists_isIsotopyMap`: **affine isotopies have maps**.
-/

open Set Filter Topology GlFoam FoamCat

noncomputable section

namespace FloerLinks.OrientedAffine

open TraceMatching

variable {N : ℕ} {D : DrawnDiagram} {A B C : OrientedAffine}

/-- The traces of an isotopy that ends, on every resolution, in the affine map from one image of
the diagram to another make up a map. -/
def IsReached (N : ℕ) (D : DrawnDiagram) (B A : OrientedAffine) : Prop :=
  ∃ (ω : PlaneIsotopy) (F : GradedChainMap N (B.diagram D) (A.diagram D) 0),
    IsTraceMap (A := B.diagram D) (B := A.diagram D) ω (Equiv.refl _) F ∧
      ∀ r, ∀ x ∈ webSupport (D.resolution r), ω.toFun 1 (B.map x) = A.map x

theorem IsReached.trans (h : IsReached N D C B) (h' : IsReached N D B A) : IsReached N D C A := by
  obtain ⟨ψ, F, hF, hψ⟩ := h
  obtain ⟨χ, G, hG, hχ⟩ := h'
  obtain ⟨ω, hω, H, hH, -⟩ := hF.trans hG
  exact ⟨ω, H, hH, fun r x hx => by rw [hω, hψ r x hx, hχ r x hx]⟩

/-- **Affine isotopies have maps.** -/
theorem exists_isIsotopyMap (hD : D.IsUncoloured) {ψ : PlaneIsotopy} {A : ℝ → OrientedAffine}
    (h : ∀ t x, ψ.toFun t x = (A t).map x) :
    ∃ F : GradedChainMap N D ((A 1).diagram D) 0,
      IsIsotopyMap (D := D) (D' := (A 1).diagram D) ψ (Equiv.refl _) F := by
  have h0 : ∀ x, (A 0).map x = x := fun x => (h 0 x).symm.trans (ψ.2.2 x)
  have near : ∀ t, ∀ᶠ s in 𝓝 t, IsReached N D (A t) (A s) ∧ IsReached N D (A s) (A t) := by
    intro t
    obtain ⟨η, hη, hstep⟩ := Supplements.exists_isTracingMap_stepMap N hD (A t)
    have close : ∀ p, ∀ᶠ s in 𝓝 t, ‖(A s).map p - (A t).map p‖ < η := fun p => by
      have hc : Continuous fun s => (A s).map p := by
        simp only [← h]
        exact ψ.2.1.comp (continuous_id.prodMk continuous_const)
      filter_upwards [hc.tendsto t (Metric.ball_mem_nhds _ hη)] with s hs
      rwa [mem_preimage, Metric.mem_ball, dist_eq_norm] at hs
    have all : ∀ᶠ s in 𝓝 t, ∀ e, ‖(A s).map (D.tail e) - (A t).map (D.tail e)‖ < η ∧
        ‖(A s).map (D.head e) - (A t).map (D.head e)‖ < η :=
      eventually_all.2 fun e => (close _).and (close _)
    have reach : ∀ {B C : OrientedAffine},
        (∀ e, ‖B.map (D.tail e) - (A t).map (D.tail e)‖ < η ∧
          ‖B.map (D.head e) - (A t).map (D.head e)‖ < η) →
        (∀ e, ‖C.map (D.tail e) - (A t).map (D.tail e)‖ < η ∧
          ‖C.map (D.head e) - (A t).map (D.head e)‖ < η) → IsReached N D C B := by
      intro B C hB hC
      obtain ⟨ω, hω, he⟩ := hstep B C hB hC
      refine ⟨ω, _, isTraceMap_of_isTracingMap hω, fun r x hx => ?_⟩
      rw [he (C.stateEquiv D r) (C.image_webSupport (C.isRenaming_resolution D r) ▸
        mem_image_of_mem C.map hx), between_apply]
    have self := all.self_of_nhds
    exact all.mono fun s hs => ⟨reach hs self, reach self hs⟩
  obtain ⟨χ, G, hG, hχ⟩ := PreconnectedSpace.induction₂' (fun s t => IsReached N D (A s) (A t)) near
    ⟨fun _ _ _ => .trans⟩ 0 1
  obtain ⟨ω, hω, F, hF, -⟩ :=
    (isTraceMap_of_isTracingMap (isTracingMap_movedMap (N := N) (A 0) hD h0)).trans hG
  have hend : ∀ r, EqOn (ω.toFun 1) (ψ.toFun 1) (webSupport (D.resolution r)) := fun r x hx => by
    rw [hω, h, ← hχ r x hx, h0]
    rfl
  refine ⟨F, IsIsotopyMap.congr (D' := (A 1).diagram D) (IsTracingMap.isIsotopyMap ⟨hD, hD,
    CarriesDiagram.congr (φ := ψ) ?_ fun x hx =>
      (hend 0 (Supplements.markedSupport_subset_webSupport hD 0 hx)).symm,
    fun r r' => ⟨hF.component_eq_zero r r', hF.component_eq r r'⟩⟩) hend⟩
  refine carriesDiagram_of_lineMap (D' := (A 1).diagram D) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) (fun c => (A 1).isPositive_diagram D c) fun e u => ?_
  rw [h]
  exact (A 1).map.toAffineMap.apply_lineMap _ _ _

end FloerLinks.OrientedAffine
