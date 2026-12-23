/-
Two isotopies that follow the free arcs of a diagram alike have one map.
-/
import Canon.Lemmas.FloerLinks.Sweep.Components
import Canon.Lemmas.FloerLinks.TraceMatching.Comparison
import Canon.Lemmas.FloerLinks.TraceMatching.Composites
import Canon.Lemmas.FloerLinks.TraceMatching.Rigidity

/-!
# Isotopies that follow free arcs alike

If two isotopies of a diagram onto another take every plain point to points that come from one
free arc, they renumber the crossings alike, their traces on matched resolutions have the same
ends up to colours, and their chain maps are equal.

## Main results

* `FloerLinks.TraceMatching.renumbering_eq`: one renumbering.
* `FloerLinks.TraceMatching.respects_of_traces`: the difference respects each resolution.
* `FloerLinks.TraceMatching.sameEnds_of_respects`: the traces have the same ends.
* `FloerLinks.TraceMatching.toFun_eq`: **one chain map**.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.TraceMatching

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D E : DrawnDiagram} {ψ ψ' : PlaneIsotopy}
  {σ σ' : Fin D.numCrossings ≃ Fin E.numCrossings}

/-- Points of plain segments with one image come from one free arc. -/
def FollowsAlike (D : DrawnDiagram) (ψ ψ' : PlaneIsotopy) : Prop :=
  ∀ x ∈ plainSupport D, ∀ y ∈ plainSupport D, ψ.toFun 1 x = ψ'.toFun 1 y →
    JoinedIn (freeSupport D) x y

/-- **One renumbering.** -/
theorem renumbering_eq {F G : GradedChainMap N D E 0} (hD : CrossingsApart D)
    (hF : IsTraceMap ψ σ F) (hG : IsTraceMap ψ' σ' G) (h : FollowsAlike D ψ ψ') : σ = σ' := by
  refine Equiv.ext fun c => ?_
  set c' := σ'.symm (σ c) with hc'
  have e : ψ.toFun 1 (D.tail (D.overEdge c)) = ψ'.toFun 1 (D.tail (D.overEdge c')) := by
    rw [(hF.corner c).1, (hG.corner c').1, hc', Equiv.apply_symm_apply]
  have := eq_of_joinedIn_tail hD (not_isPlain (.inl rfl)) (not_isPlain (.inl rfl))
    (h _ (tail_head_mem_plainSupport hD (.inl rfl)).1 _
      (tail_head_mem_plainSupport hD (.inl rfl)).1 e)
  have hcc : c = c' := Sum.inl.inj (D.crossing_injective (a₁ := .inl c) (a₂ := .inl c') this)
  exact ((Equiv.symm_apply_eq _).1 (hc'.symm.trans hcc.symm))

variable {r : D.State} {r' : E.State} {W W' : FoamBetween (D.resolution r) (E.resolution r')}

/-- **The difference of two traces respects the resolution.** -/
theorem respects_of_traces {F G : GradedChainMap N D E 0} (hF : IsTraceMap ψ σ F)
    (hG : IsTraceMap ψ' σ G)
    (h : FollowsAlike D ψ ψ') (hW : IsTraceFoam ψ W) (hW' : IsTraceFoam ψ' W') :
    Respects D r ((ψ.toFun 1).trans (ψ'.toFun 1).symm) := by
  have hplain := image_trans_symm (hF.plain.trans hG.plain.symm)
  refine ⟨image_trans_symm ((image_webSupport hW).trans (image_webSupport hW').symm), hplain,
    fun c z hz => ?_, fun x hx => h x hx _ (hplain.subset ⟨x, hx, rfl⟩) ?_⟩
  · show (ψ'.toFun 1).symm (ψ.toFun 1 z) = z
    rw [Homeomorph.symm_apply_eq]
    obtain ⟨o₁, o₂, u₁, u₂⟩ := hF.corner c
    obtain ⟨o₁', o₂', u₁', u₂'⟩ := hG.corner c
    rcases hz with rfl | rfl | rfl | rfl
    exacts [o₁.trans o₁'.symm, o₂.trans o₂'.symm, u₁.trans u₁'.symm, u₂.trans u₂'.symm]
  · exact ((ψ'.toFun 1).apply_symm_apply _).symm

/-- **Traces that differ by a respectful map have the same ends.** -/
theorem sameEnds_of_respects (hD : CrossingsApart D) (hu : D.IsUncoloured) (hW : IsTraceFoam ψ W)
    (hW' : IsTraceFoam ψ' W') (hg : Respects D r ((ψ.toFun 1).trans (ψ'.toFun 1).symm)) :
    SameEnds N (D.resolution r) (E.resolution r') ψ ψ' := by
  refine sameEnds_of_colour_eq hW hW' (fun p hp => (Homeomorph.symm_apply_eq _).1
    (hg.keeps.apply_of_isVertex hu hp)) fun γ hγ p p' e f hp hpp he hf => ?_
  exact hg.colour_eq hD hu hγ hp he (by
    rwa [Homeomorph.trans_apply, hpp, Homeomorph.symm_apply_apply])

/-- **One chain map.** -/
theorem toFun_eq {F G : GradedChainMap N D E 0} (hD : CrossingsApart D)
    (hF : IsTraceMap ψ σ F) (hG : IsTraceMap ψ' σ' G) (h : FollowsAlike D ψ ψ') (i : ℤ) :
    F.toFun i = G.toFun i := by
  obtain rfl := renumbering_eq hD hF hG h
  refine Sweep.component_ext (fun r r' => ?_) i
  by_cases hr : ∀ c, (r c : ℕ) = r' (σ c)
  · obtain ⟨W, hW, eF⟩ := hF.component_eq r r' hr
    obtain ⟨W', hW', eG⟩ := hG.component_eq r r' hr
    rw [eF, eG, foamMap_eq hW hW' (sameEnds_of_respects hD hF.uncoloured hW hW'
      (respects_of_traces hF hG h hW hW'))]
  · push Not at hr
    rw [hF.component_eq_zero r r' hr, hG.component_eq_zero r r' hr]

end FloerLinks.TraceMatching
