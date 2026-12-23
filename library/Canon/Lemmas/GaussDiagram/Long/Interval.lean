/-
The based Gauss diagrams at the two ends of an interval of times.
-/
import Canon.Lemmas.GaussDiagram.Long.StableFamily

/-!
# Diagrams along an interval of times

If near every time of an interval the diagrams of the other nearby times are joined by moves, then
so are the diagrams at two regular ends of the interval.

## Main results

* `LongLine.eqvGen_of_forall_sameCode`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace LongLine

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e s t : ℝ}

/-- The diagram of a regular time is joined to the diagrams of the nearby times. -/
theorem eqvGen_of_isRegularTime (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (h : IsRegularTime F a b e) {D D₀ : BasedGaussDiagram}
    (hD : D.HasCode (crossAt F a b e) (posAt F e))
    (hD₀ : ∀ᶠ u in 𝓝[≠] e, ∃ D' : BasedGaussDiagram, D'.HasCode (crossAt F a b u) (posAt F u) ∧
      Relation.EqvGen BasedGaussDiagram.IsReidemeisterMove D₀ D') :
    Relation.EqvGen BasedGaussDiagram.IsReidemeisterMove D D₀ := by
  obtain ⟨E, hE⟩ := h.exists_hasCode_nearby hF
  obtain rfl := hD.unique hE.self_of_nhds
  obtain ⟨u, ⟨D', hD', hstep⟩, hu⟩ :=
    (hD₀.and (hE.filter_mono nhdsWithin_le_nhds)).exists
  exact Relation.EqvGen.symm _ _ (hD'.unique hu ▸ hstep)

/-- **The two ends of an interval of times.**  If the diagrams near every time of `[s, t]` are
joined by moves, then so are the diagrams of two regular times `s` and `t`. -/
theorem eqvGen_of_forall_sameCode (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, SameCode F a b u) (hs : IsRegularTime F a b s)
    (ht : IsRegularTime F a b t) {D D' : BasedGaussDiagram}
    (hD : D.HasCode (crossAt F a b s) (posAt F s))
    (hD' : D'.HasCode (crossAt F a b t) (posAt F t)) :
    Relation.EqvGen BasedGaussDiagram.IsReidemeisterMove D D' := by
  have : Nonempty BasedGaussDiagram := ⟨D⟩
  choose! c hc using h
  have hloc : ∀ u ∈ Icc s t, ∀ᶠ v in 𝓝[Icc s t] u,
      Relation.EqvGen BasedGaussDiagram.IsReidemeisterMove (c u) (c v) := by
    intro u hu
    obtain ⟨V, hVu, hV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hc u hu)
    obtain ⟨W, hWV, hWo, huW⟩ := mem_nhds_iff.1 hVu
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds huW), self_mem_nhdsWithin]
      with v hvW hv
    rcases eq_or_ne v u with rfl | hvu
    · exact Relation.EqvGen.refl _
    have hnear : ∀ᶠ w in 𝓝[≠] v, w ∈ W ∧ w ≠ u :=
      nhdsWithin_le_nhds (Filter.inter_mem (hWo.mem_nhds hvW) (isOpen_ne.mem_nhds hvu))
    obtain ⟨w, ⟨hwW, hwu⟩, D₁, hD₁, hstep₁⟩ := (hnear.and (hc v hv)).exists
    obtain ⟨D₂, hD₂, hstep₂⟩ := hV ⟨hWV hwW, hwu⟩
    exact hstep₂.trans _ _ _ (Relation.EqvGen.symm _ _ (hD₂.unique hD₁ ▸ hstep₁))
  have hall := isPreconnected_Icc.induction₂
    (fun u v => Relation.EqvGen BasedGaussDiagram.IsReidemeisterMove (c u) (c v)) hloc
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans _ _ _ h₂) (fun _ _ _ _ h₁ => h₁.symm _ _)
    (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
  refine (eqvGen_of_isRegularTime hF hs hD (hc s (left_mem_Icc.2 hst))).trans _ _ _ ?_
  exact hall.trans _ _ _
    (eqvGen_of_isRegularTime hF ht hD' (hc t (right_mem_Icc.2 hst))).symm

end LongLine

end
