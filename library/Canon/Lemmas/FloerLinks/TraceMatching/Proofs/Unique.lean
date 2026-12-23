/-
Two drawings of one link have at most one comparison.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMaps
import Canon.Lemmas.FloerLinks.TraceMatching.Followers

/-!
# Comparisons are unique

Along the isotopies that compare two drawings of one link a plain point stays among the points of
the projection where nothing crosses, so it ends on the free arc on which it starts.  So two
comparisons follow the free arcs alike and have one map.

## Main results

* `FloerLinks.TraceMatching.exists_follower`: a comparison is the map of such traces.
* `FloerLinks.TraceMatching.comparison_unique`: **comparisons are unique**.
-/

noncomputable section

open Set GlFoam FoamCat CategoryTheory FloerLinks.LocalMaps
open scoped Manifold

namespace FloerLinks.TraceMatching

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {D D' : DrawnDiagram}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- Diagrams placed on one link have their free points at one set of places. -/
theorem image_freeSupport_eq (hD : Draws D K h) (hD' : Draws D' K h') :
    h '' freeSupport D = h' '' freeSupport D' := by
  have key : ∀ {D D' : DrawnDiagram} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, Draws D K h → Draws D' K h' →
      h '' freeSupport D ⊆ h' '' freeSupport D' := by
    rintro D D' h h' hD hD' _ ⟨x, ⟨hx, hfree⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := ((Placement.image_support hD').trans
      (Placement.image_support hD).symm).superset ⟨x, hx, rfl⟩
    refine ⟨y, ⟨hy, fun c hc => ?_⟩, hyx⟩
    obtain ⟨u, hu, v, hv, huv, eu, ev⟩ := Placement.isDouble_crossPoint hD' hc
    obtain ⟨c', hc'⟩ := Placement.exists_crossPoint_of_double hD hu hv huv (eu.trans ev.symm)
    rw [eu, hyx, Homeomorph.symm_apply_apply] at hc'
    exact hfree c' hc'
  exact Subset.antisymm (key hD hD') (key hD' hD)

/-- Plain points are free. -/
theorem plainSupport_subset_freeSupport : plainSupport D ⊆ freeSupport D := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
  refine ⟨mem_iUnion.2 ⟨e, hxe⟩, fun c hc => ?_⟩
  obtain ⟨p, hp, h₁, h₂, -, -⟩ := Placement.exists_crossPoint c
  obtain rfl := Placement.crossPoint_unique hc hp
  exact (mem_ends_of_isPlain he (not_isPlain (.inl rfl)) hxe hp.1).elim h₁ h₂

variable {N : ℕ} {L : Canon.Link}

/-- Every plain point ends on the free arc on which it starts. -/
def Follows (A B : Drawn L) (ψ : PlaneIsotopy) : Prop :=
  ∀ x ∈ plainSupport A.diagram,
    JoinedIn (A.chart '' freeSupport A.diagram) (A.chart x) (B.chart (ψ.toFun 1 x))

/-- **A comparison is the map of traces that follow the free arcs.** -/
theorem exists_follower {A B : Drawn L} {φ : A.kom N ⟶ B.kom N} (h : IsComparison A B φ) :
    ∃ (ω : PlaneIsotopy) (σ : Fin A.diagram.numCrossings ≃ Fin B.diagram.numCrossings)
      (F : GradedChainMap N A.diagram B.diagram 0),
      IsTraceMap ω σ F ∧ Follows A B ω ∧ FoamKom.homMk F = φ := by
  induction h with
  | @step A B ψ σ F H hF hH hdraw h₀ h₁ =>
    refine ⟨ψ, σ, F, isTraceMap_of_isTracingMap hF, fun x hx => ?_, rfl⟩
    refine JoinedIn.ofLine (f := fun t => H t x)
      (hH.comp (continuous_id.prodMk continuous_const)).continuousOn ?_ (h₁ (.inr hx)) ?_
    · exact h₀ (plainSupport_subset_freeSupport hx).1
    · rintro _ ⟨t, ht, rfl⟩
      rw [image_freeSupport_eq A.draws (hdraw t ht)]
      exact ⟨x, plainSupport_subset_freeSupport hx, rfl⟩
  | refl A =>
    obtain ⟨F, hF, hid⟩ := exists_isTracingMap_id (N := N) A.uncoloured
    exact ⟨_, _, F, isTraceMap_of_isTracingMap hF,
      fun x hx => JoinedIn.refl ⟨x, plainSupport_subset_freeSupport hx, rfl⟩, hid⟩
  | @trans A B C φ χ _ _ ihφ ihχ =>
    obtain ⟨ψ, σ, F, hF, hψ, rfl⟩ := ihφ
    obtain ⟨χ', τ, G, hG, hχ, rfl⟩ := ihχ
    obtain ⟨ω, hω, H, hH, e⟩ := hF.trans hG
    refine ⟨ω, _, H, hH, fun x hx => ?_, e⟩
    rw [hω]
    refine (hψ x hx).trans ?_
    rw [image_freeSupport_eq A.draws B.draws]
    exact hχ _ (hF.plain.subset ⟨x, hx, rfl⟩)

/-- **Comparisons are unique.** -/
theorem comparison_unique {A B : Drawn L} {φ χ : A.kom N ⟶ B.kom N} (hφ : IsComparison A B φ)
    (hχ : IsComparison A B χ) : φ = χ := by
  obtain ⟨ψ, σ, F, hF, hψ, rfl⟩ := exists_follower hφ
  obtain ⟨ψ', σ', G, hG, hψ', rfl⟩ := exists_follower hχ
  refine FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq rfl
    (toFun_eq A.apart hF hG fun x hx y hy e => ?_))
  obtain ⟨p, hp⟩ := (hψ x hx).trans (e ▸ (hψ' y hy).symm)
  refine ⟨(p.map A.chart.symm.continuous).cast (A.chart.symm_apply_apply x).symm
    (A.chart.symm_apply_apply y).symm, fun t => ?_⟩
  obtain ⟨z, hz, hzt⟩ := hp t
  show A.chart.symm (p t) ∈ freeSupport A.diagram
  rwa [← hzt, Homeomorph.symm_apply_apply]

end FloerLinks.TraceMatching
