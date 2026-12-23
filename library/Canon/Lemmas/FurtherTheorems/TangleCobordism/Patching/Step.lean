/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Closing

/-!
# Closed parts of tangle cobordisms

Between two times near which a tangle cobordism shows tangles, its closed surface is a cobordism of
the closed tangles.

## Main result

* `FurtherTheorems.TangleCobordism.exists_isClosedPart`.
-/

open Set Filter
open scoped Topology

namespace FurtherTheorems.TangleCobordism

open TangleB (toDiagramSpace toDiagramSpace_injective)

variable {k l k' l' k₀ l₀ k₁ l₁ : ℕ} {T₀ : TangleB k₀ l₀} {T₁ : TangleB k₁ l₁} {T : TangleB k l}
  {T' : TangleB k' l'} {a b : Fin k ≃ Fin k₀} {a' b' : Fin k' ≃ Fin k₀}
  {S : TangleMovie.TangleCobordism T₀ T₁} {h₀ : HasRays T₀} {C : Surface (R3 × ℝ)}

/-- The points of the closed surface of a tangle cobordism. -/
theorem IsClosing.mem_iff (hC : IsClosing h₀ (S.carrier, S.coframe) C) (x : ℝ × ℝ × ℝ) (t : ℝ) :
    (toDiagramSpace x, t) ∈ C.1 ↔ ((x, t) ∈ S.carrier ∧
      x ∈ closure (TangleB.openBox T₀.width T₀.height)) ∨ x ∈ exterior T₀ := by
  obtain ⟨K, hK, -, hS⟩ := S.side'
  have e : diagramEquiv.symm (toDiagramSpace x) = x := diagramEquiv.symm_apply_apply x
  have hL : toDiagramSpace x ∈ (closeLink h₀ h₀ (.refl T₀)).carrier ↔
      x ∈ T₀.carrier ∨ x ∈ exterior T₀ := by
    rw [carrier_closeLink, toDiagramSpace_injective.mem_set_image]
    rfl
  by_cases hx : x ∈ closure (TangleB.openBox T₀.width T₀.height)
  · have h1 : x ∈ surroundings T₀ := closure_openBox_subset h₀ hx
    have h2 : (toDiagramSpace x, t) ∈ C.1 ↔ (x, t) ∈ S.carrier := by
      refine (hC.inside.mem_iff _
        (show diagramEquiv.symm (toDiagramSpace x) ∈ _ by rwa [e])).trans ?_
      rw [mem_push_iff, show timeEquiv.symm (toDiagramSpace x, t) = (x, t) from Prod.ext e rfl]
    rw [h2]
    refine ⟨fun h => Or.inl ⟨h, hx⟩, fun h => h.elim And.left fun h => ?_⟩
    refine (hS x (fun hxK => ?_) t).2
      (mem_iUnion.2 ((mem_carrier_closeLink_iff h₀ h₀ (.refl T₀) h1).1 (hL.2 (Or.inr h))))
    rcases exterior_notMem h₀ h (of_mem_closure_openBox hx).1 with h3 | h3
    · exact (hK hxK).2.2.2.2.1.not_ge h3
    · exact (hK hxK).2.2.2.2.2.not_ge h3
  · refine (hC.outside.mem_iff _ (show diagramEquiv.symm (toDiagramSpace x) ∉ _ by rwa [e])).trans
      (hL.trans ⟨fun h => Or.inr (h.resolve_left fun h => ?_), fun h => Or.inr (h.resolve_left
        fun h => hx h.2)⟩)
    rcases h with h | h
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 h
      exact hx (arc_mem_closure_openBox T₀ i hs)
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
      exact hx (subset_closure (T₀.circle_mem_openBox j s))

/-- **Closed parts of a tangle cobordism.** -/
theorem exists_isClosedPart (hC : IsClosing h₀ (S.carrier, S.coframe) C) {r t : ℝ} (hrt : r < t)
    (h : ∀ᶠ τ in 𝓝 r, S.HasLevel T τ) (h' : ∀ᶠ τ in 𝓝 t, S.HasLevel T' τ) (hT : HasRays T)
    (hT' : HasRays T') (he : EndsAgree T₀ T a b) (he' : EndsAgree T₀ T' a' b') :
    ∃ E : Knot.LinkCobordism (closeLink h₀ hT he) (closeLink h₀ hT' he'),
      IsPart C r t E ∧ IsClosedPart T₀ S.carrier r t E := by
  obtain ⟨I, hI, hIo, hrI⟩ := mem_nhds_iff.1 h
  obtain ⟨J, hJ, hJo, htJ⟩ := mem_nhds_iff.1 h'
  obtain ⟨E, hE, hE'⟩ := exists_isPart hrt (fun p hp => hC.exists_chart S.exists_chart' hp)
    (hC.isCompact S.isClosed' r t) (hIo.mem_nhds hrI) (hJo.mem_nhds htJ)
    (hC.agreeOn_cylinder hIo hT he hI) (hC.agreeOn_cylinder hJo hT' he' hJ)
  refine ⟨E, hE, fun u hu x => (hE' u hu _).trans ?_⟩
  rw [add_comm]
  exact hC.mem_iff x _

end FurtherTheorems.TangleCobordism
