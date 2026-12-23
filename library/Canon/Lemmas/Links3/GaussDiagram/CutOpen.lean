import Canon.GaussDiagram.BasedRealizable
import Canon.Lemmas.GaussDiagram.BasedCut

/-!
# Gauss diagrams on a circle that are cut open

A Gauss diagram on one circle, cut open at a base point that is not an arrow end, is a based Gauss
diagram. The based diagram determines the diagram on the circle up to the numbering of the arrows,
so that the two belong to the same plane diagrams.

## Main results

* `Published3.exists_isCutOf`: every Gauss diagram on a circle can be cut open.
* `Published3.hasGaussDiagram_of_iso`: the numbering of the arrows of a Gauss diagram is arbitrary.
* `Published3.hasGaussDiagram_of_isCutOf`: all diagrams on the circle with one cut belong to the
  same plane diagrams.
-/

namespace Published3

variable {G G' : GaussDiagramB 1} {D : Diagram.PlaneDiagram 1}

/-- Every Gauss diagram on one circle can be cut open at a base point. -/
theorem exists_isCutOf (G : GaussDiagramB 1) : ∃ w : BasedGaussDiagram, w.IsCutOf G := by
  obtain ⟨l, hl⟩ : ∃ l : List (Fin G.arrows × Bool), G.circle 0 = ↑l :=
    ⟨_, (Quot.out_eq (G.circle 0)).symm⟩
  have hnd : l.Nodup := Cycle.nodup_coe_iff.1 (hl ▸ G.nodup 0)
  have hall : ∀ x, x ∈ l := fun x => by
    obtain ⟨i, hi⟩ := G.mem_iff x
    exact Cycle.mem_coe_iff.1 (hl ▸ (hi 0).2 (Subsingleton.elim _ _))
  let E₀ := List.Nodup.getEquivOfForallMemList l hnd hall
  have hlen : 2 * G.arrows = l.length := by
    have := Fintype.card_congr E₀
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
    omega
  let E : Fin (2 * G.arrows) ≃ Fin G.arrows × Bool := (finCongr hlen).trans E₀
  have hE : List.ofFn E = l := List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by
    simp [E, E₀]
  exact ⟨{ arrows := G.arrows
           partner i := E.symm ((E i).1, !(E i).2)
           isHead i := (E i).2
           sign i := G.sign (E i).1
           partner_partner i := by simp
           isHead_partner i := by simp
           sign_partner i := by simp },
    E, hl.trans (congrArg _ hE.symm), fun i => ⟨rfl, by simp, rfl⟩⟩

/-- A plane knot diagram with the Gauss diagram `G` also has every Gauss diagram that differs from
`G` by the numbering of the arrows. -/
theorem hasGaussDiagram_of_iso (h : D.HasGaussDiagram G) (hG : G.Iso G') :
    D.HasGaussDiagram G' := by
  obtain ⟨ends, θ, hc, hord, hθ, harr, hsurj⟩ := h
  obtain ⟨ρ, σ, hσ, hs⟩ := hG
  have h0 (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  have hm (e : Fin G'.arrows × Bool) :
      e ∈ (ends 0).map (Prod.map σ id) ↔ (σ.symm e.1, e.2) ∈ ends 0 := by
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · exact fun hx => ⟨_, hx, by simp⟩
  refine ⟨fun _ => (ends 0).map (Prod.map σ id), fun e => θ (σ.symm e.1, e.2), fun i => ?_,
    fun i => ?_, fun e => hθ _, fun a i j hi hj => ?_, fun i s j t hs₀ hs₁ ht₀ ht₁ hcr => ?_⟩
  · exact (congrArg _ (Subsingleton.elim i (ρ 0))).trans ((hσ 0).symm.trans (congrArg _ (hc 0)))
  · rw [List.pairwise_map]
    exact (hord 0).imp fun h => by simpa using h
  · rw [h0 i, h0 j]
    have := harr (σ.symm a) 0 0 ((hm _).1 hi) ((hm _).1 hj)
    rwa [hs, σ.apply_symm_apply] at this
  · rw [h0 i, h0 j] at hcr
    obtain ⟨a, ha, ha', rfl, rfl⟩ := hsurj 0 s 0 t hs₀ hs₁ ht₀ ht₁ hcr
    exact ⟨σ a, (hm _).2 (by simpa using ha), (hm _).2 (by simpa using ha'), by simp, by simp⟩

/-- Two Gauss diagrams on the circle that can be cut open to the same based Gauss diagram belong to
the same plane knot diagrams. -/
theorem hasGaussDiagram_of_isCutOf {w : BasedGaussDiagram} (h : D.HasGaussDiagram G)
    (hw : w.IsCutOf G) (hw' : w.IsCutOf G') : D.HasGaussDiagram G' :=
  hasGaussDiagram_of_iso h (BasedGaussDiagram.iso_of_cut hw hw')

end Published3
