/-
Diagrams that fit discs.
-/
import Canon.Lemmas.FloerLinks.MoveStep.RimDrawing

/-!
# Diagrams that fit discs

A diagram with each segment and each quadrilateral on one side of the rim of a disc fits it once
its outer crossings are numbered first, and diagrams that agree outside a disc agree outside a
larger one that one of them fits.

## Main results

* `FloerLinks.Adapted.exists_renumber_fitsDisc`: the numbering.
* `FloerLinks.Adapted.agreeOutside_of_subset`: the larger disc.
* `FloerLinks.Adapted.agreeOutside_self`: a diagram that fits agrees with itself.
-/

open Set GlFoam FoamCat

noncomputable section

namespace FloerLinks.Adapted

/-- The crossings off a disc can be numbered first. -/
theorem exists_renumber_fitsDisc (D : DrawnDiagram) {U : Set (ℝ × ℝ)}
    (hseg : ∀ e, InDisc D U e ∨ segment ℝ (D.tail e) (D.head e) ∩ interior U = ∅)
    (hhull : ∀ x, convexHull ℝ (corners D x) ⊆ interior U ∨
      Disjoint (convexHull ℝ (corners D x)) U) :
    ∃ (σ : Equiv.Perm (Fin D.numCrossings)) (m : ℕ), FitsDisc (renumber D σ) U m := by
  classical
  let P : Fin D.numCrossings → Prop := fun x => ¬convexHull ℝ (corners D x) ⊆ interior U
  have hcard : Fintype.card {x // P x} + Fintype.card {x // ¬P x} = D.numCrossings := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl P), Fintype.card_fin]
  let σ : Equiv.Perm (Fin D.numCrossings) := ((finCongr hcard.symm).trans
    (finSumFinEquiv.symm.trans (((Fintype.equivFin _).symm.sumCongr
      (Fintype.equivFin _).symm).trans (Equiv.sumCompl P)))).symm
  have hσ : ∀ x : Fin D.numCrossings, (x : ℕ) < Fintype.card {x // P x} ↔ P (σ.symm x) := by
    intro x
    obtain ⟨y, rfl⟩ := (finSumFinEquiv.trans (finCongr hcard)).surjective x
    rcases y with i | i
    · simpa [σ] using ((Fintype.equivFin {x // P x}).symm i).2
    · simpa [σ] using ((Fintype.equivFin {x // ¬P x}).symm i).2
  refine ⟨σ, Fintype.card {x // P x}, by show _ ≤ D.numCrossings; omega, hseg, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact eq_empty_iff_forall_notMem.2 fun z hz => disjoint_left.1
      ((hhull _).resolve_left ((hσ x).1 hx)) hz.1 (interior_subset hz.2)
  · have hin : convexHull ℝ (corners D (σ.symm x)) ⊆ interior U :=
      not_not.1 fun h => (not_lt.2 hx) ((hσ x).2 h)
    have hc := (subset_convexHull ℝ _).trans (hin.trans interior_subset)
    exact ⟨⟨hc (by simp [corners]), hc (by simp [corners])⟩,
      ⟨hc (by simp [corners]), hc (by simp [corners])⟩⟩

/-- Diagrams that agree outside a disc agree outside a larger one that the first fits. -/
theorem agreeOutside_of_subset {D D' : DrawnDiagram} {U U' : Set (ℝ × ℝ)} {m m' : ℕ}
    (h : AgreeOutside D D' U' m') (hU : StrictConvex ℝ U) (hUc : IsCompact U)
    (hfit : FitsDisc D U m) (hsub : U' ⊆ U) (hm : m ≤ m') : AgreeOutside D D' U m := by
  have hback := h.symm
  obtain ⟨-, -, hne, hu, hu', -, hf', -, hx⟩ := h
  have hcr : ∀ (x : Fin D'.numCrossings) (hlt : (x : ℕ) < m'),
      ∃ y : Fin D.numCrossings, (y : ℕ) = x ∧ D.tail (D.overEdge y) = D'.tail (D'.overEdge x) ∧
        D.head (D.overEdge y) = D'.head (D'.overEdge x) ∧
        D.tail (D.underEdge y) = D'.tail (D'.underEdge x) ∧
        D.head (D.underEdge y) = D'.head (D'.underEdge x) := fun x hlt => by
    obtain ⟨-, -, -, -, -, -, hfD, -, -⟩ := hback
    have hy : (x : ℕ) < D.numCrossings := lt_of_lt_of_le hlt hfD.1
    exact ⟨⟨x, hy⟩, rfl, hx ⟨x, hy⟩ x rfl hlt⟩
  have hout : ∀ (e : Fin D'.numEdges), ¬InDisc D' U' e → ∃ e' : Fin D.numEdges,
      ¬InDisc D U' e' ∧ D'.tail e = D.tail e' ∧ D'.head e = D.head e' := fun e he =>
    hback.exists_not_inDisc he
  refine ⟨hU, hUc, hne.mono (interior_mono hsub), hu, hu', hfit,
    ⟨hm.trans hf'.1, fun e => ?_, fun x hx' => ?_, fun x hx' => ?_⟩, ?_,
    fun c c' he hlt => hx c c' he (hlt.trans_le hm)⟩
  · by_cases he : InDisc D' U' e
    · exact .inl ⟨hsub he.1, hsub he.2⟩
    · obtain ⟨e', -, ht, hh⟩ := hout e he
      rw [InDisc, ht, hh]
      exact hfit.2.1 e'
  · obtain ⟨y, hy, h1, h2, h3, h4⟩ := hcr x (hx'.trans_le hm)
    simp only [corners, ← h1, ← h2, ← h3, ← h4]
    exact hfit.2.2.1 y (hy ▸ hx')
  · by_cases hlt : (x : ℕ) < m'
    · obtain ⟨y, hy, h1, h2, h3, h4⟩ := hcr x hlt
      simp only [InDisc, ← h1, ← h2, ← h3, ← h4]
      exact hfit.2.2.2 y (hy ▸ hx')
    · obtain ⟨⟨a, b⟩, a', b'⟩ := hf'.2.2.2 x (not_lt.1 hlt)
      exact ⟨⟨hsub a, hsub b⟩, hsub a', hsub b'⟩
  · have hiff : ∀ {D : DrawnDiagram} (e : Fin D.numEdges), ¬InDisc D U e → ¬InDisc D U' e :=
      fun e he hin => he ⟨hsub hin.1, hsub hin.2⟩
    ext p
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', -, ht, hh⟩ := hback.symm.exists_not_inDisc (hiff e he)
      exact ⟨e', by rwa [InDisc, ← ht, ← hh], by rw [ht, hh]⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', -, ht, hh⟩ := hout e (hiff e he)
      exact ⟨e', by rwa [InDisc, ← ht, ← hh], by rw [ht, hh]⟩

/-- A diagram that fits a disc agrees with itself outside it. -/
theorem agreeOutside_self {D : DrawnDiagram} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ)
    (hD : D.IsUncoloured) (hfit : FitsDisc D (FoamCat.roundDisc o ρ) m) :
    AgreeOutside D D (FoamCat.roundDisc o ρ) m :=
  ⟨strictConvex_roundDisc o ρ, isCompact_roundDisc o ρ,
    ⟨o, lt_mem_interior (by simpa using pow_pos hρ 2)⟩, hD, hD, hfit, hfit, rfl, fun x x' e _ => by
      rw [Fin.ext e]
      exact ⟨rfl, rfl, rfl, rfl⟩⟩

end FloerLinks.Adapted

end
