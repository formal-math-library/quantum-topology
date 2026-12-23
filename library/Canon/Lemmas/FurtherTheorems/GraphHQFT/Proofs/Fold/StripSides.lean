/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.GapTurn
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.LegTurn
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SlitTurns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.StripGluing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Cell

/-!
# All sides of the triangles of the pages

Sides of the triangles about a slot of a page are the same if their ends are.  A side in the gap
between two slots is in the triangles of both strips.  So what holds for the legs, the slits and the
first gap of a page and is passed on in triangles holds for all sides.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.side_induction`
-/

open Set RibbonGraphB
open DefectTQFT.TetraSystem (edgeCurve)
open FieldTheoryResults.CutExterior (cellCorner)
open FieldTheoryResults.CutOpen (edge_mem)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The weights of a point of a triangle as a point of a simplex. -/
theorem ringWeight_eq_map (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    ringWeight m q = stdSimplex.map (cellCorner m) q := by
  funext i
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases m <;> fin_cases i <;> simp [ringWeight, cellCorner]

/-- Sides with the same ends have the same weights. -/
theorem ringWeight_edgeCurve {m m' : Fin 4} {l l' k k' : Fin 3}
    (h : cellCorner m l = cellCorner m' k) (h' : cellCorner m l' = cellCorner m' k') (t : I) :
    ringWeight m (edgeCurve l l' t) = ringWeight m' (edgeCurve k k' t) := by
  have e : (cellCorner m).comp ![l, l'] = (cellCorner m').comp ![k, k'] :=
    funext (Fin.forall_fin_two.2 ⟨h, h'⟩)
  rw [ringWeight_eq_map, ringWeight_eq_map]
  simp only [edgeCurve, Path.coe_mk_mk, stdSimplex.map_comp_apply, e]

end FurtherTheorems.GraphHQFT

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

/-- **Neighbouring strips meet** as the triangles of the gap between them. -/
theorem stripFace_next (c : Fin Γ.coupons) (b : Bool) {j j' : Fin (Γ.legs c false).length}
    (hj : (j' : ℕ) = j + 1) (t : I) : h.stripFace ⟨c, b, j', 0⟩ (edgeCurve 0 2 t) =
      h.stripFace ⟨c, b, j, 3⟩ (edgeCurve 0 2 t) := by
  obtain ⟨ζ, hζ, e⟩ := h.exists_stripFace_eq t
  have hn : (j : ℕ) + 1 < (Γ.legs c b).length := hj ▸ (h.leg c b j').2.2.2
  have e₀ : (nextSide ((h.leg c b j).2, (!b) != b)).1 = (h.leg c b j').2 := by
    rw [show ((!b) != b) = true by cases b <;> rfl]
    exact (congrArg Prod.fst (dif_pos hn)).trans
      (Sigma.ext rfl (heq_of_eq (Fin.ext hj.symm)))
  have key := block_one_next (h.leg c b j, !b) (edge_mem hζ)
  rw [h.next_leg e₀, Bool.not_not] at key
  exact ((e c b j').1.trans key).trans (e c b j).2.symm

/-- **All sides** from the legs, the slits and the first gap of every page. -/
theorem side_induction {C : h.cutGraph.Cell → Fin 3 → Fin 3 → Prop} (hE : ∀ y, Equivalence (C y))
    (hs : ∀ {c b j} {m m' : Fin 4} {l l' k k' : Fin 3}, m' ≠ m.rev →
      cellCorner m l = cellCorner m' k → cellCorner m l' = cellCorner m' k' →
        C ⟨c, b, j, m⟩ l l' → C ⟨c, b, j, m'⟩ k k')
    (hn : ∀ {c b} {j j' : Fin (Γ.legs c false).length}, (j' : ℕ) = j + 1 → C ⟨c, b, j, 3⟩ 0 2 →
      C ⟨c, b, j', 0⟩ 0 2) (hC : ∀ {y l l'}, h.IsTurned y l l' → C y l l') (y l l') : C y l l' := by
  suffices key : ∀ c b (j : Fin (Γ.legs c false).length) m l, C ⟨c, b, j, m⟩ 0 l from
    (hE _).trans ((hE _).symm (key _ _ _ _ l)) (key _ _ _ _ l')
  rintro c b ⟨j, hj⟩
  have hm : ∀ {j : Fin (Γ.legs c false).length}, C ⟨c, b, j, 0⟩ 0 2 →
      ∀ m l, C ⟨c, b, j, m⟩ 0 l := by
    intro j h₀₂
    have h₂₁ := hC (h.isTurned_leg c b j)
    have h₂₂ := (hE _).trans h₂₁ (hC (h.isTurned_lowerSlit c b j))
    have h₁₁ := hC (h.isTurned_upperSlit c b j)
    have h₀₁ : C ⟨c, b, j, 0⟩ 0 1 := hs (by decide) (by rfl) (by rfl) h₂₁
    have h₁₂ : C ⟨c, b, j, 1⟩ 0 2 :=
      hs (by decide) (by rfl) (by rfl) ((hE _).trans ((hE _).symm h₀₁) h₀₂)
    have h₃₁ : C ⟨c, b, j, 3⟩ 0 1 := hs (by decide) (by rfl) (by rfl) h₂₂
    have h₃₂ : C ⟨c, b, j, 3⟩ 1 2 :=
      hs (by decide) (by rfl) (by rfl) ((hE _).trans ((hE _).symm h₁₁) h₁₂)
    intro m l
    fin_cases m <;> fin_cases l
    exacts [(hE _).refl _, h₀₁, h₀₂, (hE _).refl _, h₁₁, h₁₂, (hE _).refl _, h₂₁, h₂₂,
      (hE _).refl _, h₃₁, (hE _).trans h₃₁ h₃₂]
  induction j with
  | zero => exact hm (hC (h.isTurned_gap c b rfl))
  | succ j ih => exact hm (hn rfl (ih (by omega) 3 2))

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end
