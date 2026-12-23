/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Filling

/-!
# The ends of the arcs of an upright graph

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.legEquiv`: the arcs of an upright graph are the
  places on the bottom bases of its coupons, and those on the top bases.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.leg_unique`: an end of an arc has one place only.
-/

open Set RibbonGraphB

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- An end of an arc has one place on the bases of the coupons only. -/
theorem leg_unique {c c' : Fin Γ.coupons} {top top' : Bool} {i : Fin (Γ.legs c top).length}
    {j : Fin (Γ.legs c' top').length} (h : (Γ.legs c top).get i = (Γ.legs c' top').get j) :
    c = c' ∧ top = top' ∧ (i : ℕ) = j := by
  have hl {n i : ℕ} {e top : Bool} {s z : ℝ} : (joint n i e top s 0 z).2.1 = level top := by
    unfold joint
    split_ifs <;> simp
  have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have H := Γ.arc_level c top i hs hz
  have H' := Γ.arc_level c' top' j hs hz
  rw [h] at H
  have hc : c = c' := by
    by_contra hc
    exact (Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ (joint_mem i _ top hs hz))
      (mem_image_of_mem _ (joint_mem j _ top' hs hz)) (H.symm.trans H')
  subst hc
  have hj := Γ.injOn_thick (.inr c) (joint_mem i _ top hs hz) (joint_mem j _ top' hs hz)
    (H.symm.trans H')
  have h₀ : level top = level top' := by rw [← hl (i := i), hj, hl]
  have ht : top = top' := by
    cases top <;> cases top' <;> simp [level] at h₀ ⊢
  subst ht
  refine ⟨rfl, rfl, ?_⟩
  have hp : FieldTheoryResults.SurgeryHQFT.portPlace (Γ.legs c top).length i (1 / 2) =
      FieldTheoryResults.SurgeryHQFT.portPlace (Γ.legs c top).length j (1 / 2) := by
    have := congrArg Prod.fst hj
    unfold joint at this
    split_ifs at this <;> norm_num at this ⊢ <;> exact this
  have hn : (4 * ((Γ.legs c top).length : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (Γ.legs c top).length := by exact_mod_cast i.pos
    linarith
  unfold FieldTheoryResults.SurgeryHQFT.portPlace at hp
  rw [div_left_inj' hn] at hp
  have : (i : ℝ) = (j : ℕ) := by linarith
  exact_mod_cast this

variable {Γ}

/-- In an upright graph the upper end of an arc is on a bottom base, the lower one on a top base. -/
theorem IsUpright.end_eq (h : Γ.IsUpright) {c : Fin Γ.coupons} {top e : Bool} {r : Fin Γ.arcs}
    (hr : (r, e) ∈ Γ.legs c top) : e = !top := by
  obtain ⟨c', hc'⟩ := h.1 r e
  obtain ⟨i, hi⟩ := List.get_of_mem hr
  obtain ⟨j, hj⟩ := List.get_of_mem hc'
  rw [(Γ.leg_unique (hi.trans hj.symm)).2.1, Bool.not_not]

/-- The arcs of an upright graph are the places on the bottom bases of its coupons, and the places
on the top bases. -/
def IsUpright.legEquiv (h : Γ.IsUpright) (top : Bool) :
    ((c : Fin Γ.coupons) × Fin (Γ.legs c top).length) ≃ Fin Γ.arcs :=
  .ofBijective (fun a => ((Γ.legs a.1 top).get a.2).1) <| by
    constructor
    · rintro ⟨c, i⟩ ⟨c', j⟩ hr
      have hi := h.end_eq (List.get_mem (Γ.legs c top) i)
      have hj := h.end_eq (List.get_mem (Γ.legs c' top) j)
      obtain ⟨rfl, -, hij⟩ := Γ.leg_unique (Prod.ext hr (hi.trans hj.symm))
      exact congrArg (Sigma.mk c) (Fin.ext hij)
    · intro r
      obtain ⟨c, hc⟩ := h.1 r !top
      rw [Bool.not_not] at hc
      obtain ⟨i, hi⟩ := List.get_of_mem hc
      exact ⟨⟨c, i⟩, congrArg Prod.fst hi⟩

end FurtherTheory.GraphHQFT.RibbonGraph
