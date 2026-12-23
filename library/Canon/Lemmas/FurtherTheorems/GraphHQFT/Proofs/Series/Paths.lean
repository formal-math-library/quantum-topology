/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Corner

/-!
# The paths to the base point when a coupon is squeezed

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Squeeze.map_corner`: the corners of the graph without the coupon
  do not move.
* `FurtherTheorems.GraphHQFT.CutGraph.Squeeze.exists_path`: paths to the base point for the squeezed
  graph.
-/

open Set CategoryTheory TensorCat RibbonGraphB FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
open FurtherProofs.HQFTComparison
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

section Paths

variable {X : Type v'} [TopologicalSpace X] {x a a' b : X}

theorem homotopic_trans_symm_trans (ha : a' = a) (E : Path a' x) (Q : Path a b) :
    E.Homotopic ((Q.trans (Q.symm.trans (E.cast ha.symm rfl))).cast ha rfl) := by
  subst ha
  refine Path.Homotopic.Quotient.eq.1 ?_
  simp only [Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

theorem homotopic_of_const (ha : a' = a) {E : Path a' x} {E' : Path a x} {Q : Path a b} (hb : b = a)
    (hQ : ∀ t, Q t = a) (h : E.Homotopic ((Q.trans (E'.cast hb rfl)).cast ha rfl)) :
    E'.Homotopic (E.cast ha.symm rfl) := by
  subst ha hb
  obtain rfl : Q = .refl b := Path.ext (funext hQ)
  exact (h.trans (Path.Homotopic.refl_trans _)).symm

end Paths

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (K : Γ.Squeeze D) (h : Γ.IsErasable D e)

namespace Squeeze

/-- The corners of the graph without the coupon do not move. -/
theorem map_corner (t : I) (v : h.erase.Corner) :
    K.map t (h.erase.corner v) = h.erase.corner v := by
  rw [← h.corner_oldCorner]
  rcases v with ⟨c, b⟩ | ⟨r, b⟩
  · exact K.map_coupon t (Γ.keep D c).2 (poleBox_mem b)
  · exact K.map_arc h t _ _ (Γ.endPlace_mem _ b)

variable {X : Type v'} [TopologicalSpace X] {x : X} {g : C(↥Γ.supportᶜ, X)}
  {g₁ : C(↥h.erase.supportᶜ, X)} (hg : ∀ q, g q = g₁ (h.offErase q))

/-- **Paths to the base point when the coupon is squeezed**: they lead back along the ways of the
points, and stay where these do not move. -/
theorem exists_path (η : ∀ q, Path (g q) x) (η₁ : ∀ q, Path (g₁ q) x) :
    ∃ η' : ∀ q, Path (g₁ q) x,
      (∀ v, (η v).Homotopic
        ((((K.way h (h.offErase v)).map g₁.continuous).trans (η' _)).cast (hg v) rfl)) ∧
      ∀ v : ↥Γ.supportᶜ, (∀ t, K.map t v = v) →
        (η' (h.offErase v)).Homotopic ((η v).cast (hg v).symm rfl) := by
  have key : ∀ q, ∃ p : Path (g₁ q) x, ∀ v (e : K.motion h (1, h.offErase v) = q),
      (η v).Homotopic ((((K.way h (h.offErase v)).map g₁.continuous).trans
        (p.cast (congrArg g₁ e) rfl)).cast (hg v) rfl) := by
    intro q
    by_cases hq : ∃ v, K.motion h (1, h.offErase v) = q
    · obtain ⟨v, rfl⟩ := hq
      refine ⟨((K.way h (h.offErase v)).map g₁.continuous).symm.trans
        ((η v).cast (hg v).symm rfl), fun v' e => ?_⟩
      obtain rfl : v' = v := Subtype.ext ((K.map 1).injective (congrArg Subtype.val e))
      exact homotopic_trans_symm_trans _ _ _
    · exact ⟨η₁ q, fun v e => (hq ⟨v, e⟩).elim⟩
  choose η' hη' using key
  refine ⟨η', fun v => hη' _ v rfl, fun v hv => ?_⟩
  have hv' : ∀ t, K.motion h (t, h.offErase v) = h.offErase v := fun t => Subtype.ext (hv t)
  exact homotopic_of_const _ (congrArg g₁ (hv' 1)) (fun t => congrArg g₁ (hv' t)) (hη' _ v (hv' 1))

end Squeeze

end FurtherTheorems.GraphHQFT.CutGraph

end
