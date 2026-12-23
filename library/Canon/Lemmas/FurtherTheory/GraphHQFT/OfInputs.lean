/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponOrientation
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Ribbon graphs with their arcs named by the inputs

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.ofInputs`: a ribbon graph with an arc for every input of a
  coupon.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (IsBoxEmbedding)

/-- A box in the interior is a thick stratum. -/
theorem IsThick.of_isBoxEmbedding {W : HQFT.Cobordism.{0} 2} {f : ℝ × ℝ × ℝ → W.W}
    (h : IsBoxEmbedding W f) : IsThick W ∅ f := by
  obtain ⟨U, hU, hb, hf, hi, hm, ho⟩ := h
  have hw : within ∅ = univ := eq_univ_of_forall fun _ => ⟨fun h => h.elim, fun h => h.elim⟩
  refine ⟨U, hU, hb, ?_, ?_, fun p hp =>
    ⟨?_, ?_, fun _ => preservesAt_swap_iff.2 (ho p hp.1)⟩⟩
  · rwa [hw, inter_univ]
  · rwa [hw, inter_univ]
  · rw [hw, mfderivWithin_univ]
    exact (ho p hp.1).bijective_mfderiv.injective
  · refine iff_of_false (fun h => ?_) (by simp)
    exact disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := W.W)) (hm hp.1) h

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : FieldTheoryResults.SurgeryHQFT.RibbonGraph W)

/-- The ends of arcs on a base of a coupon. -/
def legsOfInputs (c : Fin Γ.coupons) : Bool → List (Fin (∑ c, Γ.size c) × Bool)
  | false => List.ofFn fun i : Fin (Γ.size c) => (finSigmaFinEquiv ⟨c, i⟩, true)
  | true => List.ofFn fun j : Fin (Γ.size c) => (finSigmaFinEquiv (Γ.perm.symm ⟨c, j⟩), false)

variable {Γ}

theorem mem_legsOfInputs_false {c : Fin Γ.coupons} {r : Fin (∑ c, Γ.size c)} {e : Bool} :
    (r, e) ∈ legsOfInputs Γ c false ↔ (finSigmaFinEquiv.symm r).1 = c ∧ e = true := by
  rw [legsOfInputs, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
    simp
  · rintro ⟨rfl, rfl⟩
    exact ⟨(finSigmaFinEquiv.symm r).2, by simp⟩

theorem mem_legsOfInputs_true {c : Fin Γ.coupons} {r : Fin (∑ c, Γ.size c)} {e : Bool} :
    (r, e) ∈ legsOfInputs Γ c true ↔ (Γ.perm (finSigmaFinEquiv.symm r)).1 = c ∧ e = false := by
  rw [legsOfInputs, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
    simp
  · rintro ⟨rfl, rfl⟩
    exact ⟨(Γ.perm (finSigmaFinEquiv.symm r)).2, by simp⟩

theorem length_legsOfInputs (c : Fin Γ.coupons) (top : Bool) :
    (legsOfInputs Γ c top).length = Γ.size c := by
  cases top <;> simp [legsOfInputs]

theorem get_legsOfInputs_false (c : Fin Γ.coupons) (i : Fin (legsOfInputs Γ c false).length) :
    (legsOfInputs Γ c false).get i =
      (finSigmaFinEquiv ⟨c, i.cast (length_legsOfInputs c false)⟩, true) :=
  List.get_ofFn _ _

theorem get_legsOfInputs_true (c : Fin Γ.coupons) (i : Fin (legsOfInputs Γ c true).length) :
    (legsOfInputs Γ c true).get i =
      (finSigmaFinEquiv (Γ.perm.symm ⟨c, i.cast (length_legsOfInputs c true)⟩), false) :=
  List.get_ofFn _ _

variable (Γ)

/-- A ribbon graph with its arcs named by the inputs of the coupons, as a ribbon graph. -/
def ofInputs : RibbonGraph W where
  arcs := ∑ c, Γ.size c
  coupons := Γ.coupons
  legs := legsOfInputs Γ
  arc r := Γ.arc (finSigmaFinEquiv.symm r)
  coupon := Γ.coupon
  isThick_arc r := by
    have h : {e | ∀ c top, (r, e) ∉ legsOfInputs Γ c top} = (∅ : Set Bool) := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      cases e with
      | true => exact he (finSigmaFinEquiv.symm r).1 false (mem_legsOfInputs_false.2 ⟨rfl, rfl⟩)
      | false =>
        exact he (Γ.perm (finSigmaFinEquiv.symm r)).1 true (mem_legsOfInputs_true.2 ⟨rfl, rfl⟩)
    rw [h]
    exact .of_isBoxEmbedding (Γ.isBoxEmbedding_arc _)
  isThick_coupon c := .of_isBoxEmbedding (Γ.isBoxEmbedding_coupon c)
  arc_eq_coupon c top i := by
    cases top with
    | false =>
      obtain ⟨δ, hδ, H⟩ := Γ.arc_start ⟨c, i.cast (length_legsOfInputs c false)⟩
      refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
      rw [get_legsOfInputs_false]
      simpa [joint, level, length_legsOfInputs] using H s hs z hz t ht
    | true =>
      obtain ⟨δ, hδ, H⟩ := Γ.arc_end (Γ.perm.symm ⟨c, i.cast (length_legsOfInputs c true)⟩)
      rw [Equiv.apply_symm_apply] at H
      refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
      rw [get_legsOfInputs_true]
      simpa [joint, level, length_legsOfInputs] using H s hs z hz t ht
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint r r' h := Γ.arc_disjoint _ _ (finSigmaFinEquiv.symm.injective.ne h)
  arc_coupon r c p hp q hq h := by
    rcases Γ.arc_coupon _ c p hp q hq h with ⟨h₁, rfl⟩ | ⟨h₀, rfl⟩
    · exact ⟨true, false, mem_legsOfInputs_false.2 ⟨rfl, rfl⟩, by simpa [level] using h₁⟩
    · exact ⟨false, true, mem_legsOfInputs_true.2 ⟨rfl, rfl⟩, by simpa [level] using h₀⟩
  end_notMem r e h := by
    cases e with
    | true =>
      exact (h (finSigmaFinEquiv.symm r).1 false (mem_legsOfInputs_false.2 ⟨rfl, rfl⟩)).elim
    | false =>
      exact (h (Γ.perm (finSigmaFinEquiv.symm r)).1 true
        (mem_legsOfInputs_true.2 ⟨rfl, rfl⟩)).elim

theorem support_ofInputs : (ofInputs Γ).support = Γ.support := by
  refine congrArg₂ (· ∪ ·) rfl ?_
  exact finSigmaFinEquiv.symm.surjective.iUnion_comp
    fun a : Γ.Arc => Γ.arc a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})

end RibbonGraph

end FurtherTheory.GraphHQFT
