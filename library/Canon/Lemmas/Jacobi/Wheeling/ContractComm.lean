import Canon.Lemmas.Jacobi.Wheeling.ContractAdjunction

/-!
# Contractions of disjoint pairs of colours commute

Joining the legs of two colours `x`, `t` and joining the legs of two further colours `u`, `v`
can be done in either order: both composites are the sum over the ways of gluing the two
families of struts at once.

## Main statements

* `Jacobi.TangleDiagram.glueSum_unionAt_comm`: gluing a disjoint union of two open diagrams does
  not depend on their order.
* `Jacobi.TangleSpace.contract_contract_comm`: contractions of disjoint pairs of colours commute.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} (k : Type*) [CommRing k] (κ : S → SiteKind)

/-- Gluing the disjoint union of two open diagrams, each leg at its site, does not depend on
which of the two is named first. -/
theorem glueSum_unionAt_comm (C₁ C₂ : TangleDiagram Unit) (A₁ : C₁.L → S) (A₂ : C₂.L → S)
    (D : TangleDiagram S) :
    (unionAt () C₂ C₁).glueSum k κ (Sum.elim A₂ A₁) D
      = (unionAt () C₁ C₂).glueSum k κ (Sum.elim A₁ A₂) D := by
  refine Eq.trans ?_ (glueSum_iso_left k κ (C := unionAt () C₁ C₂) (C' := unionAt () C₂ C₁)
    (Equiv.sumComm C₁.V C₂.V) (Equiv.sumComm C₁.L C₂.L) (sum_comm C₁.graph C₂.graph)
    (Sum.elim A₁ A₂) D)
  exact congrArg (fun A => (unionAt () C₂ C₁).glueSum k κ A D)
    (funext (by rintro (l | l) <;> rfl))

/-- Gluing an open diagram keeps the number of legs at a site at which none of its legs is
glued. -/
theorem numLegs_glueInto_of_forall_ne (C : TangleDiagram Unit) (D : TangleDiagram S)
    (φ : C.L ↪ D.L) {A : C.L → S} {u : S} (hA : ∀ l, A l ≠ u) (hφ : ∀ l, φ l ∈ D.legs (A l))
    (h : C.GlueAdmissible D φ) : (C.glueInto D φ h).numLegs u = D.numLegs u := by
  change ((D.legs u).filterMap fun l =>
    if hl : matching φ (Sum.inr l) = Sum.inr l then
      some (⟨Sum.inr l, hl⟩ : {x : C.L ⊕ D.L // matching φ x = x}) else none).length
    = (D.legs u).length
  rw [List.length_filterMap_dite, List.countP_eq_length]
  intro l hl
  refine decide_eq_true (matching_inr_of_not_exists φ ?_)
  rintro ⟨c, rfl⟩
  exact D.legs_disjoint (A c) u (hA c) (hφ c) hl

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [Field k] {S : Type} (κ : S → SiteKind)

/-- The contraction of two colours after gluing an open diagram `C` at other sites: `C` and the
struts are glued at once. -/
theorem contract_glueSum {x t : S} (hx : κ x = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk)
    (C : TangleDiagram Unit) (A : C.L → S) (hAx : ∀ l, A l ≠ x) (hAt : ∀ l, A l ≠ t)
    (D : TangleDiagram S) :
    contract (k := k) κ x t hx ht (C.glueSum k κ A D)
      = if D.numLegs x = D.numLegs t then ((D.numLegs x).factorial : k)⁻¹ •
          (unionAt () (openStruts (D.numLegs x)) C).glueSum k κ
            (Sum.elim (Sum.elim (fun _ => x) fun _ => t) A) D
        else 0 := by
  classical
  refine Eq.trans ?_ (congrArg (fun g => if D.numLegs x = D.numLegs t then
    ((D.numLegs x).factorial : k)⁻¹ • g else 0)
    (glueSum_unionAt_left k κ (openStruts (D.numLegs x)) C _ A D).symm)
  conv_lhs => unfold glueSum
  rw [map_sum]
  by_cases hxt : D.numLegs x = D.numLegs t
  · refine Eq.trans ?_ (if_pos hxt).symm
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    split_ifs with h
    · rw [contract_of, numLegs_glueInto_of_forall_ne C D φ hAx h.1 h.2,
        numLegs_glueInto_of_forall_ne C D φ hAt h.1 h.2, if_pos hxt]
      rfl
    · rw [map_zero, smul_zero]
  · refine Eq.trans ?_ (if_neg hxt).symm
    refine Finset.sum_eq_zero fun φ _ => ?_
    split_ifs with h
    · rw [contract_of, numLegs_glueInto_of_forall_ne C D φ hAx h.1 h.2,
        numLegs_glueInto_of_forall_ne C D φ hAt h.1 h.2, if_neg hxt]
    · exact map_zero _

/-- **Contractions of disjoint pairs of colours commute.** -/
theorem contract_contract_comm {x t u v : S} (hx : κ x = SiteKind.asterisk)
    (ht : κ t = SiteKind.asterisk) (hu : κ u = SiteKind.asterisk) (hv : κ v = SiteKind.asterisk)
    (hux : u ≠ x) (hvx : v ≠ x) (hut : u ≠ t) (hvt : v ≠ t) (f : TangleSpace k κ) :
    contract κ x t hx ht (contract κ u v hu hv f)
      = contract κ u v hu hv (contract κ x t hx ht f) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    rw [contract_of κ u v hu hv D, contract_of κ x t hx ht D, apply_ite (contract κ x t hx ht),
      apply_ite (contract κ u v hu hv), map_smul, map_smul, map_zero, map_zero]
    have h1 : contract κ x t hx ht (strutSum k κ u v (D.numLegs u) D) = _ :=
      contract_glueSum κ hx ht (openStruts (D.numLegs u)) _
        (by rintro (i | i); exacts [hux, hvx]) (by rintro (i | i); exacts [hut, hvt]) D
    have h2 : contract κ u v hu hv (strutSum k κ x t (D.numLegs x) D) = _ :=
      contract_glueSum κ hu hv (openStruts (D.numLegs x)) _
        (by rintro (i | i); exacts [hux.symm, hut.symm])
        (by rintro (i | i); exacts [hvx.symm, hvt.symm]) D
    rw [h1, h2]
    by_cases hxt : D.numLegs x = D.numLegs t
    · by_cases huv : D.numLegs u = D.numLegs v
      · rw [if_pos huv, if_pos hxt, smul_comm]
        refine Eq.trans ?_ (if_pos hxt).symm
        refine congrArg _ (Eq.trans ?_ (if_pos huv).symm)
        exact congrArg _ (glueSum_unionAt_comm k κ (openStruts (D.numLegs u))
          (openStruts (D.numLegs x)) _ _ D)
      · rw [if_neg huv, if_neg huv, smul_zero, ite_self]
    · rw [if_neg hxt, if_neg hxt, smul_zero, ite_self]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

end TangleSpace

end Jacobi

end
