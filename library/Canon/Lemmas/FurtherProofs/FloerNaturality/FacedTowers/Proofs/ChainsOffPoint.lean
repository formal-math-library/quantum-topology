/-
Chains of surgeries away from the basepoint.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.FacedFlips
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.NeckExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.PairChains
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryChains

/-!
# Chains of surgeries away from the basepoint

The circles of a handlebody miss the basepoint of the surface. So all surgeries of a chain take
place off some neighbourhood of it.

## Main definitions

* `FurtherProofs.FloerNaturality.BodyPair.IsSurgeryIn`: surgeries in an open part of the surface.

## Main results

* `FurtherProofs.FloerNaturality.BodyPair.IsNeckChain.eventually`,
  `FurtherProofs.FloerNaturality.BodyPair.IsChain.eventually`: chains of surgeries.
-/

noncomputable section

open CategoryTheory Set Filter Canon FloerAnalysis
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {X X' : Body F} {γ : SimpleClosedCurve (𝓡 2) F}

/-- The circles of a handlebody miss a neighbourhood of the basepoint. -/
theorem Body.IsCompleteSystem.eventually {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    (h : X.IsCompleteSystem a) : ∀ᶠ U in (𝓝 F.point).smallSets, ∀ i, (a i).range ⊆ Uᶜ := by
  refine eventually_all.2 fun i => eventually_smallSets.2 ⟨(a i).rangeᶜ,
    (a i).isCompact_range.isClosed.isOpen_compl.mem_nhds (h.isOfSystem.2.1 i), fun U hU => ?_⟩
  exact subset_compl_comm.1 hU

/-- A handlebody has circles off a neighbourhood of the basepoint. -/
theorem Body.eventually_isIn (h : ∃ (n : ℕ) (a : Fin n → SimpleClosedCurve (𝓡 2) F),
    X.IsCompleteSystem a) : ∀ᶠ U in (𝓝 F.point).smallSets, Body.IsIn Uᶜ X := by
  obtain ⟨n, a, ha⟩ := h
  exact ha.eventually.mono fun U hU => ⟨n, a, ha, hU⟩

/-- One circle is exchanged off a neighbourhood of the basepoint. -/
theorem IsCircleExchange.eventually (h : IsCircleExchange X X' γ) :
    ∀ᶠ U in (𝓝 F.point).smallSets, IsExchangeIn Uᶜ X X' := by
  obtain ⟨n, b, b', j, rfl, hb, hj, ht, hx⟩ := h
  filter_upwards [hb.left.eventually, hb.right.eventually] with U h h'
  exact ⟨n, b, b', j, hb.left, hb.right, hj, ht, hx, fun i => ⟨h i, h' i⟩⟩

namespace BodyPair

/-- The first handlebody of `P` has circles in `O`, and one circle of the second one is exchanged
there. -/
def IsSurgeryIn (O : Set F) (P Q : BodyPair F) : Prop :=
  Body.IsIn O P.lower ∧ IsExchangeIn O P.upper Q.upper

variable {C : Type u} [Category.{v} C] {M : ModelTheory bodyPairs C}
  (N : SurgeryModel bodySurgeries M) {k : ℕ} {P Q : BodyPair F}
  (hF : ∃ g, 2 ≤ g ∧ Surface.IsOfType F g 0 0)
include hF

/-- **Chains of surgeries** take place off a neighbourhood of the basepoint. -/
theorem IsChain.eventually (h : IsChain k P Q) : ∀ᶠ U in (𝓝 F.point).smallSets,
    N.toSurgeryTheory.IsChain (IsSurgeryIn Uᶜ) k P Q := by
  induction h with
  | refl P => exact .of_forall fun U => .refl (T := N.toSurgeryTheory) P
  | @cons k P Q R γ h _ ih =>
    filter_upwards [ih, Body.eventually_isIn P.exists_lower, h.exchange.eventually] with U h₁ h₂ h₃
    exact .cons ⟨h.forth, h.back, h.forth.lower_eq, h.exchange, h.inf_windings_le, hF⟩ ⟨h₂, h₃⟩ h₁

/-- **Chains that take necks away** take place off a neighbourhood of the basepoint. -/
theorem IsNeckChain.eventually (h : IsNeckChain k P Q) : ∀ᶠ U in (𝓝 F.point).smallSets,
    N.toSurgeryTheory.IsNeckChain (IsSurgeryIn Uᶜ) k P Q := by
  induction h with
  | refl P => exact .of_forall fun U => .refl (T := N.toSurgeryTheory) P
  | @cons k K e P R h _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isUpperSurgery_neck e h
    filter_upwards [ih, Body.eventually_isIn (P.sum K).exists_lower, h₃.eventually] with U h₅ h₆ h₇
    exact .cons ⟨h₁, h₂, h₁.lower_eq, h₃, h₄, hF⟩ ⟨h₆, h₇⟩ h₅

end BodyPair

end FurtherProofs.FloerNaturality

end
