import Canon.Bridge.Proofs.Clasper.KnotCommutator
import Canon.Bridge.Proofs.Knot.ConnectedSum
import Canon.Lemmas.Knot.KnotTypeSum
import Canon.Lemmas.Links2.Proofs.Vassiliev.NEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Group
import Canon.Published2.Braid.CommutatorMove

/-!
# Knot types modulo pure braid commutators

The bijection `Published2.Links.NEquivalence.knotTypeEquiv` between the official knot types and
those of the proofs respects the passage from a closure of `β` to one of `β c` with a deep pure
braid `c`, and the connected sum. So the quotients agree.

## Main definitions and results

* `Published2.Links.CommutatorMove.isCommutatorMove_iff`: the two relations agree.
* `Published2.Links.CommutatorMove.commutatorClassEquiv`: the quotients agree.
* `Published2.Links.CommutatorMove.commutatorClassEquiv_ofType`: the classes of a knot type agree.
* `Published2.Links.CommutatorMove.sumType_eq_iff`: the sums of knot types agree.
-/

noncomputable section

open scoped Manifold
open Published2.Links.NEquivalence (knotTypeEquiv knotTypeEquiv_knotType)

namespace Published2.Links.CommutatorMove

variable {k : ℕ} {K₁ K₂ K : KnotType}

/-- **The commutator moves agree**: two knot types differ by a pure braid commutator of depth `k`
in the sense of the proofs exactly if they do so officially. -/
theorem isCommutatorMove_iff :
    Canon.IsCommutatorMove k (knotTypeEquiv K₁) (knotTypeEquiv K₂) ↔
      Published2.Braid.IsCommutatorMove k K₁ K₂ := by
  constructor
  · rintro ⟨J₁, J₂, n, β, c, h₁, h₂, hc, hβ, hβc⟩
    obtain ⟨L₁, hL₁, e₁⟩ := _root_.Braid.exists_isClosure_of_other hβ
    obtain ⟨L₂, hL₂, e₂⟩ := _root_.Braid.exists_isClosure_of_other hβc
    refine ⟨n, (Bridge.Braid.groupEquiv n).symm β, (Bridge.Braid.groupEquiv n).symm c, L₁, L₂, ?_,
      hL₁, map_mul (Bridge.Braid.groupEquiv n).symm β c ▸ hL₂,
      knotTypeEquiv.injective ((knotTypeEquiv_knotType L₁).trans (e₁.trans h₁)),
      knotTypeEquiv.injective ((knotTypeEquiv_knotType L₂).trans (e₂.trans h₂))⟩
    rwa [_root_.Braid.mem_lowerCentralSeries_pure_iff, MulEquiv.apply_symm_apply]
  · rintro ⟨n, β, c, L₁, L₂, hc, h₁, h₂, rfl, rfl⟩
    exact ⟨L₁.toPeriodOneKnot, L₂.toPeriodOneKnot, n, Bridge.Braid.groupEquiv n β,
      Bridge.Braid.groupEquiv n c, (knotTypeEquiv_knotType L₁).symm,
      (knotTypeEquiv_knotType L₂).symm, _root_.Braid.mem_lowerCentralSeries_pure_iff.1 hc,
      h₁.toOther, map_mul (Bridge.Braid.groupEquiv n) β c ▸ h₂.toOther⟩

/-- **The knot types modulo pure braid commutators agree**: the official quotient is that of the
proofs. -/
def commutatorClassEquiv (k : ℕ) :
    Published2.Braid.CommutatorClass k ≃ Canon.CommutatorClass k :=
  Quot.congr knotTypeEquiv fun _ _ => isCommutatorMove_iff.symm

/-- **The classes of a knot type agree.** -/
theorem commutatorClassEquiv_ofType (k : ℕ) (K : KnotType) :
    commutatorClassEquiv k (Published2.Braid.CommutatorClass.ofType k K) =
      Canon.CommutatorClass.ofType k (knotTypeEquiv K) :=
  rfl

/-- **The sums of knot types agree**: a knot type is the sum of two others in the proofs exactly if
it is officially a connected sum of them. -/
theorem sumType_eq_iff :
    Canon.CommutatorClass.sumType (knotTypeEquiv K₁) (knotTypeEquiv K₂) = knotTypeEquiv K ↔
      KnotType.IsConnectedSum K₁ K₂ K := by
  have key : ∀ {K'}, KnotType.IsConnectedSum K₁ K₂ K' →
      Canon.CommutatorClass.sumType (knotTypeEquiv K₁) (knotTypeEquiv K₂) = knotTypeEquiv K' := by
    rintro _ ⟨L₁, L₂, L, rfl, rfl, rfl, h⟩
    simp only [knotTypeEquiv_knotType]
    exact Canon.CommutatorClass.sumType_type h.toPeriodOneKnot
  refine ⟨fun h => ?_, key⟩
  obtain ⟨K', hK'⟩ := KnotType.exists_isConnectedSum K₁ K₂
  exact knotTypeEquiv.injective ((key hK').symm.trans h) ▸ hK'

end Published2.Links.CommutatorMove
