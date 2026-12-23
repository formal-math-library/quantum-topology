import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.ChargedClass
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Descent

/-!
# Data that compare over a double cover and their classes

The class of a cocycle on a supergroup, modulo those of the point, depends only on its data up to
comparisons over double covers which the deck transformation passes.
-/

open HigherFusion StatementNotions

namespace FurtherProofs.EmergentFermions

variable {S T : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}
  {δ : T.carrier → T.carrier → ZMod 2}

/-- **Data that compare over a double cover belong to classes that agree modulo the point**, up to
an isomorphism of the supergroups. -/
theorem FermionDatum.CentralComparison.exists_iso {x : GroupCocycle S γ}
    {y : GroupCocycle T δ} {d d' : FermionDatum} (E : d.CentralComparison d')
    (hd : Matches x.val d.cochain d.scalar) (hd' : Matches y.val d'.cochain d'.scalar) :
    ∃ e : FiniteSupergroup.Iso S T,
      SupercohomologyModPoint.pullback ⟨e.1.toMonoidHom, e.2⟩ (QuotientAddGroup.mk y.cls) =
        QuotientAddGroup.mk x.cls := by
  obtain ⟨e, y', q, f, κ, h, hq, hf, hx⟩ := E.exists_groupCocycle hd hd'
  exact ⟨e, (congrArg QuotientAddGroup.mk h).symm.trans (mk_cls_eq_of_gauge hq hf hx).symm⟩

end FurtherProofs.EmergentFermions
