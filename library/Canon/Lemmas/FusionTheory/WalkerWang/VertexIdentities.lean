/-
The identities at one vertex for the strings of the Walker–Wang model.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.Assembly
import Canon.Lemmas.FusionTheory.WalkerWang.FusionFuses
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingFuses
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.FusionTheory.WalkerWang.FusionExchanges
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingExchangeLocal

/-!
# The identities at one vertex hold

* `FusionTheory.fusesAtVisits`: two strings on one visit fuse.
* `FusionTheory.exchangesAtEqualDarts`, `FusionTheory.exchangesAtOppositeDarts`: two strings of
  different loops exchange on the edges that both pass.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Two strings on one visit fuse. -/
theorem fusesAtVisits {T : FusionTheory M} (B : T.Braiding) {Γ : CombinatorialMapB D V E F}
    (hΓ : Γ.IsTrivalent) {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
    (L : Γ.PlaquetteSystem P) : FusesAtVisits B Γ b L (bondGauge B) := by
  intro p x hx hx0 s t y'' y j' j k' k
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert x.1)
  by_cases ho : b.1 (Γ.edge r) = r
  · exact sum_visitMatrix_mul_eq_of_fusion B hΓ hr ho hx hx0 hrv.symm s t y'' y j' j k' k
  · exact sum_visitMatrix_mul_eq_of_splitting B hΓ hr ho hx hx0 hrv.symm s t y'' y j' j k' k

omit [Fintype V] [Fintype E] in
/-- Two strings of different loops exchange on the edges that the loops pass the same way. -/
theorem exchangesAtEqualDarts {T : FusionTheory M} (B : T.Braiding) {Γ : CombinatorialMapB D V E F}
    (hΓ : Γ.IsTrivalent) {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
    {L : Γ.PlaquetteSystem P} {p q : P} (hpq : p ≠ q) (s t : M) :
    ExchangesAtEqualDarts B b L p q s t := by
  refine ⟨equalExchange Γ b L B p q s t,
    fun x hx hx0 _ _ _ _ => isExchangeGauge_equalExchange B hx hx0,
    fun x hx hx0 x' hx' hx'0 hv h₁ h₂ => ?_⟩
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert x.1)
  by_cases ho : b.1 (Γ.edge r) = r
  · exact sum_visitMatrix_mul_eq_exchange_of_fusion hΓ hr ho hx hx0 hrv.symm hx' hx'0
      (hv.trans hrv.symm) hpq h₁ h₂
  · exact exchange_equal_of_splitting hΓ hr ho hx hx0 hrv.symm hx' hx'0
      (hv.trans hrv.symm) hpq h₁ h₂

omit [Fintype V] [Fintype E] in
/-- Two strings of different loops exchange on the edges that the loops pass in opposite ways. -/
theorem exchangesAtOppositeDarts {T : FusionTheory M} (B : T.Braiding)
    {Γ : CombinatorialMapB D V E F} (hΓ : Γ.IsTrivalent)
    {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P} {p q : P}
    (hpq : p ≠ q) (s t : M) : ExchangesAtOppositeDarts B b L p q s t := by
  refine ⟨oppositeExchange Γ b L B p q s t,
    fun x hx hx0 _ _ _ _ => isExchangeGauge_oppositeExchange B hx hx0,
    fun x hx hx0 x' hx' hx'0 hv hmix => ?_⟩
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert x.1)
  by_cases ho : b.1 (Γ.edge r) = r
  · exact sum_visitMatrix_mul_star_eq_exchange_of_fusion hΓ hr ho hx hx0 hrv.symm hx' hx'0
      (hv.trans hrv.symm) hpq hmix
  · exact exchange_opposite_of_splitting hΓ hr ho hx hx0 hrv.symm hx' hx'0
      (hv.trans hrv.symm) hpq hmix

end FusionTheory
