import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Elementary
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.TwoUnitors

/-!
# Data of normalised cocycles

The cochains and scalars of a normalised cocycle are normalised, and all data are those of a
normalised cocycle up to comparisons.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

namespace IsDatum

variable {K : Type} [Group K] {c : CentralInvolution K} {z : Supersimplex K} {i : K → ZMod 2}
  {x : AssociatorCochain c} {L : K → K → K → K → ℂˣ} (h : IsDatum z i x L) (hz : IsNormalised z)
include h hz

theorem stepBit_self (k : K) : stepBit i k k = 0 := by
  have h1 := h.majorana_apply k k k
  rw [(hz.majorana k k).1, CharTwo.add_self_eq_zero, zero_add] at h1
  exact h1.symm

/-- The charges of a normalised cocycle are normalised. -/
theorem isNormal : x.IsNormal where
  one_left l m := by
    rw [h.charge 1 l m 1]
    simp [closedFermion, hz.fermion, hz.majorana, twist_self hz.parity]
  one_middle k m := by
    rw [h.charge k 1 m 1]
    simp [closedFermion, hz.fermion, hz.majorana, twist_self hz.parity]
  one_right k l := by
    rw [h.charge k l 1 1]
    simp [closedFermion, hz.fermion, h.stepBit_self hz]

/-- The scalars of a normalised cocycle are normalised. -/
theorem scalar_one (k l m : K) : L k 1 l m = 1 ∧ L k l 1 m = 1 := by
  constructor
  · rw [h.phase k 1 l m 1]
    simp [trivialisationRoot, closedFermion, hz.phase, hz.fermion, hz.majorana,
      twist_self hz.parity, lift_zero, root_zero]
  · rw [h.phase k l 1 m 1]
    simp [trivialisationRoot, closedFermion, hz.phase, hz.fermion, hz.majorana,
      twist_self hz.parity, h.stepBit_self hz, lift_zero, root_zero]

end IsDatum

theorem IsNormalised.pullback {ι κ : Type} {y : Supersimplex ι} (hy : IsNormalised y) (p : κ → ι) :
    IsNormalised (pullback p y) where
  parity _ := hy.parity _
  majorana _ _ := hy.majorana _ _
  fermion _ _ _ := hy.fermion _ _ _
  phase _ _ _ _ := hy.phase _ _ _ _

namespace Matches

variable {S : FiniteSupergroup.{0}} {y : Supersimplex S.carrier} {K : Type} [Group K]
  {c : CentralInvolution K} {x : AssociatorCochain c} {L : K → K → K → K → ℂˣ}

theorem isNormal (h : Matches y x L) (hy : IsNormalised y) : x.IsNormal := by
  obtain ⟨p, _, _, h⟩ := h
  exact h.isNormal (hy.pullback p)

theorem scalar_one (h : Matches y x L) (hy : IsNormalised y) (k l m : K) :
    L k 1 l m = 1 ∧ L k l 1 m = 1 := by
  obtain ⟨p, _, _, h⟩ := h
  exact h.scalar_one (hy.pullback p) k l m

end Matches

/-- **All data are those of a normalised cocycle on a supergroup, up to comparisons.** -/
theorem FermionDatum.exists_groupCocycle (d : FermionDatum) :
    ∃ (S : FiniteSupergroup.{0}) (_ : S.IsFermionic) (γ : S.carrier → S.carrier → ZMod 2)
      (x : GroupCocycle S γ) (d' : FermionDatum), Matches x.val d'.cochain d'.scalar ∧
        Relation.ReflTransGen (fun d d' : FermionDatum => Nonempty (d.Comparison d')) d d' := by
  obtain ⟨S, hS, y, hy, m, hd⟩ := d.exists_matches
  let γ a b := y.parity a b + y.parity 1 1
  have hγ p q g a b : γ (move S p g a) (move S q g b) = γ a b + (p + q) := by
    simp only [γ, hy.parity]
    exact add_right_comm _ _ _
  have h1 := hy.withParity hγ
  obtain ⟨d₁, hd₁⟩ := h1.exists_matches hS
  have p1 (a) : (withParity γ y).parity a a = 0 := by
    have h := hy.parity 0 0 a 1 1
    rw [move_eq, one_mul, CentralInvolution.shift_zero, add_zero, add_zero] at h
    rw [parity_withParity]
    change y.parity a a + _ = 0
    rw [h, CharTwo.add_self_eq_zero]
  let y₂ := gauge (fillThree (withParity γ y).fermion) 0 (withParity γ y)
  have h2 : IsInvariant (move S) y₂ := h1.gauge h1.fillThree_fermion
  obtain ⟨d₂, hd₂⟩ := h2.exists_matches hS
  have m2 := fermion_gauge_self (x := withParity γ y) p1 m
  let F a b c e := (-fillFour (fun a b c e f => Additive.ofMul (y₂.phase a b c e f)) a b c e).toMul
  have h3 := h2.rephase (F := F) h2.fillFour_phase
  obtain ⟨d₃, hd₃⟩ := h3.exists_matches hS
  exact ⟨S, hS, _, ⟨_, rfl, h3.pullback_act, isNormalised_rephase p1 m m2⟩, d₃, hd₃,
    .tail (.tail (.single (hy.comparison_withParity hd hγ hd₁))
      (h1.comparison_gauge hd₁ h1.fillThree_fermion hd₂))
      (h2.comparison_rephase hd₂ h2.fillFour_phase hd₃)⟩

end FurtherProofs.EmergentFermions
