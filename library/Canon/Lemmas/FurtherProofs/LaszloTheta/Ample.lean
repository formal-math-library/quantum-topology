/-
The line bundle over the moduli space of flat special unitary bundles is ample.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Existence
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.GoodDegree
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Vacuum
import Canon.Lemmas.FurtherProofs.LaszloTheta.Separation
import Canon.Lemmas.FurtherProofs.LaszloVacuum.PointWords

/-!
# Ampleness

The vacua of all large levels have no common zero at the flat special unitary bundles and separate
their classes.  If their values are holomorphic sections over the moduli space, the line bundle is
ample.

## Main results

* `LaszloTheta.eventually_separatesClasses`: the vacua.
* `LaszloTheta.isAmple`: the line bundle.
-/

noncomputable section

open Filter
open FlatConnection LaszloLoops LaszloRoute LaszloVacuum QuantumRep.SUn
open scoped MatrixGroups

namespace LaszloTheta

variable {g N : ℕ}

/-- **At all large levels the vacua separate the classes of flat unitary bundles.** -/
theorem eventually_separatesClasses (hg : 2 ≤ g) (hN : 2 ≤ N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∀ᶠ m in atTop, SeparatesClasses hN h m := by
  obtain ⟨n, hn⟩ := exists_forall_isGoodDegree_mirrorMarking hg hh N
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  filter_upwards [eventually_gt_atTop (levelBound (mirrorMarking h) N n)] with m hm
  obtain ⟨Φ, hΦ⟩ := exists_isThetaForm hN m
  exact ⟨fun ρ w hw => (hn n le_rfl).exists_apply_ne_zero hP.eventually_notMem_markedOrbit hm hΦ
    (fun x => (ρ.1 (some x)).2.1) hw, fun ρ ρ' w w' hw hw' hne =>
      (hn n le_rfl).exists_apply_eq_zero hP.eventually_notMem_markedOrbit hm hΦ hne hw hw'⟩

/-- **The line bundle over the moduli space is ample**, if the values of vacua at the words of root
loops are holomorphic sections. -/
theorem isAmple {Q : QuantumModuli g N 0} {hN : 2 ≤ N}
    (hκ : ∀ h hh, ∃ κ, IsComparison Q hN h hh κ) : Q.IsAmple := fun h hh => by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨κ, hκ⟩ := hκ h hh
  choose ρ hρ using fun p => Quotient.exists_rep (Q.proj p)
  choose w hw using exists_glues (N := N) Q.two_le_genus hh
  have hF {k : ℕ+} {φ} (hφ : φ ∈ vacuaFibre hN k (mirrorMarking h)) :
      ∃ F ∈ Q.globalSections k h hh, ∀ p,
        F p = κ p (w (ρ p)) ^ (k : ℕ) * φ (loopOrbitVector hN k (w (ρ p))) :=
    (hκ.exists_section k φ hφ).imp fun F hF => ⟨hF.1, fun p => hF.2 (ρ p) _ p (hw _) (hρ p).symm⟩
  have hκ0 (k : ℕ+) (p) : κ p (w (ρ p)) ^ (k : ℕ) ≠ 0 :=
    pow_ne_zero _ (hκ.ne_zero (ρ p) _ p (hw _) (hρ p).symm)
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually
    (eventually_separatesClasses Q.two_le_genus hN hh)] with k hk
  refine ⟨fun p => ?_, fun p q hpq => ?_⟩
  · obtain ⟨φ, hφ, h0⟩ := hk.exists_ne_zero (ρ p) _ (hw _)
    obtain ⟨F, hF, hFφ⟩ := hF hφ
    exact ⟨F, hF, hFφ p ▸ mul_ne_zero (hκ0 k p) h0⟩
  · obtain ⟨φ, hφ, h0, h1⟩ := hk.separates (ρ p) (ρ q) _ _ (hw _) (hw _) fun e => hpq <| by
      rw [← hρ p, ← hρ q]
      exact e
    obtain ⟨F, hF, hFφ⟩ := hF hφ
    exact ⟨F, hF, by rw [hFφ, h0, mul_zero], hFφ q ▸ mul_ne_zero (hκ0 k q) h1⟩

end LaszloTheta
