/-
Homeomorphic manifolds have a common succession of surgeries on circles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Counts
import Canon.Lemmas.HandleCalculus.Proofs.Wall.OddPlanes
import Canon.Manifold.OrientedHomeomorphic

/-!
# Surgeries to a common manifold

Two connected closed four-manifolds with the same counts become, by equally many surgeries on
circles, odd simply connected manifolds and then sums of planes with the same counts, which are
equivalent.

## Main results

* `HandleCalculus.Wall.hasCounts_iff_of_isSurgeries`: successions of surgeries shift the counts.
* `HandleCalculus.Wall.exists_isSurgeries_equiv`: the common end.
-/

open Set Function
open BordismB (IsStabilisation)
open BordismB.HandleCalculus (IsSurgeries)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- A surgery on a circle of a closed manifold is an exchange. -/
theorem exists_exchange_of_isCircleSurgery {Z Y : ClosedFour}
    (h : BordismB.HandleCalculus.IsCircleSurgery Z Y) : ∃ T F k, IsExchange Z Y T F k := by
  obtain ⟨T, F, k, hT, hF, hk, hinj, him, htube, -, -⟩ := h
  exact ⟨T, F, k, ⟨hT.1, hT.2.1, hT.2.2⟩, ⟨hF.1, hF.2.1, hF.2.2⟩, fun z hz => (hk z hz).1,
    fun z hz => (hk z hz).2, hinj, him, htube⟩

/-- Successions of surgeries shift the counts by their number, given that exchanges shift them by
one and that equivalent manifolds have the same counts. -/
theorem hasCounts_iff_of_isSurgeries
    (hex : ∀ {Z Y : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → Y.carrier}
      {k : Z.carrier → Y.carrier}, IsExchange Z Y T F k →
        ∀ {P Q : ℤ}, HasCounts Y (P + 1) (Q + 1) ↔ HasCounts Z P Q)
    (heq : ∀ {Z Y : ClosedFour}, Z.Equiv Y → ∀ {P Q : ℤ}, HasCounts Z P Q → HasCounts Y P Q) :
    ∀ {r : ℕ} {Z Y : ClosedFour} {P Q : ℤ}, IsSurgeries r Z Y →
      (HasCounts Y (P + r) (Q + r) ↔ HasCounts Z P Q)
  | 0, Z, Y, P, Q, h => by
    simp only [Nat.cast_zero, add_zero]
    exact ⟨heq (BordismB.Equiv.symm h), heq h⟩
  | r + 1, Z, Y, P, Q, ⟨X, hX, h⟩ => by
    obtain ⟨T, F, k, e⟩ := exists_exchange_of_isCircleSurgery hX
    rw [show (P + (r + 1 : ℕ) : ℤ) = P + 1 + r by push_cast; ring,
      show (Q + (r + 1 : ℕ) : ℤ) = Q + 1 + r by push_cast; ring,
      hasCounts_iff_of_isSurgeries hex heq h, hex e]

/-- **Surgeries to a common manifold**: if simply connected manifolds are stably sums of planes,
surgeries raise the counts by one and the counts of `M` are counts of `N`, then `M` and `N` have
equally many surgeries on circles with equivalent ends. -/
theorem exists_isSurgeries_equiv
    (hps : ∀ (X : ClosedFour) [SimplyConnectedSpace X.carrier], IsPlanesStable X)
    (hsurg : ∀ {r : ℕ} {Z Y : ClosedFour} {P Q : ℤ}, IsSurgeries r Z Y →
      (HasCounts Y (P + r) (Q + r) ↔ HasCounts Z P Q))
    (M N : ClosedFour) [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (hMN : ∀ {P Q : ℤ}, HasCounts M P Q → HasCounts N P Q) :
    ∃ (r : ℕ) (M' N' : ClosedFour),
      IsSurgeries r M M' ∧ IsSurgeries r N N' ∧ M'.Equiv N' := by
  obtain ⟨r₁, hM⟩ := exists_surgeries_simplyConnected M
  obtain ⟨r₂, hN⟩ := exists_surgeries_simplyConnected N
  obtain ⟨Y, hY, hYo, hMY⟩ := hM (max r₁ r₂) (le_max_left _ _)
  obtain ⟨Y', hY', hYo', hNY'⟩ := hN (max r₁ r₂) (le_max_right _ _)
  obtain ⟨n₁, h₁⟩ := (hps Y).exists_planesSum_stabilisation hYo
  obtain ⟨n₂, h₂⟩ := (hps Y').exists_planesSum_stabilisation hYo'
  obtain ⟨U, p, q, hU, hSU⟩ := h₁ (max n₁ n₂) (le_max_left _ _)
  obtain ⟨U', p', q', hU', hSU'⟩ := h₂ (max n₁ n₂) (le_max_right _ _)
  have := simplyConnectedSpace_stabilisation hU
  have := simplyConnectedSpace_stabilisation hU'
  have hMU := hMY.trans (isSurgeries_of_isStabilisation hU)
  have hNU' := hNY'.trans (isSurgeries_of_isStabilisation hU')
  refine ⟨_, U, U', hMU, hNU', ?_⟩
  have hdiag : ∀ {V : ClosedFour} {p q : ℕ}, IsPlanesSum p q (BordismB.sphere 3) V →
      ∃ a b, HasDiagForm V a b := fun h => by
    obtain ⟨o, ho, -, hp, hq⟩ := h.exists_hasDiagForm
    rcases ho with rfl | rfl
    exacts [⟨_, _, hp rfl⟩, ⟨_, _, hq rfl⟩]
  obtain ⟨a, b, hab⟩ := hdiag hSU
  obtain ⟨a', b', hab'⟩ := hdiag hSU'
  set R : ℕ := max r₁ r₂ + max n₁ n₂
  have hc : HasCounts U ((a : ℤ) - R + R) ((b : ℤ) - R + R) := by
    simpa using hab.hasCounts
  obtain ⟨ha, hb⟩ := ((hsurg hNU').2 (hMN ((hsurg hMU).1 hc))).unique hab'.hasCounts
  obtain rfl : a = a' := by omega
  obtain rfl : b = b' := by omega
  exact hSU.equiv_of_hasDiagForm hSU' hab hab'

end HandleCalculus.Wall
